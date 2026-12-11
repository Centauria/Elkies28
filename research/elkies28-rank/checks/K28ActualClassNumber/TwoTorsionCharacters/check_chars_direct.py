"""Direct factor-by-factor quadratic-character replay for the literal W rows.

A distinct third implementation: no candidate residue and no code is imported
from character_probe.py/independent_check.py.  Every raw row, prime, root, and
Euler character is computed afresh.  Characters (not enormous signed powers)
are multiplied using w modulo two.  The ring-unit and ideal predicates are NOT
being proved by this finite-field component.
"""
from __future__ import annotations
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import sys
import time

ROWS = 149155
Q_LIST = (1000001137, 1000001617, 1000001773, 1000002937,
          1000003309, 1000003621, 1000003777, 1000003957,
          1000004449, 1000004497, 1000004569, 1000004857)
DROPS = (0, 5, 11, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33)
UNIT_LF_SHA = "88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114"


def constants(root: Path):
    source = (root / "proof/K28Cubic.lean").read_text(encoding="utf-8")
    answer = {}
    for key in ("c1", "c2", "c3", "c4", "k", "cubA", "cubC", "Dfield"):
        found = re.findall(rf"(?m)^def {key} : ℤ :=\s*(-?\d+)", source)
        assert len(found) == 1, key
        answer[key] = int(found[0])
    assert answer["c2"] == 3 * answer["k"]
    return answer


def checked_prime(q: int):
    assert q >= 2 and q % 4 == 1
    from math import isqrt
    assert all(q % d for d in range(2, isqrt(q) + 1)), q


def embeddings(q: int, C: dict[str, int], candidate_roots):
    checked_prime(q)
    # Candidate production is separate: a degree-three polynomial has all its
    # roots supplied once three distinct roots with matching symmetric
    # coefficients are checked.  Never enumerate q ~ one billion elements.
    roots = sorted(candidate_roots)
    assert len(roots) == len(set(roots)) == 3
    assert all(0 <= r < q for r in roots)
    for r in roots:
        assert (r**3 + C["cubA"] * r + C["cubC"]) % q == 0
        assert (3 * r * r + C["cubA"]) % q != 0
    r0, r1, r2 = roots
    assert (r0 + r1 + r2) % q == 0
    assert (r0*r1 + r0*r2 + r1*r2 - C["cubA"]) % q == 0
    assert (r0*r1*r2 + C["cubC"]) % q == 0
    inv = pow(C["c1"], -1, q)
    isos = [-(r + C["k"]) * inv % q for r in roots]
    for r, z in zip(roots, isos):
        assert (C["c1"] * z + r + C["k"]) % q == 0
        # c1,c2,c3,c4 are coefficients of degrees 3,2,1,0.
        # The raw f-root is z=iso, not c1*iso.
        raw_value = 0
        for coeff in (C["c1"], C["c2"], C["c3"], C["c4"]):
            raw_value = (raw_value * z + coeff) % q
        assert raw_value == 0
    return roots, isos


def legendre_bit(z: int, q: int):
    assert z % q
    chi = pow(z, (q - 1) // 2, q)
    assert chi in (1, q - 1)
    return chi == q - 1


def read_W(path: Path):
    active = []
    with path.open("r", encoding="ascii", newline="") as stream:
        assert stream.readline().strip() == "K28_LITERAL_WEIGHTS_V1 20 149155"
        line = stream.readline().strip()
        assert line.startswith("# rawDrops ")
        assert tuple(ast.literal_eval(line[len("# rawDrops "):])) == DROPS
        for i in range(ROWS):
            fields = stream.readline().split()
            assert len(fields) == 21 and int(fields[0]) == i
            terms = []
            for t, token in enumerate(fields[1:]):
                value = int(token)
                assert 0 <= value <= 3
                if value:
                    terms.append((t, value))
            active.append(tuple(terms))
        assert stream.readline().strip() == "# checked theorem Elkies28.K28ActualModFourMath.literal_checked"
        assert stream.read() == ""
    return active


def read_raw_and_characters(path: Path, isos_by_q, C):
    result = []
    with path.open("r", encoding="ascii") as stream:
        for i in range(ROWS):
            line = stream.readline().strip()
            assert line.startswith("[") and line.endswith("]")
            fields = line[1:-1].split(",")
            assert len(fields) == 4
            a, b, nn, dn = map(int, fields)
            assert (a or b) and nn != 0 and dn > 0
            s = b * C["k"] - a * C["c1"]
            numerator = -s**3 - C["cubA"] * s * b**2 + C["cubC"] * b**3
            assert numerator * dn == nn * C["c1"]**3, i
            packed = 0
            for qi, isos in enumerate(isos_by_q):
                q = Q_LIST[qi]
                product = 1
                for e, iso in enumerate(isos):
                    # The actual raw object: do not multiply/divide by c1 or dn.
                    z = (a + b * iso) % q
                    bit = legendre_bit(z, q)
                    packed |= bit << (3 * qi + e)
                    product = product * z % q
                # product is N(a+b*rawAlpha)=nn/dn.  The preceding
                # input identity compares homogeneous_numerator = c1^3*product
                # against the input nn*dn identity.  Checking equality modulo q
                # has no denominator inversion required here.
                assert product * dn % q == nn % q, (i, q)
                assert product * pow(C["c1"], 3, q) % q == numerator % q, (i, q)
            result.append(packed)
        assert stream.read() == ""
    assert len(result) == ROWS
    return result


def read_unit_characters(dir_path: Path, raw_characters):
    answer = [0, 0]
    previous = [-1, -1]
    counts = [0, 0]
    bit_lengths = [0, 0]
    max_bits = [0, 0]
    union = set()
    lf_digest = hashlib.sha256()
    for kind in (3, 4):
        for part in range(1, 9):
            path = dir_path / f"v{kind}-{part:02d}.gp"
            with path.open("r", encoding="ascii", newline="") as stream:
                for line in stream:
                    logical = line.rstrip("\r\n")
                    prefix = f"assignweight({kind},"
                    assert logical.startswith(prefix) and logical.endswith(");")
                    comma = logical.index(",", len(prefix))
                    row = int(logical[len(prefix):comma])
                    weight_text = logical[comma + 1:-2]
                    # Exact canonical integer, not merely a leading decimal prefix.
                    weight = int(weight_text)
                    assert weight and row >= 0 and row < ROWS and row > previous[kind - 3]
                    previous[kind - 3] = row
                    counts[kind - 3] += 1
                    bit_lengths[kind - 3] += abs(weight).bit_length()
                    max_bits[kind - 3] = max(max_bits[kind - 3], abs(weight).bit_length())
                    union.add(row)
                    assert not weight_text.startswith("+")
                    assert weight_text.lstrip("-")[0] != "0"
                    # Bind this exact native-GP input to the complete matrix-derived LF stream.
                    lf_digest.update(f"{kind - 3} {row} {weight_text}\n".encode("ascii"))
                    if weight & 1:
                        answer[kind - 3] ^= raw_characters[row]
        assert previous[kind - 3] >= 0, kind
    assert counts == [78261, 78262]
    assert all(length > 0 for length in bit_lengths)
    print(f"UNIT_WEIGHT_INTEGER_BIT_LENGTH_SUMS {bit_lengths}", flush=True)
    assert max_bits == [35587, 35588]
    assert len(union) == 78263
    assert lf_digest.hexdigest() == UNIT_LF_SHA
    return answer


def low_pivot_rank(vectors):
    basis = {}
    for original in vectors:
        value = original
        while value:
            pivot = (value & -value).bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    assert len(basis) < 1 << 30
    return len(basis)


def compare_first_two(primary: Path, unit_chars, family_chars):
    # This is only an independent equality test against the candidate records.
    # Nothing is accepted merely because the candidate printed it.
    data = json.loads(primary.read_text(encoding="utf-8"))
    vectors = [0] + unit_chars + family_chars
    columns = []
    for qi, record in enumerate(data["accepted"]):
        assert record["q"] == Q_LIST[qi]
        table = record["character_matrix_embedding_by_candidate"]
        assert len(table) == 3
        for e, row in enumerate(table):
            assert len(row) == 23
            for c, value in enumerate(row):
                assert (vectors[c] >> (3 * qi + e)) & 1 == value
                columns.append(value)
    assert len(columns) == 3 * 23 * len(Q_LIST)


def selftest():
    for q in (5, 13, 17):
        for z in range(1, q):
            assert not legendre_bit(z * z, q)
            for w in (-9, -2, -1, 0, 1, 2, 9):
                # The parity step used below is exact for integer, including negative, w.
                chi = (q - 1) if legendre_bit(z, q) else 1
                # chi is the field element z^((q-1)/2), not a primitive root.
                # Preserve its Fermat exponent when taking integer powers.
                assert chi == pow(z, (q - 1) // 2, q)
                assert pow(chi, w, q) == pow(z, (q - 1) // 2 * w, q)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--weights", required=True, type=Path)
    parser.add_argument("--raw-input", required=True, type=Path)
    parser.add_argument("--unit-weights", required=True, type=Path)
    parser.add_argument("--candidate-primary", required=True, type=Path,
                        help="untrusted candidate roots to validate and optional cross-check")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    assert sys.version_info[:2] == (3, 12)
    assert sys.flags.optimize == 0
    sys.set_int_max_str_digits(0)
    assert not args.output.exists()
    start = time.perf_counter()
    selftest()
    C = constants(args.root.resolve(strict=True))
    candidate_path = args.candidate_primary.resolve(strict=True)
    candidate = json.loads(candidate_path.read_text(encoding="utf-8"))
    assert candidate["format"] == "K28_TWO_TORSION_CHARACTER_PRIMARY_V1"
    assert len(candidate["accepted"]) == len(Q_LIST)
    proposed = {}
    for record in candidate["accepted"]:
        assert record["q"] not in proposed
        proposed[record["q"]] = record["roots"]
    roots = [embeddings(q, C, proposed[q]) for q in Q_LIST]
    print("ROOT_Q_PRIMALITY_AND_FIELD_MAP_COMPLETE", [q for q in Q_LIST], flush=True)
    active = read_W(args.weights.resolve(strict=True))
    raw_chars = read_raw_and_characters(args.raw_input.resolve(strict=True), [x[1] for x in roots], C)
    print("DIRECT_RAW_NORM_AND_EULER_CHARACTERS_COMPLETE rows=149155 factor_characters=5369580", flush=True)
    family = [0] * 20
    for i, packed in enumerate(raw_chars):
        for t, w in active[i]:
            if w & 1:
                family[t] ^= packed
    unit_weights_dir = args.unit_weights.resolve(strict=True)
    assert unit_weights_dir.is_dir(), "pass the raw/valuation-auth directory, not pilot-support.txt"
    unit = read_unit_characters(unit_weights_dir, raw_chars)
    print("EXACT_NATIVE_WEIGHTS_LINKED_AND_QUADRATIC_CHARACTERS_COMPLETE unit_image_count=2 token_count=156523", flush=True)
    if args.candidate_primary is not None:
        compare_first_two(candidate_path, unit, family)
        print("CROSSCHECK_PREVIOUS_TWO_INDEPENDENT_RECORDS_EQUAL", flush=True)
    assert len(Q_LIST) * 3 == 36
    assert low_pivot_rank(family) == 20
    assert low_pivot_rank(unit) == 2
    assert low_pivot_rank([0] + unit + family) == 22
    # Every one of the 2^20-1 nonzero class vectors is exhaustively checked.
    # Also compare directly with the whole span of the two known unit characters.
    unit_span = (0, unit[0], unit[1], unit[0] ^ unit[1])
    products = [0] * (1 << 20)
    for mask in range(1, 1 << 20):
        bit = (mask & -mask).bit_length() - 1
        product = products[mask ^ (1 << bit)] ^ family[bit]
        assert product != 0, mask
        assert all(product ^ u != 0 for u in unit_span), mask
        products[mask] = product
    print("EXHAUSTIVE_X_PRODUCTS_NONVANISHING", len(products) - 1, flush=True)
    print("EXHAUSTIVE_MOD_LITERAL_UNIT_IMAGE_SEPARATION", 4 * (len(products) - 1), flush=True)
    print("ROOT_DIRECT_F2 rank=22 minus_unit_image_rank=2 x_relative_rank=20", flush=True)
    print("ROOT_DIRECT_CHARACTER_CHECK_COMPLETE seconds", time.perf_counter() - start, flush=True)
    print("NOT_YET ideal_semantics true_principal_class_injectivity actual_class_number numerical_Lean_global_card", flush=True)
    args.output.write_text("\n".join((
        "status direct_factorwise_finite_character_check_passed",
        f"q_count {len(Q_LIST)} coordinates {len(Q_LIST)*3}",
        "raw_rows 149155 unit_tokens 156523 exact_lf_linkage True",
        "rank_full_23 22 rank_unit_image 2 rank_x_relative 20",
        "checked_nonzero_x_products 1048575",
        "checked_x_vs_span_units_products 4194300",
        "claim_boundary no_ideal_squares_no_actual_class_number_no_Lean_index",
        f"elapsed_seconds {time.perf_counter() - start:.6f}",
        "")))


if __name__ == "__main__":
    main()
