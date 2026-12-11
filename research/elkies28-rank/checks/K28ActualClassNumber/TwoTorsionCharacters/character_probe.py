#!/usr/bin/env python3
"""Exact finite-field quadratic characters of the 23 literal square candidates.

Candidate order is [-1,u3,u4,x_0,...,x_19].  The raw element is always
``a+b*(-(theta+k)/c1)``; no dn divisor and no additional c1 multiplier occurs.
The first implementation forms each full candidate residue with literal signed
exponents, then applies Euler's criterion.  It deterministically considers
q=1000001137+12*k, accepting only proved split primes with every used raw factor
nonzero at all three embeddings.  One q gives only three character coordinates;
multiple q are used only to add independent coordinates, never to call the
result a complete ideal certificate.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import itertools
import json
from pathlib import Path
import re
import sys
import time

sys.set_int_max_str_digits(20000)
NROW = 149155
NRAWCOL = 92945
NT = 20
DROPS = [0, 5, 11, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33]
BASE_Q = 1000001137
EXPECTED_UNIT_STREAM_SHA256 = "88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114"
NAMES = ["minus_one", "u3", "u4"] + [f"x_{t}" for t in range(NT)]


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(8 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def source_ints(path: Path) -> dict[str, int]:
    text = path.read_text(encoding="utf-8")
    names = ("c1", "c2", "c3", "c4", "k", "cubA", "cubC", "Dfield")
    out = {}
    for name in names:
        match = re.search(rf"(?m)^def {name} : ℤ :=\s*(-?[0-9]+)", text)
        assert match, name
        out[name] = int(match.group(1))
    assert out["c2"] == 3 * out["k"]
    assert out["c1"] > 0
    return out


def raw_norm_numerator(a: int, b: int, C: dict[str, int]) -> int:
    s = b * C["k"] - C["c1"] * a
    return -s**3 - C["cubA"] * s * b**2 + C["cubC"] * b**3


def read_raw_rows(path: Path, C: dict[str, int]):
    rows = []
    # Universal-newline mode supplies the canonical logical LF grammar for
    # either LF or CRLF raw input; the artifact hash still covers exact bytes.
    with path.open("r", encoding="ascii") as stream:
        for i, line in enumerate(stream):
            assert line.startswith("[") and line.endswith("]\n"), i
            fields = line[1:-2].split(",")
            assert len(fields) == 4, i
            a, b, nn, dn = map(int, fields)
            assert (a, b) != (0, 0) and nn != 0 and dn > 0, i
            numerator = raw_norm_numerator(a, b, C)
            # This is only an input-authentication identity.  The element used
            # below remains a+b*rawAlpha, never (a+b*rawAlpha)/dn.
            assert numerator * dn == nn * C["c1"]**3, i
            rows.append((a, b))
    assert len(rows) == NROW, len(rows)
    print(f"RAW_NUMERATOR_TABLE_AUTHENTICATED rows={len(rows)} rawAlpha_eq_neg_theta_plus_k_over_c1=True no_dn_division=True", flush=True)
    return rows


def load_weights(path: Path):
    wt = [bytearray(NROW) for _ in range(NT)]
    active = [None] * NROW
    nonzero = [0] * NT
    with path.open("r", encoding="ascii", newline="") as stream:
        assert stream.readline().strip() == "K28_LITERAL_WEIGHTS_V1 20 149155"
        line = stream.readline().strip()
        assert line.startswith("# rawDrops ")
        assert ast.literal_eval(line[len("# rawDrops "):]) == DROPS
        for i in range(NROW):
            fields = stream.readline().split()
            assert len(fields) == 21 and int(fields[0]) == i, i
            terms = []
            for t, token in enumerate(fields[1:]):
                value = int(token)
                assert 0 <= value <= 3
                wt[t][i] = value
                if value:
                    nonzero[t] += 1
                    terms.append((t, value))
            active[i] = tuple(terms)
        assert stream.readline().strip() == "# checked theorem Elkies28.K28ActualModFourMath.literal_checked"
        assert stream.read() == ""
    print(f"CHARACTER_LITERAL_WEIGHTS_LOADED entries={NT*NROW} nonzero_counts={nonzero}", flush=True)
    return wt, active, nonzero


def prime_trial_division(q: int):
    if not 2 <= q < 2**32:
        return False, None
    if q % 2 == 0:
        return q == 2, None if q == 2 else 2
    d = 3
    while d * d <= q:
        if q % d == 0:
            return False, d
        d += 2
    return True, None


def trim(poly):
    out = poly[:]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def pmul(a, b, q):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % q
    return trim(out)


def pdiv(a, b, q):
    a = trim([x % q for x in a])
    b = trim([x % q for x in b])
    assert b != [0]
    inv = pow(b[-1], -1, q)
    quotient = [0] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b) and a != [0]:
        shift = len(a) - len(b)
        value = a[-1] * inv % q
        quotient[shift] = value
        for j, coefficient in enumerate(b):
            a[shift + j] = (a[shift + j] - value * coefficient) % q
        a = trim(a)
    return trim(quotient), a


def prem(a, b, q):
    return pdiv(a, b, q)[1]


def pgcd(a, b, q):
    a, b = trim([x % q for x in a]), trim([x % q for x in b])
    while b != [0]:
        a, b = b, prem(a, b, q)
    if a == [0]:
        return a
    inv = pow(a[-1], -1, q)
    return trim([x * inv % q for x in a])


def ppower(a, exponent, modulus, q):
    result = [1]
    a = prem(a, modulus, q)
    while exponent:
        if exponent & 1:
            result = prem(pmul(result, a, q), modulus, q)
        exponent >>= 1
        if exponent:
            a = prem(pmul(a, a, q), modulus, q)
    return result


def peval(poly, x, q):
    value = 0
    for coefficient in reversed(poly):
        value = (value * x + coefficient) % q
    return value


def split_h(q: int, C: dict[str, int]):
    h = [C["cubC"] % q, C["cubA"] % q, 0, 1]
    derivative = [C["cubA"] % q, 0, 3]
    assert pgcd(h, derivative, q) == [1]
    if ppower([0, 1], q, h, q) != [0, 1]:
        return None
    shifts = itertools.count()

    def split(factor):
        if len(factor) == 2:
            return [(-factor[0] * pow(factor[1], -1, q)) % q]
        for shift in shifts:
            y = ppower([shift % q, 1], (q - 1) // 2, factor, q)
            y[0] = (y[0] - 1) % q
            divisor = pgcd(factor, y, q)
            if 1 < len(divisor) < len(factor):
                other, remainder = pdiv(factor, divisor, q)
                assert remainder == [0] and pmul(divisor, other, q) == factor
                return split(divisor) + split(other)
        raise AssertionError("deterministic additive shifts did not split h")

    roots = sorted(split(h))
    assert len(roots) == len(set(roots)) == 3
    assert all(peval(h, r, q) == 0 for r in roots)
    rebuilt = [1]
    for r in roots:
        rebuilt = pmul(rebuilt, [(-r) % q, 1], q)
    assert rebuilt == h
    return roots


def fermat_signed_power(z: int, w: int, q: int) -> int:
    assert z % q != 0
    if w < 0:
        # Explicit inverse, never inverse-of-zero.  Reduce only AFTER inversion.
        return pow(pow(z, -1, q), (-w) % (q - 1), q)
    return pow(z, w % (q - 1), q)


def small_finite_field_test() -> None:
    q = 13
    for z in range(1, q):
        for w in (-27, -13, -2, -1, 0, 1, 2, 13, 27):
            assert fermat_signed_power(z, w, q) == pow(z, w % (q - 1), q)
        assert pow(z * z % q, (q - 1) // 2, q) == 1
    assert {pow(z, (q - 1) // 2, q) for z in range(1, q)} == {1, q - 1}
    print("FINITE_FIELD_SMALL_TEST_OK q=13 signed_powers=True nonzero_inverse=True Euler_square_identity=True", flush=True)


def euler_bit(value: int, q: int) -> int:
    assert value % q != 0
    character = pow(value, (q - 1) // 2, q)
    if character == 1:
        return 0
    assert character == q - 1
    return 1


def f2_rank_and_relations(columns: list[int], coordinates: int):
    """Insert candidate columns, retaining an exact subset witness per pivot."""
    pivots: dict[int, tuple[int, int]] = {}
    independent = []
    relations = []
    pivot_witnesses = []
    for candidate, value in enumerate(columns):
        remainder = value
        subset = 1 << candidate
        while remainder:
            pivot = remainder.bit_length() - 1
            if pivot in pivots:
                other_value, other_subset = pivots[pivot]
                remainder ^= other_value
                subset ^= other_subset
            else:
                pivots[pivot] = (remainder, subset)
                independent.append(candidate)
                pivot_witnesses.append((candidate, pivot, subset, remainder))
                break
        if not remainder:
            relations.append(subset)
    assert len(independent) + len(relations) == len(columns)
    # Every relation and every nonvanishing pivot witness is checked directly.
    for subset in relations:
        combined = 0
        for candidate in range(len(columns)):
            if (subset >> candidate) & 1:
                combined ^= columns[candidate]
        assert combined == 0
    for candidate, pivot, subset, remainder in pivot_witnesses:
        combined = 0
        for j in range(len(columns)):
            if (subset >> j) & 1:
                combined ^= columns[j]
        assert combined == remainder and ((combined >> pivot) & 1)
        assert candidate in independent
    assert coordinates >= 0 and all(0 <= value < (1 << coordinates) for value in columns)
    return {
        "rank": len(independent),
        "independent_candidate_indices": independent,
        "relation_subsets": [[j for j in range(len(columns)) if (subset >> j) & 1]
                             for subset in relations],
        "relation_names": [[NAMES[j] for j in range(len(columns)) if (subset >> j) & 1]
                           for subset in relations],
        "pivot_witnesses": [{"new_candidate": candidate, "coordinate": pivot,
                              "combination": [j for j in range(len(columns)) if (subset >> j) & 1],
                              "nonvanishing_value_hex": hex(remainder)}
                             for candidate, pivot, subset, remainder in pivot_witnesses],
    }


def f2_rank_only(columns):
    pivots = {}
    for original in columns:
        value = original
        while value:
            pivot = value.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def unit_separation_summary(columns):
    assert len(columns) == 23
    unit_image_rank = f2_rank_only(columns[1:3])
    x_only_rank = f2_rank_only(columns[3:])
    full_rank = f2_rank_only(columns)
    assert unit_image_rank <= full_rank
    relative = full_rank - unit_image_rank
    assert relative <= 20
    return {
        "full_character_rank": full_rank,
        "unit_character_image_rank": unit_image_rank,
        "x_only_character_rank": x_only_rank,
        "observed_x_rank_modulo_unit_character_image": relative,
        "all_nonempty_x_products_separated_from_unit_image": relative == 20,
        "non_sign_aggregate_relation_names": [
            names for names in f2_rank_and_relations(columns, max(map(int.bit_length, columns), default=0))["relation_names"]
            if names != ["minus_one"]
        ],
    }


def combine_columns(accumulated, new_rows):
    # Matrix is three rows (embeddings) by 23 candidates. Append coordinates.
    assert len(new_rows) == 3 and all(len(row) == 23 for row in new_rows)
    if not accumulated:
        return [sum(bit << (3 * j + e) for e, row in enumerate(new_rows)
                    for j, bit in enumerate(row)) for j in range(23)]
    old_coordinates = max((value.bit_length() for value in accumulated), default=0)
    # Use the explicit prior coordinate count supplied through list length metadata
    raise AssertionError("internal: use append_columns with coordinate count")


def append_columns(old, old_coordinates, rows):
    assert len(old) == 23
    return [old[j] | sum(rows[e][j] << (old_coordinates + e) for e in range(3))
            for j in range(23)]


def unit_residues_and_audit(unit_path: Path, rows, isos, q: int):
    residues = [[1, 1, 1], [1, 1, 1]]
    counts = [0, 0]
    l1_bits = [0, 0]
    negative = [0, 0]
    max_bits = [0, 0]
    last = [-1, -1]
    union = set()
    digest = hashlib.sha256()
    with unit_path.open("r", encoding="ascii", newline="") as stream:
        for line_number, line in enumerate(stream, 1):
            digest.update((line.rstrip("\r\n") + "\n").encode("ascii"))
            candidate_text, row_text, weight_text = line.split()
            candidate, i, w = int(candidate_text), int(row_text), int(weight_text)
            assert 0 <= candidate <= 1 and 0 <= i < NROW and i > last[candidate] and w != 0
            last[candidate] = i
            counts[candidate] += 1
            union.add(i)
            l1_bits[candidate] += abs(w).bit_length()
            max_bits[candidate] = max(max_bits[candidate], abs(w).bit_length())
            negative[candidate] += w < 0
            a, b = rows[i]
            for e, iso in enumerate(isos):
                z = (a + b * iso) % q
                assert z != 0, (q, "unit raw zero", i, e)
                term = fermat_signed_power(z, w, q)
                residues[candidate][e] = residues[candidate][e] * term % q
        # No iteration protocol hidden here: every line is one literal weight.
    assert counts == [78261, 78262]
    assert len(union) == 78263
    assert l1_bits == [2784540248, 2784615673]
    assert max_bits == [35587, 35588]
    assert negative == [39179, 39217]
    assert digest.hexdigest() == EXPECTED_UNIT_STREAM_SHA256
    for candidate in range(2):
        norm = residues[candidate][0] * residues[candidate][1] * residues[candidate][2] % q
        assert norm in (1, q - 1), (q, candidate, norm)
    return [row[:] for row in residues]


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root", type=Path, required=True)
    ap.add_argument("--raw-input", type=Path, required=True)
    ap.add_argument("--weights", type=Path, required=True)
    ap.add_argument("--unit-weights", type=Path, required=True)
    ap.add_argument("--weight-verification", type=Path, required=True)
    ap.add_argument("--accepted-q", type=int, default=12,
                    help="maximum accepted split primes; stop earlier if rank 22 is reached")
    ap.add_argument("--max-k", type=int, default=5000,
                    help="explicit deterministic candidate bound, not a timeout")
    ap.add_argument("--json", type=Path, required=True)
    args = ap.parse_args()
    assert sys.flags.optimize == 0
    assert 1 <= args.accepted_q <= 32 and 0 <= args.max_k < 150000000
    root = args.root.resolve(strict=True)
    raw_input = args.raw_input.resolve(strict=True)
    weights = args.weights.resolve(strict=True)
    unit_weights = args.unit_weights.resolve(strict=True)
    verification = json.loads(args.weight_verification.resolve(strict=True).read_text(encoding="utf-8"))
    assert verification["format"] == "K28_LITERAL_WEIGHT_REPLAY_V1"
    assert verification["raw_columns_checked"] == NRAWCOL
    assert verification["weights_sha256"] == sha256(weights)
    assert verification["raw_drops_zero_based"] == DROPS
    C = source_ints(root / "proof/K28Cubic.lean")
    rows = read_raw_rows(raw_input, C)
    wt, active, nonzero = load_weights(weights)
    assert nonzero == verification["nonzero_counts_per_t"]
    small_finite_field_test()
    print(f"DETERMINISTIC_Q_POLICY base={BASE_Q} step=12 max_k={args.max_k} accepted_cap={args.accepted_q} "
          "purpose=add_character_coordinates_after_3x23_rank_bound stop_early_at_rank22=True", flush=True)
    start = time.perf_counter()
    accumulated = [0] * 23
    coordinates = 0
    accepted = []
    rejects = {"composite": 0, "not_totally_split": 0, "zero_raw_factor": 0}
    stop_reason = "accepted_q_cap"
    for k in range(args.max_k + 1):
        q = BASE_Q + 12 * k
        assert q % 12 == 1 and q < 2**32
        prime, divisor = prime_trial_division(q)
        if not prime:
            rejects["composite"] += 1
            print(f"Q_CANDIDATE k={k} q={q} status=SKIP_COMPOSITE divisor={divisor}", flush=True)
            continue
        assert C["c1"] % q and C["Dfield"] % q
        q_start = time.perf_counter()
        roots = split_h(q, C)
        if roots is None:
            rejects["not_totally_split"] += 1
            print(f"Q_CANDIDATE k={k} q={q} status=SKIP_NOT_TOTALLY_SPLIT prime_proved=True", flush=True)
            continue
        inverse_c1 = pow(C["c1"] % q, -1, q)
        isos = [(-(r + C["k"]) * inverse_c1) % q for r in roots]
        assert len(set(isos)) == 3
        f_coefficients = [C["c4"], C["c3"], C["c2"], C["c1"]]
        assert all(peval(f_coefficients, z, q) == 0 for z in isos)
        assert all((C["c1"] * z + r + C["k"]) % q == 0 for z, r in zip(isos, roots))
        zero_examples = []
        for i, (a, b) in enumerate(rows):
            for e, zeta in enumerate(isos):
                if (a + b * zeta) % q == 0:
                    zero_examples.append((i, e))
                    if len(zero_examples) == 8:
                        break
            if len(zero_examples) == 8:
                break
        if zero_examples:
            rejects["zero_raw_factor"] += 1
            print(f"Q_CANDIDATE k={k} q={q} status=SKIP_ZERO_RAW_FACTOR examples={zero_examples}", flush=True)
            continue
        print(f"Q_ACCEPT k={k} q={q} prime_trial_division_proved=True roots={roots} raw_isos={isos}", flush=True)
        # candidates 3..22 are x_0..x_19, each with three residues.
        x_residues = [[1, 1, 1] for _ in range(NT)]
        for i, (a, b) in enumerate(rows):
            terms = active[i]
            if not terms:
                continue
            for e, iso in enumerate(isos):
                z = (a + b * iso) % q
                assert z != 0
                z2 = z * z % q
                for t, weight in terms:
                    if weight == 1:
                        term = z
                    elif weight == 2:
                        term = z2
                    else:
                        assert weight == 3
                        term = z2 * z % q
                    x_residues[t][e] = x_residues[t][e] * term % q
        print(f"Q_LITERAL_X_RESIDUES_COMPLETE q={q} nonzero_terms={sum(nonzero)} all_raw_factors_checked_nonzero=True", flush=True)
        units = unit_residues_and_audit(unit_weights, rows, isos, q)
        residues = [[q - 1] * 3] + units + x_residues
        assert len(residues) == 23 and all(len(candidate) == 3 for candidate in residues)
        character_rows = [[euler_bit(residues[candidate][e], q) for candidate in range(23)]
                          for e in range(3)]
        # Sign/multiplicativity cross-checks independent of the rank code.
        for candidate in range(23):
            for e in range(3):
                value = residues[candidate][e]
                assert pow(value, q, q) == value
                assert pow(value * value % q, (q - 1) // 2, q) == 1
        assert character_rows == [[0] * 23 for _ in range(3)] or q % 4 == 1
        assert all(character_rows[e][0] == 0 for e in range(3))
        local_columns = append_columns([0] * 23, 0, character_rows)
        local = f2_rank_and_relations(local_columns, 3)
        accumulated = append_columns(accumulated, coordinates, character_rows)
        coordinates += 3
        aggregate = f2_rank_and_relations(accumulated, coordinates)
        separation = unit_separation_summary(accumulated)
        assert separation["full_character_rank"] == aggregate["rank"]
        record = {
            "k": k, "q": q, "roots": roots, "raw_isos": isos,
            "candidate_residues_order": NAMES,
            "candidate_residues_embedding_major": residues,
            "character_matrix_embedding_by_candidate": character_rows,
            "local_rank": local["rank"],
            "local_relation_names": local["relation_names"],
            "aggregate_rank_after_q": aggregate["rank"],
            "aggregate_unit_separation_after_q": separation,
            "unit_residues_u3_u4": units,
        }
        accepted.append(record)
        print(f"Q_CHARACTER_MATRIX q={q} candidate_order={NAMES} rows={character_rows}", flush=True)
        print(f"Q_RANK q={q} local_3x23_rank={local['rank']} aggregate_{coordinates}x23_rank={aggregate['rank']} "
              f"accepted_count={len(accepted)} seconds={time.perf_counter()-q_start:.6f}", flush=True)
        print(f"Q_LOCAL_RELATIONS q={q} relations={local['relation_names']}", flush=True)
        if aggregate["rank"] == 22:
            stop_reason = "rank_22_reached_finite_q1mod4_minus_one_coordinate_remains_zero"
            break
        if len(accepted) >= args.accepted_q:
            stop_reason = "accepted_q_cap"
            break
    else:
        stop_reason = "deterministic_max_k_exhausted"
    aggregate = f2_rank_and_relations(accumulated, coordinates)
    separation = unit_separation_summary(accumulated)
    assert separation["full_character_rank"] == aggregate["rank"]
    assert separation["non_sign_aggregate_relation_names"] == [
        names for names in aggregate["relation_names"] if names != ["minus_one"]
    ]
    result = {
        "format": "K28_TWO_TORSION_CHARACTER_PRIMARY_V1",
        "candidate_order": NAMES, "q_policy": {"base": BASE_Q, "step": 12, "max_k": args.max_k,
                                                 "accepted_cap": args.accepted_q},
        "source_cubic": str(root / "proof/K28Cubic.lean"),
        "source_cubic_sha256": sha256(root / "proof/K28Cubic.lean"),
        "field_constants": C,
        "raw_input": str(raw_input), "raw_input_sha256": sha256(raw_input),
        "weights": str(weights), "weights_sha256": sha256(weights),
        "unit_weights": str(unit_weights), "unit_weights_logical_lf_sha256": EXPECTED_UNIT_STREAM_SHA256,
        "weight_verification": verification,
        "accepted": accepted, "rejected_counts": rejects, "stop_reason": stop_reason,
        "character_coordinate_count": coordinates,
        "aggregate_columns_hex": [hex(value) for value in accumulated],
        "aggregate_f2": aggregate,
        "unit_separation": separation,
        "seconds": time.perf_counter() - start,
        "scope": "finite-field square-class witnesses only; observed rank is not a height-one ideal certificate",
        "ideal_valuations_certified": False,
        "actual_class_number_or_rank_claimed": False,
    }
    with args.json.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write("\n")
    assert sha256(args.json)
    print(f"AGGREGATE_F2_RANK rank={aggregate['rank']} coordinates={coordinates} accepted_q={[r['q'] for r in accepted]}", flush=True)
    print(f"AGGREGATE_F2_INDEPENDENT {aggregate['independent_candidate_indices']}", flush=True)
    print(f"AGGREGATE_F2_RELATIONS {aggregate['relation_names']}", flush=True)
    print(f"UNIT_SEPARATION {separation}", flush=True)
    print("ASSURANCE finite characters reject square/principal products only when their character is nonvanishing; rank is not ideal certification", flush=True)
    print("STILL_REQUIRED exact full original principal valuations for every raw row and complete identification (x_t)=a_t^2, plus class-group semantic bridge", flush=True)
    print("NOT_CLAIMED actual_class_number rank_elkies28 ordinary_generation full_unit_basis h=n h<2^21", flush=True)
    print(f"PRIMARY_CHARACTER_PROBE_COMPLETE json={args.json.resolve()} stop_reason={stop_reason}", flush=True)


if __name__ == "__main__":
    main()
