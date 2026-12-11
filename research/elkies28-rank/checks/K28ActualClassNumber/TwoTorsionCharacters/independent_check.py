#!/usr/bin/env python3
"""Second, independent exact replay of a K28_TWO_TORSION_CHARACTER_PRIMARY_V1 file.

No code or finite-field routine is imported from character_probe.py.  Roots are
checked by symmetric-function reconstruction, inverses by extended Euclid, and
signed powers by a separate square-and-multiply loop.  Every candidate residue,
not just its printed Euler bit, is recomputed for every accepted prime.  Rank,
relations, and nonvanishing combinations are checked from those fresh values.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import time

sys.set_int_max_str_digits(20000)
ROWS = 149155
CANDIDATES = 23
EXPECTED_UNIT_LF = "88fc5090a979c6f6b4b9d127d535f883f0ec71b8719785e20cf88941e93ae114"


def file_hash(path):
    answer = hashlib.sha256()
    with open(path, "rb") as source:
        while True:
            block = source.read(4 * 1024 * 1024)
            if not block:
                return answer.hexdigest()
            answer.update(block)


def cubic_constants(path):
    source = path.read_text(encoding="utf-8")
    result = {}
    for key in ("c1", "c2", "c3", "c4", "k", "cubA", "cubC", "Dfield"):
        found = re.findall(rf"(?m)^def {key} : ℤ :=\s*(-?\d+)", source)
        assert len(found) == 1, key
        result[key] = int(found[0])
    assert 3 * result["k"] == result["c2"]
    return result


def read_ab(path, constants):
    # Independent authentication via the polynomial relation, rather than
    # accepting a decimal residue or normalized element from the first run.
    answer = []
    with open(path, "r", encoding="ascii") as source:
        for expected, text in enumerate(source):
            tokens = text.strip()[1:-1].split(",")
            assert len(tokens) == 4
            a, b, numerator, denominator = [int(token) for token in tokens]
            shift = b * constants["k"] - a * constants["c1"]
            exact = -(shift * shift * shift) - constants["cubA"] * shift * b * b + constants["cubC"] * b * b * b
            assert denominator > 0 and numerator != 0 and (a or b)
            assert exact * denominator == numerator * constants["c1"]**3, expected
            answer.append((a, b))
    assert len(answer) == ROWS
    return answer


def dense_weights(path):
    result = []
    with open(path, "r", encoding="ascii", newline="") as source:
        assert next(source).rstrip("\n") == "K28_LITERAL_WEIGHTS_V1 20 149155"
        assert next(source).rstrip("\n") == "# rawDrops [0, 5, 11, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33]"
        for i in range(ROWS):
            tokens = next(source).split()
            assert len(tokens) == 21 and int(tokens.pop(0)) == i
            entries = bytes(int(token) for token in tokens)
            assert len(entries) == 20 and all(entry <= 3 for entry in entries)
            result.append(entries)
        assert next(source).strip() == "# checked theorem Elkies28.K28ActualModFourMath.literal_checked"
        assert source.read() == ""
    return result


def inverse_extended(value, prime):
    # Returns a genuine inverse or rejects a zero/nonunit residue.
    old_r, r = value % prime, prime
    old_s, s = 1, 0
    while r:
        quotient = old_r // r
        old_r, r = r, old_r - quotient * r
        old_s, s = s, old_s - quotient * s
    assert old_r == 1 and value % prime != 0
    assert old_s * value % prime == 1
    return old_s % prime


def modular_power(base, exponent, prime):
    assert exponent >= 0
    result = 1
    base %= prime
    while exponent > 0:
        if exponent % 2:
            result = (result * base) % prime
        exponent //= 2
        if exponent:
            base = (base * base) % prime
    return result


def signed_power_separate(value, exponent, prime):
    if exponent < 0:
        base = inverse_extended(value, prime)
        exponent = (-exponent) % (prime - 1)
    else:
        base = value % prime
        assert base
        exponent %= prime - 1
    return modular_power(base, exponent, prime)


def independent_prime_test(prime):
    if prime < 2:
        return False
    # A different loop structure from trial-divide-odds-only in the first code.
    return all(prime % divisor for divisor in range(2, math.isqrt(prime) + 1))


def roots_and_embeddings(record, constants):
    q = record["q"]
    assert independent_prime_test(q) and q % 12 == 1
    roots = record["roots"]
    assert len(roots) == 3 and len(set(roots)) == 3
    A, C = constants["cubA"], constants["cubC"]
    for root in roots:
        assert 0 <= root < q
        assert (root**3 + A * root + C) % q == 0
        assert (3 * root * root + A) % q != 0
    # Degree three plus these three coefficient identities proves that the
    # supplied simple roots exhaust h, without using the first root finder.
    r0, r1, r2 = roots
    assert (r0 + r1 + r2) % q == 0
    assert (r0 * r1 + r0 * r2 + r1 * r2 - A) % q == 0
    assert (r0 * r1 * r2 + C) % q == 0
    inverse = inverse_extended(constants["c1"], q)
    isos = [(-(root + constants["k"]) * inverse) % q for root in roots]
    assert isos == record["raw_isos"]
    for iso, root in zip(isos, roots):
        raw_value = (((constants["c1"] * iso + constants["c2"]) * iso +
                      constants["c3"]) * iso + constants["c4"]) % q
        assert raw_value == 0
        assert (constants["c1"] * iso + constants["k"] + root) % q == 0
    return isos


def replay_units(path, raw, isos, q):
    result = [[1, 1, 1], [1, 1, 1]]
    count = [0, 0]
    negatives = [0, 0]
    l1 = [0, 0]
    largest = [0, 0]
    previous = [-1, -1]
    union = set()
    lf_hash = hashlib.sha256()
    with open(path, "r", encoding="ascii", newline="") as source:
        for text in source:
            lf_hash.update((text.rstrip("\r\n") + "\n").encode("ascii"))
            fields = text.split()
            assert len(fields) == 3
            k, index, weight = int(fields[0]), int(fields[1]), int(fields[2])
            assert k in (0, 1) and 0 <= index < ROWS and previous[k] < index and weight != 0
            previous[k] = index
            count[k] += 1
            negatives[k] += weight < 0
            l1[k] += abs(weight).bit_length()
            largest[k] = max(largest[k], abs(weight).bit_length())
            union.add(index)
            a, b = raw[index]
            for embedding in range(3):
                z = (a + b * isos[embedding]) % q
                assert z != 0
                # Full signed product, independently of the primary implementation.
                term = signed_power_separate(z, weight, q)
                result[k][embedding] = result[k][embedding] * term % q
    assert count == [78261, 78262]
    assert negatives == [39179, 39217]
    assert l1 == [2784540248, 2784615673]
    assert largest == [35587, 35588]
    assert len(union) == 78263
    assert lf_hash.hexdigest() == EXPECTED_UNIT_LF
    for unit in result:
        assert unit[0] * unit[1] * unit[2] % q in (1, q - 1)
    return result


def euler_separate(value, q):
    answer = modular_power(value, (q - 1) // 2, q)
    assert answer in (1, q - 1)
    return int(answer == q - 1)


def small_separate_field_test():
    for z in range(1, 13):
        assert inverse_extended(z, 13) * z % 13 == 1
        for exponent in (-27, -13, -2, -1, 0, 1, 2, 13, 27):
            assert signed_power_separate(z, exponent, 13) == pow(z, exponent % 12, 13)
        assert euler_separate(z * z % 13, 13) == 0
    print("SEPARATE_SMALL_FIELD_TEST_OK extended_Euclid=True manual_signed_square_multiply=True", flush=True)


def rank_low_pivot(columns):
    # Independent insertion implementation: least-significant pivot, no use of
    # the primary relation/witness objects while forming this rank.
    basis = {}
    rank = 0
    for original in columns:
        value = original
        while value:
            pivot = (value & -value).bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value
                rank += 1
                break
            value ^= basis[pivot]
    # Check a basis of the stated size, not just the arithmetic counter.
    assert rank == len(basis)
    return rank


def combination(columns, indices):
    result = 0
    for index in indices:
        result ^= columns[index]
    return result


def validate_primary_f2(primary, qrecords, matrices):
    # Recreate columns only from freshly recomputed character matrices.
    expected_names = ["minus_one", "u3", "u4"] + [f"x_{i}" for i in range(20)]
    assert primary["candidate_order"] == expected_names
    columns = []
    for candidate in range(CANDIDATES):
        bits = 0
        for qindex, matrix in enumerate(matrices):
            for embedding in range(3):
                bits |= matrix[embedding][candidate] << (3 * qindex + embedding)
        columns.append(bits)
    assert columns == [int(text, 16) for text in primary["aggregate_columns_hex"]]
    rank = rank_low_pivot(columns)
    claimed = primary["aggregate_f2"]
    assert rank == claimed["rank"]
    relation_vectors = [sum(1 << index for index in indices)
                        for indices in claimed["relation_subsets"]]
    assert rank_low_pivot(relation_vectors) == len(relation_vectors)
    for indices in claimed["relation_subsets"]:
        assert indices and combination(columns, indices) == 0
    independent_indices = claimed["independent_candidate_indices"]
    assert len(independent_indices) == rank
    independent_vectors = [sum(1 << coordinate for coordinate in range(3 * len(matrices))
                               if (columns[index] >> coordinate) & 1)
                           for index in independent_indices]
    # Reusing the actual column integers is enough here; relation_vectors above
    # have a different 23-bit coordinate space and cannot collide with this test.
    assert rank_low_pivot([columns[index] for index in independent_indices]) == rank
    assert independent_vectors == [columns[index] for index in independent_indices]
    # Relations printed as names and as indices must be the same statements.
    for indices, names in zip(claimed["relation_subsets"], claimed["relation_names"]):
        assert names == [expected_names[index] for index in indices]
    for witness in claimed["pivot_witnesses"]:
        value = combination(columns, witness["combination"])
        assert value == int(witness["nonvanishing_value_hex"], 16)
        assert value and ((value >> witness["coordinate"]) & 1)
    assert len(claimed["relation_subsets"]) + rank == CANDIDATES
    # Every per-q local rank and relation is also validated independently.
    for qindex, (record, matrix) in enumerate(zip(qrecords, matrices)):
        local_columns = [sum(matrix[e][candidate] << e for e in range(3))
                         for candidate in range(CANDIDATES)]
        assert rank_low_pivot(local_columns) == record["local_rank"]
        local_relation_vectors = []
        for names in record["local_relation_names"]:
            indices = [expected_names.index(name) for name in names]
            assert combination(local_columns, indices) == 0
            local_relation_vectors.append(sum(1 << index for index in indices))
        assert len(local_relation_vectors) + record["local_rank"] == CANDIDATES
        assert rank_low_pivot(local_relation_vectors) == len(local_relation_vectors)
        if "aggregate_unit_separation_after_q" in record:
            mask = (1 << (3 * (qindex + 1))) - 1
            prefix = [value & mask for value in columns]
            unit_image_rank = rank_low_pivot(prefix[1:3])
            expected = record["aggregate_unit_separation_after_q"]
            assert expected["full_character_rank"] == rank_low_pivot(prefix)
            assert expected["unit_character_image_rank"] == unit_image_rank
            assert expected["x_only_character_rank"] == rank_low_pivot(prefix[3:])
            assert expected["observed_x_rank_modulo_unit_character_image"] == expected["full_character_rank"] - unit_image_rank
            assert expected["all_nonempty_x_products_separated_from_unit_image"] == (expected["observed_x_rank_modulo_unit_character_image"] == 20)
    unit_image_rank = rank_low_pivot(columns[1:3])
    x_only_rank = rank_low_pivot(columns[3:])
    summary = {
        "full_character_rank": rank,
        "unit_character_image_rank": unit_image_rank,
        "x_only_character_rank": x_only_rank,
        "observed_x_rank_modulo_unit_character_image": rank - unit_image_rank,
        "all_nonempty_x_products_separated_from_unit_image": rank - unit_image_rank == 20,
        "non_sign_aggregate_relation_names": [names for names in claimed["relation_names"] if names != ["minus_one"]],
    }
    if "unit_separation" in primary:
        assert primary["unit_separation"] == summary
    return columns, rank, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primary", type=Path)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--raw-input", type=Path, required=True)
    parser.add_argument("--weights", type=Path, required=True)
    parser.add_argument("--unit-weights", type=Path, required=True)
    parser.add_argument("--json", type=Path, required=True)
    args = parser.parse_args()
    assert sys.flags.optimize == 0
    root = args.root.resolve(strict=True)
    primary_path = args.primary.resolve(strict=True)
    primary = json.loads(primary_path.read_text(encoding="utf-8"))
    assert primary["format"] == "K28_TWO_TORSION_CHARACTER_PRIMARY_V1"
    assert len(primary["accepted"]) <= primary["q_policy"]["accepted_cap"]
    raw_path = args.raw_input.resolve(strict=True)
    weights_path = args.weights.resolve(strict=True)
    unit_path = args.unit_weights.resolve(strict=True)
    assert primary["raw_input_sha256"] == file_hash(raw_path)
    assert primary["weights_sha256"] == file_hash(weights_path)
    cubic_path = root / "proof/K28Cubic.lean"
    assert primary["source_cubic_sha256"] == file_hash(cubic_path)
    constants = cubic_constants(cubic_path)
    assert constants == primary["field_constants"]
    raw = read_ab(raw_path, constants)
    weights = dense_weights(weights_path)
    small_separate_field_test()
    matrices = []
    for record in primary["accepted"]:
        started = time.perf_counter()
        q = record["q"]
        assert q == primary["q_policy"]["base"] + primary["q_policy"]["step"] * record["k"]
        isos = roots_and_embeddings(record, constants)
        # All rows, including rows with even weights, must be nonzero.  No
        # inverse-of-zero exemption is permitted.
        for a, b in raw:
            for iso in isos:
                assert (a + b * iso) % q != 0
        x = [[[1, 1, 1][e] for e in range(3)] for _ in range(20)]
        for index, (a, b) in enumerate(raw):
            entries = weights[index]
            for embedding, iso in enumerate(isos):
                z = (a + b * iso) % q
                powers = (1, z, z * z % q, z * z * z % q)
                for t in range(20):
                    x[t][embedding] = x[t][embedding] * powers[entries[t]] % q
        units = replay_units(unit_path, raw, isos, q)
        residues = [[q - 1, q - 1, q - 1]] + units + x
        assert residues == record["candidate_residues_embedding_major"], q
        assert units == record["unit_residues_u3_u4"]
        matrix = [[euler_separate(residues[candidate][embedding], q)
                   for candidate in range(CANDIDATES)] for embedding in range(3)]
        assert matrix == record["character_matrix_embedding_by_candidate"]
        # Field and character sign checks, including q=1 mod 4's expected -1.
        assert all(row[0] == 0 for row in matrix)
        for candidate in residues:
            for value in candidate:
                assert modular_power(value, q, q) == value
                assert euler_separate(value * value % q, q) == 0
        matrices.append(matrix)
        print(f"SECOND_FULL_Q_REPLAY_OK q={q} roots_complete=True nonzero_all_rows=True "
              f"all_23x3_residues_exact=True characters_exact=True seconds={time.perf_counter()-started:.6f}", flush=True)
    columns, rank, separation = validate_primary_f2(primary, primary["accepted"], matrices)
    result = {
        "format": "K28_TWO_TORSION_CHARACTER_INDEPENDENT_V1",
        "primary": str(primary_path), "primary_sha256": file_hash(primary_path),
        "accepted_q": [record["q"] for record in primary["accepted"]],
        "all_candidate_residues_recomputed": True,
        "roots_checked_by_symmetric_completion": True,
        "inverse_implementation": "extended Euclid with nonzero assertion",
        "power_implementation": "separate manual square-and-multiply",
        "rank": rank,
        "unit_separation": separation,
        "coordinates": 3 * len(matrices),
        "verified_relation_subsets": primary["aggregate_f2"]["relation_subsets"],
        "verified_independent_candidate_indices": primary["aggregate_f2"]["independent_candidate_indices"],
        "finite_q1mod4_minus_one_is_square": True,
        "actual_class_number_or_rank_claimed": False,
        "height_one_ideal_certificate": False,
    }
    with args.json.open("x", encoding="utf-8", newline="\n") as destination:
        json.dump(result, destination, indent=2, sort_keys=True)
        destination.write("\n")
    print(f"SECOND_AGGREGATE_F2_VERIFIED rank={rank} coordinates={3*len(matrices)} "
          f"relations={primary['aggregate_f2']['relation_names']}", flush=True)
    print(f"SECOND_UNIT_SEPARATION {separation}", flush=True)
    print("SECOND_ASSURANCE exact finite-field character witnesses only; not height-one valuations or an ideal certificate", flush=True)
    print(f"INDEPENDENT_CHARACTER_CHECK_COMPLETE json={args.json.resolve()}", flush=True)


if __name__ == "__main__":
    main()
