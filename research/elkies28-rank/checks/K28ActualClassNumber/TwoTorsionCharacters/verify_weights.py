#!/usr/bin/env python3
"""Independent full replay of literal W times the signed raw CSR modulo four.

This is deliberately a full 20 by 149155 by 92945 column check, including
columns that are globally zero.  It checks the doubled raw selectors and does
not use the retained 92638-column mod-2 rank as a substitute.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
from pathlib import Path
import sys

NWEIGHT = 20
NROW = 149155
NCOL = 92945
DROPS = [0, 5, 11, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33]


def small_orientation_test() -> None:
    # W times A, with rows of W selecting signed combinations of rows of A.
    w = ([1, -2], [3, 0])
    a = ({0: 1, 1: -1, 2: 2}, {0: 2, 1: 1})
    got = [[sum(w[t][i] * a[i].get(c, 0) for i in range(2))
            for c in range(3)] for t in range(2)]
    assert got == [[-3, -3, 2], [3, -3, 6]], got
    # The literalLane convention is low bit + twice high bit, not a bit mask.
    assert [((mask & 1) + 2 * ((mask >> 1) & 1)) for mask in range(4)] == [0, 1, 2, 3]
    print("SMALL_ORIENTATION_TEST_OK W_times_A signed_integer=True intLane=low_plus_2_high", flush=True)


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(8 * 1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def load_weights(path: Path):
    columns = [bytearray(NROW) for _ in range(NWEIGHT)]
    active = [None] * NROW
    seen = 0
    nonzero = [0] * NWEIGHT
    odd = [0] * NWEIGHT
    with path.open("r", encoding="ascii", newline="") as stream:
        assert stream.readline().strip() == f"K28_LITERAL_WEIGHTS_V1 {NWEIGHT} {NROW}"
        drop_line = stream.readline().strip()
        prefix = "# rawDrops "
        assert drop_line.startswith(prefix)
        drops = ast.literal_eval(drop_line[len(prefix):])
        assert drops == DROPS and len(set(drops)) == NWEIGHT
        for i in range(NROW):
            fields = stream.readline().split()
            assert len(fields) == NWEIGHT + 1, (i, len(fields))
            assert int(fields[0]) == i
            values = [int(x) for x in fields[1:]]
            assert all(0 <= x <= 3 for x in values), (i, values)
            terms = []
            for t, value in enumerate(values):
                columns[t][i] = value
                if value:
                    nonzero[t] += 1
                    odd[t] += value & 1
                    terms.append((t, value))
            active[i] = tuple(terms)
            seen += 1
        assert stream.readline().strip() == "# checked theorem Elkies28.K28ActualModFourMath.literal_checked"
        assert stream.read() == "", "extra content after literal weight stream"
    assert seen == NROW
    print(f"LITERAL_WEIGHT_STREAM_OK rows={seen} columns_per_row=20 entries={seen*NWEIGHT}", flush=True)
    print(f"LITERAL_WEIGHT_NONZERO_COUNTS {nonzero}", flush=True)
    print(f"LITERAL_WEIGHT_ODD_COUNTS {odd}", flush=True)
    print(f"LITERAL_RAW_DROPS {drops}", flush=True)
    return columns, active, drops, nonzero, odd


def replay_raw(active, drops, raw_path: Path):
    sums = [bytearray(NCOL) for _ in range(NWEIGHT)]
    used = bytearray(NCOL)
    nnz = 0
    with raw_path.open("r", encoding="ascii", newline="") as stream:
        assert stream.readline().strip() == f"# rows {NROW} columns {NCOL}"
        for i in range(NROW):
            line = stream.readline()
            assert line != "", f"raw CSR ends at row {i}"
            previous = -1
            terms = active[i]
            for token in line.split():
                c_text, v_text = token.split(":", 1)
                c, value = int(c_text), int(v_text)
                assert 0 <= c < NCOL and previous < c and value != 0, (i, token)
                previous = c
                used[c] = 1
                nnz += 1
                for t, weight in terms:
                    # bytearray keeps the complete running sum modulo four.
                    sums[t][c] = (sums[t][c] + weight * value) & 3
        assert stream.read() == "", "raw CSR has records after the declared rows"
    used_count = sum(used)
    assert used_count == 92638, used_count
    empty = NCOL - used_count
    assert empty == 307, empty
    print(f"RAW_CSR_GRAMMAR_AND_COVERAGE_OK rows={NROW} columns={NCOL} "
          f"nonempty_columns={used_count} globally_empty_columns={empty} nnz={nnz}", flush=True)
    for t in range(NWEIGHT):
        wanted = bytearray(NCOL)
        wanted[drops[t]] = 2
        if sums[t] != wanted:
            mismatch = next(c for c in range(NCOL) if sums[t][c] != wanted[c])
            raise AssertionError(("WA_mod4_mismatch", t, mismatch, sums[t][mismatch], wanted[mismatch]))
        assert sums[t][drops[t]] == 2
    print(f"FULL_RAW_WA_MOD4_OK shape=20x{NCOL} all_zero_columns_included=True "
          f"equation=W_rawEntry_equals_2_rawSelectors raw_drops={drops}", flush=True)
    return nnz, used_count, empty


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("weights", type=Path)
    ap.add_argument("raw_csr", type=Path)
    ap.add_argument("--json", type=Path, required=True, help="exclusive JSON result path")
    args = ap.parse_args()
    assert sys.flags.optimize == 0, "run without PYTHONOPTIMIZE"
    weights = args.weights.resolve(strict=True)
    raw = args.raw_csr.resolve(strict=True)
    small_orientation_test()
    weight_hash = digest(weights)
    raw_hash = digest(raw)
    _, active, drops, nonzero, odd = load_weights(weights)
    nnz, used, empty = replay_raw(active, drops, raw)
    result = {
        "format": "K28_LITERAL_WEIGHT_REPLAY_V1",
        "weights": str(weights), "weights_sha256": weight_hash,
        "raw_csr": str(raw), "raw_csr_sha256": raw_hash,
        "shape": [NWEIGHT, NROW], "weight_entry_range": [0, 3],
        "zero_based": True, "raw_drops_zero_based": drops,
        "nonzero_counts_per_t": nonzero, "odd_counts_per_t": odd,
        "raw_columns_checked": NCOL, "raw_nonempty_columns": used,
        "raw_globally_empty_columns": empty, "raw_nnz": nnz,
        "equation": "sum_i W[t,i]*rawEntry[i,c] == (2 if c==rawDrops[t] else 0) mod 4",
        "ideal_valuations_certified": False,
        "actual_class_number_or_rank_claimed": False,
    }
    args.json.resolve().parent.mkdir(parents=True, exist_ok=True)
    with args.json.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(f"WEIGHT_REPLAY_JSON {args.json.resolve()} sha256={digest(args.json)}", flush=True)
    print("VERIFICATION_BOUNDARY exact_WA_mod4_only; no ideal valuation, principal ideal, unit, or class number conclusion", flush=True)
    print("FULL_LITERAL_WEIGHT_VERIFICATION_COMPLETE", flush=True)


if __name__ == "__main__":
    main()
