"""Optional POST-PRODUCTION comparison, never imported by the producer.

Run only after replay.py has completed a full native generation.  This helper
reads the explicitly named old candidate corpus strictly for a separate diff;
it cannot alter the generated source data and is not an arithmetic certificate.
It may also diff J-00.tsv ... J-19.tsv from the independent existing verifier
against the freshly generated half vectors.

Example:
 python compare_existing.py --generated FRESH/candidate-tables \
   --existing OLD/candidate-tables --output-dir NEW_PRIVATE_COMPARISON
"""
from __future__ import annotations
import argparse
import ast
import hashlib
import json
from pathlib import Path
import sys

if sys.version_info[:2] != (3, 12):
    raise RuntimeError("Standard CPython 3.12 is required")
if sys.flags.optimize:
    raise RuntimeError("PYTHONOPTIMIZE/-O is forbidden; checkpoint " + str(sys.flags.optimize))
sys.dont_write_bytecode = True


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def load_table(path: Path) -> dict[int, list]:
    result = {}
    with path.open(encoding="ascii") as stream:
        for line_no, text in enumerate(stream, 1):
            if not text.strip():
                continue
            row = ast.literal_eval(text)
            if (type(row) is not list or len(row) != 4 or type(row[3]) is not list
                    or len(row[3]) != 20 or any(type(v) is not int for v in row[:3] + row[3])):
                raise ValueError((str(path), line_no, "four-field exact integer record required"))
            p, k, col, values = row
            key = p * 4 + k
            if p <= 1 or not 1 <= k <= 3 or col < -1 or col >= 92945:
                raise ValueError((str(path), line_no, "invalid branch namespace"))
            if key in result:
                raise ValueError((str(path), line_no, "duplicate key", key))
            result[key] = [p, k, col, values]
    if len(result) != 73927:
        raise ValueError((str(path), "post-production comparison requires exactly 73927 rows", len(result)))
    return result


def sample(items: list, limit: int = 32):
    return {"count": len(items), "first": items[:limit], "truncated": len(items) > limit}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--generated", required=True, type=Path, help="fresh candidate-tables directory")
    ap.add_argument("--existing", required=True, type=Path, help="old corpus, read only after generation")
    ap.add_argument("--old-j", type=Path, help="optional independently replayed old/fresh sparse J directory")
    ap.add_argument("--output-dir", required=True, type=Path, help="new private comparison directory")
    args = ap.parse_args()
    generated = args.generated.resolve()
    existing = args.existing.resolve()
    out = args.output_dir.resolve()
    if out.exists():
        raise RuntimeError("fresh private comparison output directory required: " + str(out))
    if generated == existing:
        raise ValueError("generated and existing candidate directories must be distinct")
    for directory in (generated, existing):
        for name in ("aggregate.gp", "half.gp"):
            if not (directory / name).is_file():
                raise FileNotFoundError(directory / name)
    ga = load_table(generated / "aggregate.gp")
    gh = load_table(generated / "half.gp")
    oa = load_table(existing / "aggregate.gp")
    oh = load_table(existing / "half.gp")
    full_diff = [{"key": key, "generated": ga[key], "existing": oa[key]}
                 for key in sorted(ga.keys() & oa.keys()) if ga[key] != oa[key]]
    half_diff = [{"key": key, "generated": gh[key], "existing": oh[key]}
                 for key in sorted(gh.keys() & oh.keys()) if gh[key] != oh[key]]
    fresh_internal = []
    for key in sorted(ga.keys() & gh.keys()):
        if ga[key][:3] != gh[key][:3] or any(a != 2 * h for a, h in zip(ga[key][3], gh[key][3])):
            fresh_internal.append(key)
    result = {
        "phase": "POST_PRODUCTION_READ_ONLY_COMPARISON_NOT_CERTIFICATE",
        "generated": str(generated), "existing": str(existing),
        "full_missing_in_generated": sample(sorted(oa.keys() - ga.keys())),
        "full_missing_in_existing": sample(sorted(ga.keys() - oa.keys())),
        "half_missing_in_generated": sample(sorted(oh.keys() - gh.keys())),
        "half_missing_in_existing": sample(sorted(gh.keys() - oh.keys())),
        "full_differing_records": sample(full_diff), "half_differing_records": sample(half_diff),
        "fresh_non-half_or_branch_mismatches": sample(fresh_internal),
        "sha256": {str(path): sha(path) for path in
                   (generated / "aggregate.gp", generated / "half.gp",
                    existing / "aggregate.gp", existing / "half.gp")},
        "tables_equal_exactly": (ga == oa and gh == oh and not fresh_internal),
        "class_number_or_selector_class_equality_claimed": False,
    }
    if args.old_j is not None:
        old_j = args.old_j.resolve()
        fresh_nonzero = [set() for _ in range(20)]
        for key, (p, k, col, values) in gh.items():
            for t, value in enumerate(values):
                if value:
                    fresh_nonzero[t].add((p, k, col, value))
        j_report = {"old_j": str(old_j), "components": []}
        for t in range(20):
            source = old_j / f"J-{t:02d}.tsv"
            actual = set()
            actual_branches = set()
            with source.open(encoding="ascii") as stream:
                header = next(stream)
                if not header.startswith("#"):
                    raise ValueError((str(source), "explicit header required"))
                for line_no, text in enumerate(stream, 2):
                    if not text.strip():
                        continue
                    fields = text.split()
                    if len(fields) != 4:
                        raise ValueError((str(source), line_no, "four TSV integers required"))
                    p, k, col, exp = map(int, fields)
                    if not 1 <= k <= 3 or col < -1 or exp == 0:
                        raise ValueError((str(source), line_no, "invalid sparse J record"))
                    item = (p, k, col, exp)
                    if (p, k, col) in actual_branches:
                        raise ValueError((str(source), line_no, "duplicate sparse J branch"))
                    actual_branches.add((p, k, col))
                    actual.add(item)
            expected = fresh_nonzero[t]
            j_report["components"].append({
                "t": t, "fresh_nonzero_count": len(expected), "old_nonzero_count": len(actual),
                "missing_in_generated": sample(sorted(actual - expected)),
                "missing_in_existing": sample(sorted(expected - actual)),
                "equal": actual == expected,
            })
        j_report["all_twenty_exactly_equal"] = all(x["equal"] for x in j_report["components"])
        j_report["total_nonzero_fresh"] = sum(len(x) for x in fresh_nonzero)
        result["independent_sparse_J_comparison"] = j_report
    out.mkdir(parents=True)
    (out / "comparison.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"post_production_comparison": True,
                      "tables_equal_exactly": result["tables_equal_exactly"],
                      "sparse_J_equal": result.get("independent_sparse_J_comparison", {}).get("all_twenty_exactly_equal"),
                      "output_dir": str(out),
                      "not_an_arithmetic_certificate": True}, indent=2))
    j_match = result.get("independent_sparse_J_comparison", {}).get("all_twenty_exactly_equal", True)
    if not result["tables_equal_exactly"] or not j_match:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
