"""Export source-labelled ordinary rawPrime data, not a valuation claim.

It follows the actual ordered rawData tables to the exact RootDatum literals.
Later native arithmetic must independently test each translated root/grid on
PARI idealprimedec; these TSV rows are labels, not guessed GP positions.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import pathlib
import re
import sys
from datetime import datetime, timezone

if sys.version_info[:2] != (3, 12):
    raise RuntimeError("Standard CPython 3.12 is required")

def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof-root', required=True, type=pathlib.Path,
                        help='repository root containing the proof directory')
    parser.add_argument('--output-dir', required=True, type=pathlib.Path,
                        help='fresh private output directory')
    args = parser.parse_args()
    ROOT = args.proof_root.resolve()
    out = args.output_dir.resolve()
    if out.exists():
        raise RuntimeError("fresh destination required: " + str(out))
    h = hashlib.sha256()
    definitions: dict[tuple[str, str], tuple[int, int, int, int, str]] = {}
    for source in sorted((ROOT / "proof/roots").glob("K28[A-Z][0-9][0-9][0-9].lean")):
        raw = source.read_bytes()
        h.update(str(source.relative_to(ROOT)).encode())
        h.update(raw)
        text = raw.decode("utf-8")
        pattern = (r"\bdef (datum\d+) : Datum :=\s*"
                   r"⟨\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),")
        for match in re.finditer(pattern, text):
            raw_col, prime, raw_root, translated = map(int, match.groups()[1:])
            if not 0 <= raw_root < prime:
                raise ValueError(("rawRoot range", source, match[1], raw_root, prime))
            line = text.count("\n", 0, match.start()) + 1
            definitions[(source.stem, match[1])] = (prime, raw_col, raw_root, translated,
                                                     f"{source.relative_to(ROOT).as_posix()}:{line}")
    labelled_rows: list[tuple[int, int, int, int, str, str]] = []
    unresolved: list[tuple[int, str]] = []
    for source_index in range(465):
        source = ROOT / f"proof/raw/K28C{source_index:03d}.lean"
        raw = source.read_bytes()
        h.update(str(source.relative_to(ROOT)).encode())
        h.update(raw)
        lines = raw.decode("utf-8").splitlines()
        active = False
        for lineno, line in enumerate(lines):
            if line.startswith("def rawData : List Column := ["):
                active = True
                continue
            if active and line.startswith("]"):
                active = False
            if not active:
                continue
            m = re.search(r"Elkies28\.(K28[A-Z]\d{3})\.(datum\d+)", line)
            if not m:
                m = re.search(r"Elkies28\.K28Special\.column(\d+)", line)
                if m:
                    n = int(m[1])
                    if n not in set(range(15)) | {4899, 4900}:
                        raise ValueError(("unexpected-special", source, lineno+1, n, len(labelled_rows), line))
                    labelled_rows.append((n, -1, -1, -1, "special", f"{source.relative_to(ROOT).as_posix()}:{lineno+1}"))
                continue
            reference = (m[1], m[2])
            if reference not in definitions:
                raise KeyError(reference)
            p, raw_col, raw_root, translated, datum_ref = definitions[reference]
            if raw_col != len(labelled_rows):
                raise ValueError((source, lineno + 1, raw_col, len(labelled_rows)))
            if (-(64023127168000 * raw_root + 3436517841995946837496929249) - translated) % p != 0:
                raise ValueError(("raw/translated model change", reference, p, raw_root, translated))
            raw_eval = (64023127168000 * raw_root**3 + 10309553525987840512490787747 * raw_root**2 - 3858878002265332645698861066081585182608 * raw_root - 69043295714402138353376748510210837676894689434302674)
            if raw_eval % p != 0:
                raise ValueError(("literal raw root", reference, p, raw_root))
            if (translated**3 - 35676022072134269484503481261046298223875964999429256003 * translated - 81734190921553911625559669772737848345984148653181341176726216553622238508296306498) % p != 0:
                raise ValueError(("literal translated root", reference, p, translated))
            labelled_rows.append((raw_col, p, raw_root, translated, f"{m[1]}.{m[2]}", datum_ref))
    raw_indices = [r[0] for r in labelled_rows]
    if len(raw_indices) != 92945 or set(raw_indices) != set(range(92945)):
        raise ValueError({"rows": len(raw_indices), "unique": len(set(raw_indices)),
                          "out_of_order": [(i,c) for i,c in enumerate(raw_indices) if i != c][:6],
                          "missing": sorted(set(range(92945))-set(raw_indices))[:20],
                          "extra": sorted(set(raw_indices)-set(range(92945)))[:20],
                          "last": labelled_rows[-4:]})
    out.mkdir(parents=True)
    with (out / "raw-root-labels.tsv").open("w", encoding="utf-8") as dst:
        dst.write("rawColumn\trationalPrime\trawRoot\ttranslatedRoot\tDatum\tsourceRef\n")
        for col, p, raw_root, translated, datum, ref in labelled_rows:
            dst.write(f"{col}\t{p}\t{raw_root}\t{translated}\t{datum}\t{ref}\n")
    report = {"started_or_finished_utc": datetime.now(timezone.utc).isoformat(),
              "raw_table_length": len(labelled_rows),
              "ordinaryDatumRows": len(definitions),
              "nonSpecialRows": sum(row[4] != "special" for row in labelled_rows),
              "first_21": labelled_rows[:21],
              "source_tree_sha256": h.hexdigest(),
              "warning": "Root labels are not valuation proofs; labels p=-1 require K28Special intermediate generators.",
              "python": sys.version}
    (out / "source-labels.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
