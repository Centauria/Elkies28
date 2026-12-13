#!/usr/bin/env python3
"""Replay the pinned integer tape and emit a bounded Lean column certificate.

This proves a finite relation to literal FullData.A rows in one selected column.
No global support, complete primitive relation, determinant or index is asserted.
Write output under a new private directory; full source is reproducible from
ShortUnitIndex/input-data.zip plus ExportSigned.lean/rebuild_weights.py.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import subprocess
import math
from pathlib import Path
import re
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[5]
HERE = Path(__file__).resolve().parent
EXPORT = ROOT / 'research/elkies28-rank/checks/K28CRT/ExportPrimitive.py'
spec = importlib.util.spec_from_file_location('primitive', EXPORT)
pin = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pin)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, required=True)
    parser.add_argument('--matrix', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    sys.set_int_max_str_digits(1_000_000)
    data = args.data.resolve(strict=True)
    matrix = args.matrix.resolve(strict=True)
    out = args.out.resolve()
    if out.is_relative_to(ROOT / 'proof'):
        parser.error('output must be a private certificate directory, not repository proof/')
    out.mkdir(parents=True, exist_ok=False)

    decoded = out / 'decoded.sparse'
    subprocess.run([sys.executable, '-B', str(ROOT /
        'research/elkies28-rank/checks/K28GlobalIndex/source_matrix.py'),
        'export', str(ROOT), str(decoded)], check=True)
    subprocess.run([sys.executable, '-B', str(ROOT /
        'research/elkies28-rank/checks/K28GlobalIndex/source_matrix.py'),
        'compare', str(matrix), str(decoded)], check=True)
    # Two public source witnesses authenticate the large tape directly.
    zipped = ROOT / 'research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex/input-data.zip'
    with zipfile.ZipFile(zipped) as bundle:
        for name in ('v2minor.ids', 'inact64.ops'):
            expected = hashlib.file_digest(bundle.open(name), 'sha256').hexdigest()
            assert pin.sha256((data / name)) == expected

    paths = pin.pinned_files(argparse.Namespace(
        matrix=str(matrix), rows_file=str(data / 'v2minor.ids'),
        ops=str(data / 'inact64.ops'), cert=str(data / 'dixon-extra4-full.cert'), prefix=''))
    paths['rows_file'] = paths.pop('rows')
    d, _, selected, nonzero_pairs, additions = pin.replay_certificate(paths)
    nonzero = dict(nonzero_pairs)
    spec2 = importlib.util.spec_from_file_location('row_witness', ROOT / 'research/elkies28-rank/checks/K28CRT/GlobalWitness.py')
    witness = importlib.util.module_from_spec(spec2)
    spec2.loader.exec_module(witness)
    wd, weights = witness.verify_relation(matrix, data / 'v2minor.ids',
        data / 'inact64.ops', data / 'dixon-extra4-full.cert', 4)
    assert wd == d and len(weights) == 149155
    assert {i: v for i, v in enumerate(weights) if v} == nonzero
    print(f'GlobalWitness INDEPENDENT_CHECK columns=92638 nonzero_rows={len(nonzero)} gcd=1')
    assert nonzero[4] == -d
    assert len(selected) == 92638
    # The replay returns nonzero (physical row, coefficient) pairs, not columns.
    by = {slot: selected[slot] for slot in (6086, 92637)}

    # Decode selected relation's true original packed coordinate using the public
    # integer row exporter. The imported source itself contains no labels/caches.
    col = 92637
    text = (ROOT / 'proof/FullData/Projection.lean').read_text(encoding='utf-8')
    body = text.split('def keepCode (i : Nat)', 1)[0].rsplit('private def keepCodePage (p : Nat) : Nat :=', 1)[1]
    pages = [int(x, 16) for x in re.findall(r'0x([0-9a-fA-F]+)', body)]
    raw_col = (pages[col // 64] >> (17 * (col % 64))) & 131071
    parsed = dict(pin.sparse_rows(paths['matrix']))
    terms: list[tuple[int, int, int, int, int]] = []
    for slot, row in by.items():
        for raw, value in parsed[row]:
            if raw == col:
                field = 2 * abs(value) + (1 if value < 0 else 0)
                terms.append((slot, row, 0, field, value))
    assert col not in dict(parsed[4])
    assert [t[0] for t in terms] == [t[0] for t in sorted(terms)]
    assert sum(nonzero[row] * val for _, row, _, _, val in terms) == 0
    assert len(terms) > 0 and len(terms) < 20
    text = (ROOT / 'proof/FullData/Payload.lean').read_text(encoding='utf-8')
    body = text.split('def rowCode (i : Nat)', 1)[0].rsplit('private def rowCodePage (p : Nat) : Nat :=', 1)[1]
    pages = [int(x, 16) for x in re.findall(r'0x([0-9a-fA-F]+)', body)]
    assert len(pages) == 9323
    assert (pages[8053 // 16] >> (586 * (8053 % 16))) % 131072 == 20
    assert (pages[149154 // 16] >> (586 * (149154 % 16))) % 131072 == 3
    def lookup_position(row: int) -> int:
        code = (pages[row // 16] >> (586 * (row % 16))) & ((1 << 586) - 1)
        for p in range(code % 131072):
            word = (code >> (17 + 22 * p)) & ((1 << 22) - 1)
            if word % 131072 == raw_col:
                assert (word >> 17) == 2 * abs(dict(parsed[row])[col]) + int(dict(parsed[row])[col] < 0)
                return p
        raise ValueError('retained raw column is absent from the packed physical row')

    terms = [(slot, row, lookup_position(row), field, value)
             for slot, raw_row, _, field, value in terms
             for row in [by[slot]]]

    coeff_data = [(slot, by[slot], nonzero[by[slot]]) for slot in sorted(by)]
    replacements = {
        '@DET@': str(d),
        '@ROW_PROOFS@': '\n'.join(f'private theorem row{s} : selectedRow {s} = {r} := by decide +kernel' for s,r,v in coeff_data),
        '@ENTRIES@': ',\n'.join(f'  ⟨{slot}, {lookup_position(by[slot])}, 2, coeff {slot} * signed 2⟩' for slot in sorted(by)),
    }
    for slot, row, value in coeff_data:
        replacements[f'@ROW_{slot}@'] = str(row)
        replacements[f'@VALUE_{slot}@'] = str(value)
    template = Path(__file__).with_name('K28BoundedColumn.lean.in')
    source = template.read_text(encoding='utf-8')
    for key, value in replacements.items():
        source = source.replace(key, value)
    assert not any(key in source for key in replacements)
    (out / 'BoundedColumn.lean').write_text(source, encoding='utf-8')
    print(f'OUT={out / "BoundedColumn.lean"} TERMS={len(terms)}')
    print('NOTICE one-column finite check only; not support completeness/index/class number.')

if __name__ == '__main__':
    main()
