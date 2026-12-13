#!/usr/bin/env python3
"""Reverify a K28PRIMITIVE1 candidate against the current packed FullData.

This exact bounded arithmetic witness covers every one of 92638 columns, the
primitive gcd/Bezout identity, and the coefficient-to-current-source-row map.
It does not silently upgrade a historical export to a Lean theorem, calculate
the field class number, or produce an ordinary-generation certificate.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
from pathlib import Path
import re
import subprocess
import sys


def utc():
    return datetime.now(timezone.utc).isoformat()


def process_version(root):
    process = subprocess.run(['lake', 'env', 'lean', '-v'], cwd=root,
        check=True, capture_output=True, text=True)
    return process.stdout.strip()


def entry_support(entries):
    keys = [j for j, _ in entries]
    assert all(j >= 0 for j in keys)
    assert all(j < k for j, k in zip(keys, keys[1:])), 'duplicate/unordered projected column'
    assert all(value != 0 for _, value in entries), 'unexpected zero packed projection'


def arithmetic(root: Path, primitive: Path):
    sys.set_int_max_str_digits(0)
    sys.path.insert(0, str(root / 'research/elkies28-rank/checks/K28GlobalIndex'))
    from source_matrix import table, row
    text = (root / 'proof/K28SelectedRowLiteralData.lean').read_text(encoding='utf-8')
    words = [int(x) for x in re.findall(r'^\s*\| \d+ => (\d+)$', text, re.M)]
    assert len(words) == 1448
    ids = [(word >> (18*j)) & ((1 << 18)-1) for word in words for j in range(64)][:92638]
    assert len(set(ids)) == 92638
    assert ids == sorted(ids)
    assert ids[-1] == 149154 and 4 not in ids
    keep = table(root / 'proof/FullData/Projection.lean', 'keepCodePage', 92638, 64, 17)
    raw_to_slot = {raw: slot for slot, raw in enumerate(keep)}
    matrix = table(root / 'proof/FullData/Payload.lean', 'rowCodePage', 149155, 16, 586)
    c = [None]*92638
    with primitive.open(encoding='ascii') as f:
        for expected in ('K28PRIMITIVE1', 'selected_rows 92638', 'excluded_row 4'):
            assert f.readline().strip() == expected
        dline = f.readline().split()
        assert len(dline) == 2 and dline[0] == 'denominator'
        d = int(dline[1])
        assert d > 0
        nline = f.readline().split()
        assert len(nline) == 2 and nline[0] == 'nonzero_coefficients'
        n = int(nline[1])
        previous = -1
        for _ in range(n):
            line = next(f).split()
            assert len(line) == 4 and line[0] == 'coefficient'
            # The first integer is the slot, NOT a dense array enumerating only
            # nonzeros. This row label is checked again against current source.
            slot, raw, x = int(line[1]), int(line[2]), int(line[3])
            assert previous < slot < 92638 and x != 0
            assert ids[slot] == raw and c[slot] is None
            c[slot] = x
            previous = slot
        bezout = f.readline().split()
        assert len(bezout) == 2 and bezout[0] == 'bezout_u'
        u = int(bezout[1])
        vc_line = f.readline().split()
        assert len(vc_line) == 2 and vc_line[0] == 'nonzero_bezout_coefficients'
        v = [0]*92638
        previous = -1
        for _ in range(int(vc_line[1])):
            line = f.readline().split()
            assert len(line) == 3 and line[0] == 'bezout_coefficient'
            slot, x = int(line[1]), int(line[2])
            assert previous < slot < 92638 and x != 0 and c[slot]
            assert v[slot] == 0
            v[slot] = x
            previous = slot
        assert f.readline().strip() == 'IDENTITY u*d + sum_j(v_j*c_j) = 1'
        assert f.readline().strip() == 'RELATION -d*A[4] + sum_j(c_j*selected_row_j) = 0'
        assert f.read().strip() == ''
        assert u*d + sum(x*y for x,y in zip(c,v) if x is not None) == 1
        from math import gcd
        assert gcd(d, *(x for x in c if x is not None)) == 1
    columns = [[] for _ in ids]
    nonzero = 0
    row_count_total = 0
    row_values = {}
    for slot, raw in enumerate(ids):
        if c[slot] is None:
            c[slot] = 0
        if not c[slot]:
            continue
        nonzero += 1
        entries = row(matrix[raw], raw_to_slot)
        entry_support(entries)
        row_values[slot] = entries
        row_count_total += len(entries)
        for column, _ in entries:
            columns[column].append(slot)
    row_four = dict(row(matrix[4], raw_to_slot))
    entry_support(row(matrix[4], raw_to_slot))
    for column, rows in enumerate(columns):
        total = 0
        for slot in rows:
            assert c[slot] != 0
            matching = [value for j, value in row_values[slot] if j == column]
            assert len(matching) == 1
            total += c[slot] * matching[0]
        # Actual excluded-row weight is -d; this is cB=d*A[4].
        assert total == d*row_four.get(column, 0), (column, total, d*row_four.get(column, 0))
    print('DECODER=current K28SelectedRowLiteralData + FullData signed CSR')
    print(f'SELECTED_ROWS=92638 NONZERO_COEFFICIENTS={nonzero} ROW_COUNT_TOTAL={row_count_total}')
    print(f'VERIFIED_COLUMNS=92638 INCIDENCES={sum(map(len, columns))}')
    print(f'GCD=1 BEZOUT=1 NONZERO_BEZOUT={sum(x != 0 for x in v)}')
    print(process_version(root))
    print(f'DENOMINATOR_DECIMAL_DIGITS={len(str(d))} COEFFICIENT_DECIMAL_BYTES={sum(len(str(x)) for x in c)}')
    print('EXACT_RELATION=c*SELECTED_MATRIX=d*FullData.A[4] EXCLUDED_ROW_WEIGHT=-d')
    print('LEAN_KERNEL_NUMERICAL_CERTIFICATE=NOT_YET')
    print('CLASS_NUMBER=NOT_ACCESSED NOT_CLAIMED_2^20')
    return True


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', type=Path, required=True)
    p.add_argument('--primitive-bezout', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--arithmetic', action='store_true', help=argparse.SUPPRESS)
    args = p.parse_args()
    start = utc()
    root = args.root.resolve(strict=True)
    primitive = args.primitive_bezout.resolve(strict=True)
    out = args.out.resolve()
    if not args.arithmetic:
        out.mkdir(parents=True, exist_ok=False)
    command = [sys.executable, '-B', __file__, '--arithmetic', '--root', str(root),
               '--primitive-bezout', str(primitive), '--out', str(out)]
    if args.arithmetic:
        assert sys.flags.optimize == 0
        arithmetic(root, primitive)
        print(f'UTC_START={start} UTC_END={utc()} RETURN_CODE=0 PYTHON={sys.executable}')
    else:
        import os
        env = dict(os.environ)
        env.pop('PYTHONOPTIMIZE', None)
        env['PYTHONDONTWRITEBYTECODE'] = '1'
        stdout = out / 'arithmetic.stdout.txt'
        stderr = out / 'arithmetic.stderr.txt'
        print(f'UTC_START={start} COMMAND={command}', flush=True)
        with stdout.open('x', encoding='utf-8') as output, stderr.open('xb') as errors:
            with subprocess.Popen(command, cwd=root, env=env, stdin=subprocess.DEVNULL,
                  stdout=output, stderr=errors) as process:
                child_pid = process.pid
                code = process.wait()
                if os.name == 'nt':
                    import ctypes
                    class Memory(ctypes.Structure):
                        _fields_ = [('cb', ctypes.c_uint), ('pf', ctypes.c_uint),
                                    ('peak', ctypes.c_size_t), ('ws', ctypes.c_size_t),
                                    ('p1', ctypes.c_size_t), ('p2', ctypes.c_size_t),
                                    ('p3', ctypes.c_size_t), ('p4', ctypes.c_size_t),
                                    ('p5', ctypes.c_size_t), ('p6', ctypes.c_size_t)]
                    handle = process._handle
                    x = Memory()
                    x.cb = ctypes.sizeof(x)
                    success = ctypes.windll.psapi.GetProcessMemoryInfo(
                        handle, ctypes.byref(x), x.cb)
                    peak = x.peak/2**20 if success else None
                else:
                    peak = None
        error_bytes = stderr.read_bytes()
        print(f'UTC_END={utc()} RETURN_CODE={code} DIRECT_CHILD_PEAK_RSS_MIB={peak} STDERR_BYTES={len(error_bytes)} RECEIPT={stdout}', flush=True)
        if code:
            print(error_bytes.decode('utf-8', errors='replace'), file=sys.stderr)
            raise SystemExit(code)
        print('COLUMN_RELATION_PASS_ONLY=NOT_LEAN_NOT_A_CLASS_NUMBER', flush=True)


if __name__ == '__main__':
    main()
