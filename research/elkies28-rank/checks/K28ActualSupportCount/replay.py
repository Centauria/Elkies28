#!/usr/bin/env python3
"""Compile exactly this support-cardinality component, with separate receipts.

Entry point: uv run --frozen --no-sync python -B PATH/replay.py --lake lake --out NEW
This does not compile a numerical primitive witness or calculate a class number.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
from pathlib import Path
import os
import subprocess
import sys

def now():
    return datetime.now(timezone.utc).isoformat()

def peak(process):
    if os.name != 'nt':
        return None
    import ctypes
    class Memory(ctypes.Structure):
        _fields_ = [('cb', ctypes.c_uint), ('pf', ctypes.c_uint),
            ('peak', ctypes.c_size_t), ('ws', ctypes.c_size_t),
            ('p1', ctypes.c_size_t), ('p2', ctypes.c_size_t),
            ('p3', ctypes.c_size_t), ('p4', ctypes.c_size_t),
            ('p5', ctypes.c_size_t), ('p6', ctypes.c_size_t)]
    x = Memory()
    x.cb = ctypes.sizeof(x)
    if not ctypes.windll.psapi.GetProcessMemoryInfo(process._handle, ctypes.byref(x), x.cb):
        return None
    return x.peak / 2**20

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', type=Path, required=True)
    p.add_argument('--lake', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--only-main', action='store_true',
                   help='debug a source-only run; the default is the complete replay')
    args = p.parse_args()
    root = args.root.resolve(strict=True)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    lake = str(args.lake.resolve(strict=True) if args.lake.is_file() else args.lake)
    environment = dict(os.environ)
    environment.update(LEAN_MEMORY_LIMIT='6144', LEAN_NUM_THREADS='1')
    print('PYTHON=' + sys.executable, flush=True)
    print('UV=true (the entry point must be launched by the pinned uv command)', flush=True)
    commands = (
        ('main', [lake, 'env', 'lean', '-j1', 'proof/K28ActualSupportCount.lean']),
        ('consumer', [lake, 'build', 'K28ActualSupportCount',
                      'K28CompactColumnIncidence', 'K28OddPrimaryFiniteIndex']),
        ('small-tests', [lake, 'env', 'lean', '-j1', '--root', str(root),
             str(root / 'research/elkies28-rank/checks/K28ActualSupportCount/SmallTests.lean')]))
    for name, command in (commands[:1] if args.only_main else commands):
        start = now()
        text_path = out / (name + '.stdout.txt')
        error_path = out / (name + '.stderr.txt')
        print(f'UTC_START={start} COMMAND={command}', flush=True)
        with text_path.open('x', encoding='utf-8') as stdout, error_path.open('xb') as stderr:
            with subprocess.Popen(command, cwd=root, env=environment, stdin=subprocess.DEVNULL,
                    stdout=stdout, stderr=stderr) as child:
                code = child.wait()
                rss = peak(child)
        errors = error_path.read_bytes()
        print(f'UTC_END={now()} RC={code} PEAK_RSS_MIB={rss} STDERR_BYTES={len(errors)} RECEIPT={text_path}', flush=True)
        if errors or code:
            print(errors.decode('utf-8', errors='replace'), file=sys.stderr)
            raise SystemExit(1)
    print('SUPPORT_COMPONENT_ONLY=PASS_NO_NUMERICAL_INDEX_OR_CLASS_COUNT', flush=True)

if __name__ == '__main__':
    main()
