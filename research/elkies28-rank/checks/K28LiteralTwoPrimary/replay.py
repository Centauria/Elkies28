#!/usr/bin/env python3
"""Fresh bounded Lean replay of the actual K28 two-primary certificate.

From the repository root: python replay.py FRESH_SCRATCH_OUTPUT
Optional K28_LEAN_JOBS is 1..4 (default 4), also capped at one fewer than
the available logical CPUs. All certificate sources are recompiled against
the pinned installed Lake/Lean dependency environment.
Only standard Python library calls are used; no shell or uv is required.
"""
from __future__ import annotations

import concurrent.futures
from datetime import datetime, timezone
import os
from pathlib import Path
import subprocess
import sys


def utc():
    return datetime.now(timezone.utc).isoformat()


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    root = Path.cwd().resolve()
    # LEAN_PATH uses os.pathsep, so the same driver runs on native Linux too.
    # It never asks Lake to spawn its own unbounded dependency build.
    if not (root/'lean-toolchain').is_file():
        raise SystemExit('run from the Elkies28 repository root')
    out = Path(sys.argv[1]).resolve()
    if not out.is_relative_to(root/'.scratch') or out.name in ('.', '..'):
        raise SystemExit('use a new output directory below .scratch/')
    limit = max(1, min(4, (os.cpu_count() or 2) - 1))
    workers = int(os.environ.get('K28_LEAN_JOBS', '4'))
    if not 1 <= workers <= limit:
        raise SystemExit(f'K28_LEAN_JOBS must be 1..{limit} on this machine')
    out.mkdir(parents=True)
    build = out/'build'
    receipts = out/'receipts'
    for path in (build, build/'K28FourData', build/'K28ParityData', receipts):
        path.mkdir()
    base = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], text=True).strip()
    lean = subprocess.check_output(['elan', 'which', 'lean'], text=True).strip()
    if not lean:
        raise SystemExit('elan returned no Lean executable')
    env = dict(os.environ, LEAN_PATH=str(build)+os.pathsep+base, LEAN_NUM_THREADS='1')
    subprocess.run([lean, '--version'], env=env, check=True)
    src = root/'proof'

    def compile_one(path):
        relative = path.relative_to(src)
        module = str(relative.parent).replace('/', '.') if str(relative.parent) != '.' else ''
        name = (module+'.' if module else '')+relative.stem
        target = build/relative.with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        start = utc()
        rc, stdout, command = 1, '', []
        try:
            command = [lean, '--root='+str(src), '-j1', '-s65536', '-M14000', '-o', str(target), str(path)]
            result = subprocess.run(command, cwd=root, env=env, capture_output=True,
                                    text=True, encoding='utf-8', errors='replace', timeout=1500)
            rc, stdout = result.returncode, result.stdout+result.stderr
        except subprocess.TimeoutExpired as exc:
            stdout = 'TIMEOUT after 1500s\n'+str(exc)
        except BaseException as exc:
            stdout = str(exc)
        text = f'SOURCE={path}\nSTART_UTC={start}\nRUN={subprocess.list2cmdline(command)}\n{stdout}\nEND_UTC={utc()}\nRC={rc}\n'
        (receipts/(name+'.txt')).write_text(text, encoding='utf-8', newline='\n')
        print(f'{relative} RC={rc}', flush=True)
        if rc:
            raise RuntimeError('Lean failed: '+str(path))

    def batch(paths):
        ordered = sorted((Path(p) for p in paths), key=lambda p: str(p))
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            list(pool.map(compile_one, ordered))

    for name in ('K28ModFourChecker', 'K28ModFourInput', 'K28ModFourDirect', 'K28PackedParityKernel'):
        compile_one(src/(name+'.lean'))
    compile_one(src/'K28FastLiteral.lean')
    batch([src/'K28FourData'/'Weights.lean', src/'K28ParityData'/'Masks.lean', src/'K28ParityData'/'ScanJoin.lean'])
    compile_one(src/'K28FourData'/'Columns.lean')
    batch(list((src/'K28FourData').glob('Row[0-9]*.lean'))+
          list((src/'K28FourData').glob('Col[0-9]*.lean'))+
          list((src/'K28FourData').glob('Heavy*.lean'))+
          list((src/'K28ParityData').glob('Row[0-9]*.lean'))+
          list((src/'K28ParityData').glob('Support*.lean')))
    batch((src/'K28FourData').glob('Direct*.lean'))
    compile_one(src/'K28FourData'/'RowWindows.lean')
    batch((src/'K28FourData').glob('ColWindows*.lean'))
    batch([src/'K28ParityCertificate.lean', src/'K28ModFourCertificate.lean'])
    compile_one(src/'K28ActualModFourMath.lean')
    compile_one(src/'K28ActualOddPrimary.lean')
    batch([src/'K28OddPrimaryFiniteIndex.lean', src/'K28ActualArithmetic.lean'])
    print('LITERAL_TWO_PRIMARY_KERNEL_REPLAY_OK')


if __name__ == '__main__':
    main()
