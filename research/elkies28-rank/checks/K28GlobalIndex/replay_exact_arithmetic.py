#!/usr/bin/env python3
"""External exact-arithmetic side of the signed K28 index certificate.

Usage: PYTHON replay_exact_arithmetic.py AUTHENTICATED_MATRIX KERNEL_FRAME NEW_WORKDIR
All integer checks are independent of the candidate producer. Requires native
clang++ (or CXX); an installed M4RI is required only for the candidate frame
search. Python is supplied by the caller; no package manager or Python package is needed.
"""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(*args, capture=False, log=None):
    command = [str(x) for x in args]
    print('RUN ' + subprocess.list2cmdline(command), flush=True)
    if capture:
        text = subprocess.check_output(command, text=True, encoding='utf-8')
        print(text, end='')
        if log:
            with log.open('x', encoding='utf-8', newline='\n') as target:
                target.write(text)
        return text
    with (log.open('xb') if log else None) if log else open(os.devnull, 'w') as target:
        subprocess.run(command, check=True, stdout=target, stderr=subprocess.STDOUT)
    return ''


def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for data in iter(lambda: f.read(1 << 20), b''):
            h.update(data)
    return h.hexdigest()


def hashes(paths, log: Path) -> None:
    with log.open('x', encoding='utf-8', newline='\n') as f:
        for path in paths:
            f.write(f'{sha(path)}  {path}\n')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('matrix', type=Path)
    parser.add_argument('frame', type=Path)
    parser.add_argument('workdir', type=Path)
    args = parser.parse_args()
    source = HERE
    a, frame = args.matrix.resolve(strict=True), args.frame.resolve(strict=True)
    if not a.is_file() or not frame.is_file():
        parser.error('matrix/frame missing')
    args.workdir.mkdir()
    work = args.workdir.resolve()
    cxx = os.environ.get('CXX', 'clang++')
    if not shutil.which(cxx):
        raise RuntimeError(f'C++ compiler unavailable: {cxx}')
    flags = ['-O3', '-std=c++17']

    def compile_one(source_name: str, output: str, m4ri: bool = False, optional: bool = False) -> Path:
        command = [cxx, *flags, str(source/source_name), '-o', str(work/output)]
        if m4ri:
            prefix = os.environ.get('K28_M4RI_PREFIX')
            if prefix:
                libdir = os.environ.get('K28_M4RI_LIBDIR')
                if not libdir:
                    proc = subprocess.run([cxx, '-print-multiarch'], check=False, text=True, capture_output=True)
                    candidate = Path(prefix)/'lib'/proc.stdout.strip()
                    libdir = str(candidate if candidate.is_dir() else Path(prefix)/'lib')
                command += ['-isystem', str(Path(prefix)/'include'), '-L', libdir, '-lm4ri']
                if os.name != 'nt':
                    command += [f'-Wl,-rpath,{libdir}']
            else:
                pkg = shutil.which('pkg-config')
                if not pkg:
                    raise RuntimeError('M4RI requires -- K28_M4RI_PREFIX or pkg-config')
                command += subprocess.check_output([pkg, '--cflags', '--libs', 'm4ri'], text=True).split()
        try:
            subprocess.run(command, cwd=work, check=True)
        except subprocess.CalledProcessError:
            if optional:
                print('OPTIONAL_TOOLCHAIN_FAILED ' + output)
                return work/output
            raise
        return work/output

    unit = compile_one('SparseUnitReduce.cpp', 'sparse-unit')
    # M4RI powers the candidate search in this older pipeline; actual replay
    # verifies a caller-supplied selected minor through exact arithmetic on
    # Windows without treating a historical candidate file as a valid input.
    minor = compile_one('SelectDyadicMinor.cpp', 'dyadic-minor', m4ri=(os.name != 'nt'), optional=(os.name == 'nt'))
    if os.name == 'nt':
        if not minor.is_file():
            print('POSIX_CANDIDATE_GENERATOR_REQUIRES_NATIVE_M4RI_NO_SHELL_FALLBACK')
            print('CONTINUE_WINDOWS_FULL_REPLAY=ReplayNativeIndex.py')
            return
    inputs = [a, frame, *(source/name for name in ('SparseUnitReduce.cpp', 'InactivationTape.hpp',
        'SelectDyadicMinor.cpp', 'SelectRows.py', 'ExactIndexBound.py', 'replay_exact_arithmetic.py'))]
    hashes(inputs, work/'inputs.sha256')
    # Small signed orientation and minor-rejection fixtures, exactly as before.
    fixtures = {
        'mini.sparse': '4 3\n2 0 1 1 2\n2 0 1 2 4\n2 1 2 2 6\n3 0 1 1 2 2 8\n',
        'mini.frame': 'K28GF2FRAME1 4 3 0 2\n0\n1 2\n0\n1\n2\n',
        'mini.inact': 'K28INACT1 4 3\n-1 1\n-1 2\n0 0\n',
        'mini.good': 'K28ROWS1 4 3 3\n0\n1\n2\n',
        'mini.bad': 'K28ROWS1 4 3 3\n0\n1\n3\n',
    }
    for name, text in fixtures.items():
        (work/name).write_text(text, encoding='ascii', newline='\n')
    run(unit, work/'mini.sparse', '--inactivate', '1', '--replay', work/'mini.inact', '--ops', work/'mini.ops', log=work/'mini.tape.log')
    run(minor, work/'mini.sparse', work/'mini.ops', work/'mini.frame', '--select', work/'mini.selected', log=work/'mini.select.log')
    for name in ('selected', 'good'):
        result = run(minor, work/'mini.sparse', work/'mini.ops', work/'mini.frame', '--replay', work/f'mini.{name}', capture=True)
        (work/f'mini.{name}.log').write_text(result, encoding='utf-8', newline='\n')
    bad = subprocess.run([str(minor), str(work/'mini.sparse'), str(work/'mini.ops'), str(work/'mini.frame'),
                          '--replay', str(work/'mini.bad')], capture_output=True, text=True)
    bad_log = (bad.stdout + bad.stderr).replace('\r\n', '\n')
    (work/'mini.bad.log').write_text(bad_log, encoding='utf-8', newline='\n')
    if bad.returncode == 0 or 'MINOR_INVALID' not in bad_log:
        raise RuntimeError('incorrect maximal minor passed')
    run(unit, a, '--inactivate', '1', '--max-score', '64', '--trace', work/'inact.pivots', log=work/'inact.search.log')
    run(unit, a, '--inactivate', '1', '--replay', work/'inact.pivots', '--ops', work/'inact.ops', log=work/'inact.replay.log')
    text = run(minor, a, work/'inact.ops', frame, '--select', work/'minor.ids', capture=True)
    (work/'minor.select.log').write_text(text, encoding='utf-8', newline='\n')
    text = run(minor, a, work/'inact.ops', frame, '--replay', work/'minor.ids', capture=True)
    (work/'minor.replay.log').write_text(text, encoding='utf-8', newline='\n')
    match = re.search(r'^DYADIC_MINOR_VALID .*det_v2=([0-9]+)\s*$', text, re.M)
    if not match:
        raise RuntimeError('missing valid exact dyadic minor')
    v2 = int(match.group(1))
    result = subprocess.run([sys.executable, '-B', str(source/'SelectRows.py'), str(a), str(work/'minor.sparse'), str(work/'minor.ids'), '--replay'], check=True, text=True, capture_output=True)
    (work/'subset.log').write_text(result.stdout, encoding='utf-8', newline='\n')
    print(result.stdout, end='')
    run(unit, work/'minor.sparse', '--trace', work/'minor.pivots', '--core', work/'minor.candidate', log=work/'minor.search.log')
    run(unit, work/'minor.sparse', '--replay', work/'minor.pivots', '--core', work/'minor.core', log=work/'minor.unit-replay.log')
    if (work/'minor.candidate').read_bytes() != (work/'minor.core').read_bytes():
        raise RuntimeError('minor core mismatch after exact unit-pivot replay')
    text = run(sys.executable, '-B', source/'ExactIndexBound.py', work/'minor.core', '--scale', '--v2-at-least', str(v2), '--out-hex', work/'minor-bound.hex', capture=True)
    (work/'bound.log').write_text(text, encoding='utf-8', newline='\n')
    hashes([work/name for name in ('inact.pivots', 'inact.ops', 'minor.ids', 'minor.sparse', 'minor.pivots', 'minor.core', 'minor-bound.hex')], work/'results.sha256')
    # The ternary minor is an optional independent modular cross-check. A
    # missing ternary engine does not invalidate the exact bound above.
    hashes([source/name for name in ('make_ternary_minor.py', 'VerifyTernaryMinor.cpp', 'test_verify_ternary.py')], work/'ternary-inputs.sha256')
    ternary = compile_one('VerifyTernaryMinor.cpp', 'verify-f3', optional=True)
    if ternary.is_file():
        result = subprocess.run([sys.executable, '-B', str(source/'test_verify_ternary.py'), str(ternary)], check=True, text=True, capture_output=True, cwd=source)
        (work/'ternary.tests.log').write_text(result.stdout, encoding='utf-8', newline='\n')
        run(sys.executable, '-B', source/'make_ternary_minor.py', work/'minor.ids', work/'inact.pivots', work/'minor3.ids', work/'minor3.pivots')
        result = subprocess.run([sys.executable, '-B', str(source/'SelectRows.py'), str(a), str(work/'minor3.sparse'), str(work/'minor3.ids'), '--replay'], check=True, text=True, capture_output=True)
        (work/'ternary.subset.log').write_text(result.stdout, encoding='utf-8', newline='\n')
        run(unit, work/'minor3.sparse', '--inactivate', '1', '--replay', work/'minor3.pivots', '--ops', work/'minor3.ops', log=work/'ternary.ops.log')
        text = run(ternary, a, work/'minor3.ids', work/'minor3.ops', capture=True)
        (work/'ternary.rank.log').write_text(text, encoding='utf-8', newline='\n')
        expected = 'LITERAL_GF3_MINOR_NONSINGULAR source_rows=149155 n=92638 sparse_pivots=82684 dense_pivots=9954 det_mod3=1'
        if expected not in text.splitlines():
            raise RuntimeError('ternary minor discrepancy')
        hashes([work/name for name in ('minor3.ids', 'minor3.pivots', 'minor3.ops')], work/'ternary.sha256')
    print('EXACT_ARITHMETIC_REPLAY_OK bound=minor-bound.hex odd_primary=trivial_only_after_full_certificate')


if __name__ == '__main__':
    main()
