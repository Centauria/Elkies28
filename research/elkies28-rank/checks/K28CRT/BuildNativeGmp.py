#!/usr/bin/env python3
"""Build a Windows-native GMP row-relation verifier using clang++ and llvm-dlltool.

This reads GMP_jll's DLL and emits the import library; no WSL, C++ package
manager, indefinite network operation, or repo build artifact is used.
The exact DLL/header SHA and compiler tool version belong in its receipt.
"""
from __future__ import annotations
import argparse, hashlib, os, pathlib, re, shutil, subprocess, sys

def run(args, **kw):
    print('COMMAND', ' '.join(map(str, args)), flush=True)
    return subprocess.run([str(v) for v in args], check=True, **kw)

def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build-dir', required=True, type=pathlib.Path)
    p.add_argument('--dll', required=False, type=pathlib.Path, default=pathlib.Path.home() / '.julia/juliaup/julia-1.13.4+0.x64.w64.mingw32/bin/libgmp-10.dll')
    p.add_argument('--row-check', type=pathlib.Path, help='matrix rows tape certificate')
    p.add_argument('--row-inputs', type=pathlib.Path, nargs=4)
    args = p.parse_args()
    src = pathlib.Path(__file__).resolve().parent
    out = args.build_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if not args.dll.is_file(): raise SystemExit(f'Explicit GMP DLL not found: {args.dll}')
    dll = str(args.dll.resolve())
    prefix = os.environ.get('LLVM_BIN', str(pathlib.Path(shutil.which('clang++')).parent))
    dump = out / 'symbols.txt'
    with dump.open('wb') as f: run([prefix + '/llvm-readobj', '--coff-exports', dll], stdout=f)
    text = dump.read_text(encoding='utf-8')
    names = re.findall(r'Name:\s+(\S+)', text)
    required = {'__gmpz_init','__gmpz_clear','__gmpz_set_str','__gmpz_set_si','__gmpz_set',
                '__gmpz_get_str','__gmpz_sub','__gmpz_neg','__gmpz_add','__gmpz_addmul_ui',
                '__gmpz_submul_ui','__gmpz_gcd','__gmpz_cmp','__gmpz_sizeinbase'}
    missing = required.difference(names)
    if missing: raise SystemExit(f'Missing ABI symbols: {missing}')
    defs = out / 'gmp-native.def'
    defs.write_text('LIBRARY libgmp-10\nEXPORTS\n' + '\n'.join(dict.fromkeys(names)) + '\n', encoding='ascii')
    lib = out / 'gmp-native.lib'
    run([prefix + '/llvm-dlltool', '-d', defs, '-l', lib, '-m', 'i386:x86-64'])
    objs = [src / 'NativeRowVerifier.cpp', src / 'GmpMinimal.cpp', src / 'GmpInput.cpp']
    exe = out / 'native-row-verify.exe'
    run([prefix + '/clang++', '-O2', '-std=c++17', *objs, lib, '-o', exe])
    selftest = out / 'gmp-self-test.exe'
    run([prefix + '/clang++', '-O2', '-std=c++17', src / 'GmpSelfTest.cpp', src / 'GmpMinimal.cpp', lib, '-o', selftest])
    path = os.environ['Path']
    os.environ['Path'] = str(args.dll.resolve().parent) + os.pathsep + path
    run([selftest])
    if args.row_inputs:
        run([exe, *args.row_inputs])
    for f in [dll, *objs, src / 'GmpSelfTest.cpp', src / 'GmpMinimal.hpp', exe, selftest]:
        print('SHA', sha(f), f)
    print('BUILD_OK', sys.platform, str(pathlib.Path(args.dll.resolve()).parent) + os.pathsep + path)
    return 0
if __name__ == '__main__': raise SystemExit(main())
