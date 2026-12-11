#!/usr/bin/env python3
"""Freeze a replay bundle; on native Windows build smoke-test its FLINT engine.

Public sources and comparison data are always read-only. Generated sources,
binaries, and launch logs belong only to an explicit new --run directory.
Use --flint-home and --blas-home to identify the caller's native dependency
installations. The legacy POSIX defaults merely identify an old experiment.
No command invokes WSL. POSIX Python workers retain their explicit --posix option;
--build and --launch are supported on native Windows (see FLINT_REPLAY.md).

--workers defaults to zero. --status is a lexical record count, not a proof.
--verify requires --campaign. --p is repeatable and selects a partial audit,
with no CRT-completeness claim. Default --verify requires all 1381 receipts.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
from pathlib import Path
import re
import shutil
import subprocess
import struct
import sys

HERE = Path(__file__).resolve().parent
LEGACY_ROOT = Path(HERE.parent, 'K28GlobalIndex')
LOCAL_ROOT = HERE
PROJECTOR_SHA = '0b18e0cb9fd1f9b524a942491bd8c1ce3726a9a3c07f4ff06c03a20a3e11ebc9'
FLINT_SHA = '9c366351aaf301df573ec06f4dee452b26817a719d1322cc012bf1ac017c7379'
CORE_BYTES = 396328488
PINNED = {
    'matrix': '64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45',
    'rows': '455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f',
    'ops': '08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d',
    'bound': '5687a49118eb64c27b96dc851a438a18a1590e8ac537bae884fc79910c106ac3',
}
FIELDS = {
    'p', 'det', 'rank', 'n', 'raw_rank', 'factor', 'factor_sha256',
    'core_sha256', 'file_sha256', 'core_bytes', 'A_sha256', 'rows_sha256',
    'ops_sha256', 'source_sha256', 'detector_sha256', 'index', 'original_lane', 'utc',
}
BINARY_SUFFIX = '.exe' if os.name == 'nt' else ''
PROJECTION_BINARIES = ('flint-projector' + BINARY_SUFFIX,
                       'export-original' + BINARY_SUFFIX)
FLINT_BINARY = 'flint-lu' + BINARY_SUFFIX
# No WSL or DSH Python is selected or invoked. Native examples use uv explicitly.
# A recorded POSIX path requires an explicit caller-supplied file-share prefix.
DEFAULT_PREFIX = ''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    result = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            result.update(block)
    return result.hexdigest()


def copy_pin(source, target, expected):
    source, target = Path(source), Path(target)
    require(source.is_file(), 'missing required source: ' + str(source))
    actual = digest(source)
    require(actual == expected,
            f'unexpected source {source}: got {actual}, require {expected}')
    target.parent.mkdir(parents=True, exist_ok=True)
    with source.open('rb') as src, target.open('xb') as dst:
        shutil.copyfileobj(src, dst)
    require(digest(target) == expected, 'copied source readback differs')
    return target


def include_string(path):
    value = str(Path(path).resolve()).replace('\\', '/')
    require(not any(c in value for c in '"\n\r'), 'unquotable C++ include path')
    return '"' + value + '"'


def read_campaign(root):
    cfg_raw = (Path(root) / 'config.json').read_bytes()
    plan_raw = (Path(root) / 'plan.json').read_bytes()
    cfg, plan = json.loads(cfg_raw), json.loads(plan_raw)
    require(cfg.get('version') == 'K28CRT1' or cfg.get('schema') == 'K28CRT1',
            'wrong campaign config schema')
    require((cfg.get('m'), cfg.get('n')) == (149155, 92638),
            'campaign must be for 149155 x 92638 signed matrix')
    require(plan.get('schema') == 'K28CRTPLAN1', 'wrong campaign plan schema')
    require(plan.get('crt_config_sha256') == hashlib.sha256(cfg_raw).hexdigest(),
            'campaign plan/config identity mismatch')
    primes = [p for lane in plan['lanes'] for p in lane['primes']]
    require(primes == sorted(primes, reverse=True), 'prime plan is not descending')
    require(len(primes) == len(set(primes)) == 1381 == plan['primes'],
            'prime plan is not 1381 distinct primes')
    for p in primes:
        require(type(p) is int and p > 2 and p <= 1048576 and
                all(p % q for q in range(2, math.isqrt(p) + 1)), 'non-prime plan entry')
    for role, expected in PINNED.items():
        require(cfg['files'][role]['sha256'] == expected, 'changed input identity: ' + role)
    return cfg, plan, primes


def posix_file(flake, prefix):
    text = str(flake).replace('\\', '/')
    require(text.startswith('/') and not text.startswith('//'), 'strict POSIX witness: ' + text)
    require('..' not in Path(text).parts, 'legacy POSIX path may not escape: '+text)
    require(prefix, 'explicit UNC prefix is required for a POSIX witness')
    return Path(prefix) / text.lstrip('/')


def mapped(path, prefix):
    # On Windows, Path('/recorded/path') stringifies to '\\recorded/path'.
    # Normalize only for this protocol check: it must not become a drive-relative
    # local path. Existing UNC paths retain ordinary native Path semantics.
    text = str(path).replace('\\', '/') if os.name == 'nt' else str(path)
    if os.name == 'nt' and text.startswith('/') and not text.startswith('//'):
        require(prefix, 'select a prefix such as a direct UNC data root')
        return posix_file(text, prefix)
    return Path(path)


def role_path(root, cfg, role, prefix, explicit):
    return mapped(explicit[role], prefix)


def locate(roots, relative):
    for root in roots:
        if root:
            candidate = Path(root) / relative
            if candidate.is_file():
                return candidate
    return None


def resolve_input_paths(args,cfg=None):
    if args.input_dir and str(args.input_dir)!='explicit':
        base=Path(args.input_dir)
        names={'matrix':'source.sparse','rows':'v2minor.ids','ops':'v2minor-inact.ops'}
        return {role:mapped(base / name,args.prefix) for role,name in names.items()}
    result={role:mapped(getattr(args,role),args.prefix) for role in ('matrix','rows','ops')
            if getattr(args,role)}
    if cfg and len(result)<3:
        for role in ('matrix','rows','ops'):
            if role not in result:
                result[role]=mapped(cfg['files'][role]['path'],args.prefix)
    return result


def native_runtime_check(run):
    # Receipt validation and exact arithmetic spot check are performed here.
    pins(run)
    for line in (run/'runtime-libraries.txt').read_text('ascii').splitlines():
        name,sha=line.split(' ')
        require(digest(run/name)==sha,'runtime DLL mismatch: '+name)
    smoke_native(run)


def native_tools(args):
    require(os.name == 'nt', 'this routine is native-Windows only')
    # Tool discovery reads installed tools only; the source compiler is MSVC.
    dlltool = shutil.which('llvm-dlltool')
    llvm_root = Path(args.llvm_home)
    dlltool = llvm_root / 'llvm-dlltool'
    if os.name == 'nt':
        dlltool = dlltool.with_suffix('.exe')
    require(dlltool.is_file(), 'missing llvm-dlltool; --llvm-home selects its directory')
    home, blas = args.flint_home, args.blas_home
    dll = locate([home], 'bin/libflint.dll') or locate([home], 'bin/libflint.24.dll')
    headers = locate([home], 'include/flint/flint.h')
    require(dll is not None and headers is not None,
            '--flint-home must contain include/flint/flint.h and bin/libflint.dll')
    # The Julia OpenBLAS artifact is a native root, not the older WSL usr tree.
    blas_bin = Path(blas) if blas and Path(blas).name.lower() == 'bin' else Path(blas) / 'bin'
    openblas = locate([blas], 'bin/libopenblas64_.dll')
    if openblas is None:
        openblas = locate([blas_bin], 'libopenblas64_.dll')
    if openblas is None and not blas:
        # Julia's system directory supplies the explicit 64-bit CBLAS suffix.
        julia = shutil.which('julia')
        if julia:
            resolved = Path(julia).resolve()
            candidate = resolved.parent / 'libopenblas64_.dll'
            if not candidate.is_file():
                candidate = Path(resolved.parent, 'libopenblas64_.dll')
            if candidate.is_file():
                openblas = candidate
    require(openblas is not None and openblas.is_file(),
            'native ABI-explicit OpenBLAS bin/libopenblas64_.dll (cblas_dgemm64_) required')
    return home, dll, headers.parent.parent, openblas, dlltool


# Only export/nm inspection uses pe_directory below; imports go through LLVM.


def pe_directory(filename, first_directory):
    raw = Path(filename).read_bytes()
    require(len(raw) > 0x40 and raw[:2] == b'MZ', 'invalid PE file: ' + str(filename))
    pe = struct.unpack_from('<I', raw, 0x3c)[0]
    require(raw[pe:pe + 4] == b'PE\0\0', 'not a PE DLL: ' + str(filename))
    section_count = struct.unpack_from('<H', raw, pe + 6)[0]
    optional_size = struct.unpack_from('<H', raw, pe + 20)[0]
    optional = pe + 24
    require(struct.unpack_from('<H', raw, optional)[0] == 0x20b, 'PE32+ required')
    rva, size = struct.unpack_from('<II', raw, optional + 112 + 8 * first_directory)
    sections_offset = optional + optional_size
    sections = [struct.unpack_from('<8sIIIIIIHHI', raw, sections_offset + 40 * i)
                for i in range(section_count)]
    require(pe + 24 + optional_size <= len(raw) and section_count <= 96, 'invalid PE sections')
    def offset_of(address):
        require(0 <= address < len(raw), 'invalid PE address')
        for section in sections:
            virtual_size, base, disk_size, disk = section[1:5]
            if base <= address < base + max(disk_size, virtual_size):
                position = disk + address - base
                require(0 <= position < len(raw), 'out-of-range PE position')
                return position
        return address
    return raw, rva, size, offset_of


def has_export(library, wanted):
    raw, rva, _, offset_of = pe_directory(library, 0)
    _, _, _, _, _, _, count_functions, count_names, functions_rva, names_rva, ords_rva = \
        struct.unpack_from('<IIHHIIIIIII', raw, offset_of(rva))
    names = offset_of(names_rva)
    for i in range(count_names):
        p = struct.unpack_from('<I', raw, names + 4*i)[0]
        start = offset_of(p)
        if raw[start:raw.index(0, start)].decode('ascii') == wanted:
            return True
    return False


def dll_roots(args, flint_dll, openblas, lp64, runtime_root=None):
    """Only directory roots. Return no automatic DLL load or dependency installs."""
    roots = [p for p in [runtime_root, flint_dll.parent, openblas.parent, lp64.parent]
             if p is not None]
    if runtime_root is not None:
        (runtime_root/'lib').mkdir(exist_ok=True)
        roots.insert(1,runtime_root/'lib')
        roots = list(dict.fromkeys(roots))
    if args.dll_path:
        roots += [Path(p) for p in args.dll_path.split(os.pathsep) if p]
    roots += [Path(p) for p in os.environ.get('PATH','').split(os.pathsep)
              if p and Path(p).is_dir()]
    roots = list(dict.fromkeys(roots))
    for lib in [flint_dll, openblas, lp64]:
        out = subprocess.check_output([str(Path(args.llvm_home)/'llvm-readobj.exe'),
                                      '--coff-imports',str(lib)],text=True)
        imports = re.findall(r'^\s+Name: ([^\s]+\.dll)\s*$',out,re.I|re.M)
        for name in imports:
            if name.lower().startswith(('api-ms-win-', 'ext-ms-', 'kernel32','msvcrt','advapi32','user32')):
                continue
            require(any((p/name).is_file() for p in roots),
                    'missing DLL path for '+name+' from '+str(lib))
    return roots




def generate_import_library(dll, tool, run, name):
    require(sys.platform == 'win32', 'native import-library generation is Windows-only')
    # Export decoder reads only the selected PE, never loads it.
    raw, directory_rva, directory_size, offset_of = pe_directory(dll, 0)
    export = offset_of(directory_rva)
    _, _, _, _, _, _, count_functions, count_names, functions_rva, names_rva, ords_rva = \
        struct.unpack_from('<IIHHIIIIIII', raw, export)
    functions = struct.unpack_from('<' + 'I' * count_functions, raw, offset_of(functions_rva))
    exports = []
    for i in range(count_names):
        name_rva = struct.unpack_from('<I', raw, offset_of(names_rva) + 4 * i)[0]
        name_offset = offset_of(name_rva)
        exported = raw[name_offset:raw.index(0, name_offset)].decode('ascii')
        ordinal = struct.unpack_from('<H', raw, offset_of(ords_rva) + 2 * i)[0]
        rva = functions[ordinal]
        require(not(directory_rva <= rva < directory_rva + directory_size),
                'forwarded DLL export cannot be imported directly')
        exports.append(exported)
    require(exports, 'DLL export table is empty: ' + str(dll))
    (run / (name + '.def')).write_text(
        'LIBRARY ' + dll.name + '\nEXPORTS\n' + ''.join(x + '\n' for x in sorted(set(exports))),
        encoding='ascii', newline='\n')
    lib = run / (name + '.lib')
    subprocess.run([str(tool), '-m', 'i386:x86-64', '-D', dll.name,
                    '-d', str(run / (name + '.def')), '-l', str(lib)], check=True)
    return lib


def msvc_environment(args, run):
    """Use the complete host MSVC install; never synthesize a foreign sysroot."""
    matches = tuple((Path(os.environ.get('ProgramFiles', 'C:/Program Files')) /
                    'Microsoft Visual Studio/2022').glob('*/VC/Tools/MSVC/*/bin/Hostx64/x64/cl.exe'))
    matches = tuple(sorted(matches))
    require(matches or args.msvc_home, 'complete native MSVC x64 cl.exe is required; partial LLVM MinGW header roots are rejected')
    require(matches or args.msvc_home,'no MSVC auto-detection; explicitly select --msvc-home')
    if args.msvc_home:
        cl = Path(args.msvc_home)/'bin/Hostx64/x64/cl.exe'
        require(cl.is_file(), 'selected MSVC lacks x64 cl.exe')
        cl_path = cl
    else:
        require(len(matches) == 1, 'pass --msvc-home for an ambiguous installation')
        cl_path = matches[0]
    cl = str(cl_path)
    root = cl_path.parents[3]
    require((root / 'INCLUDE/algorithm').is_file(), 'incomplete MSVC C++ header root')
    sdk = Path(os.environ.get('ProgramFiles(x86)', 'C:/Program Files (x86)')) / 'Windows Kits/10'
    versions = tuple((sdk / 'Include').iterdir())
    includes = [x for x in versions if (x / 'ucrt/stdio.h').is_file() and (x / 'um/Windows.h').is_file()]
    require(len(includes) == 1, 'exactly one complete host Windows SDK must be present')
    ver = includes[0]
    include = ';'.join(map(str, [root / 'INCLUDE', ver / 'ucrt', ver / 'um', ver / 'shared']))
    lib = ';'.join(map(str, [root / 'LIB/x64', sdk / 'Lib' / ver.name / 'ucrt/x64',
                            sdk / 'Lib' / ver.name / 'um/x64']))
    sdkbin = sdk / 'bin' / ver.name / 'x64'
    require(sdkbin.is_dir(), 'missing host Windows SDK binary directory')
    path = str(cl_path.parent) + os.pathsep + str(sdkbin) + os.pathsep + os.environ.get('PATH', '')
    return [cl, '/nologo', '/EHsc', '/std:c++17', '/O2', '/DNDEBUG'], dict(
        os.environ, PATH=path, INCLUDE=include, LIB=lib, LIBFLAGS='')


def msvc_link(source, output, libraries, root, common, env):
    # cl chooses link.exe from its complete x64 MSVC/SDK environment. No /link flags.
    command = common + [str(source), '/Fo:' + str(root / (Path(source).stem + '-obj.obj')),
                        '/Fe:' + str(root / output)] + [str(x) for x in libraries]
    subprocess.run(command, cwd=str(root), env=env, check=True)


def native_build(args):
    # Resolve before msvc_environment changes cwd for the compiler discovery.
    args.projector_source = Path(args.projector_source).resolve()
    home, flint_dll, flint_include, blas_dll, dlltool = native_tools(args)
    cxx, env = msvc_environment(args, args.run)
    environment = dict(env, PATH=str(flint_dll.parent) + os.pathsep + str(blas_dll.parent) + os.pathsep + env['PATH'])
    args.run.mkdir(parents=True)
    for directory in ('records', 'logs', 'work', 'headers'):
        (args.run / directory).mkdir()
    generator = args.projector_source / 'ExactBlockedDet.cpp'
    copy_pin(generator, args.run / 'ExactBlockedDet.cpp', PROJECTOR_SHA)
    copy_pin(HERE / 'FlintProjector.cpp', args.run / 'FlintProjector.cpp', digest(HERE / 'FlintProjector.cpp'))
    copy_pin(HERE / 'FlintLu.cpp', args.run / 'flint_lu.cpp', FLINT_SHA)
    for name in ('FlintOne.py', 'FlintLane.py'):
        shutil.copyfile(HERE / name, args.run / name)
    # Include a tiny complete CBLAS64 declaration only for this compiler adapter.
    # This avoids accepting a potentially different 32-bit CBLAS ABI silently.
    wrapper = '#pragma once\n#include <cstddef>\n#include <cstdint>\nextern "C" {\n' \
              'typedef enum {CblasRowMajor=101,CblasColMajor=102} CBLAS_ORDER;\n' \
              'typedef enum {CblasNoTrans=111,CblasTrans=112,CblasConjTrans=113} CBLAS_TRANSPOSE;\n' \
              'void cblas_dgemm64_(const CBLAS_ORDER,const CBLAS_TRANSPOSE,const CBLAS_TRANSPOSE,const std::int64_t,const std::int64_t,const std::int64_t,const double,const double*,const std::int64_t,const double*,const std::int64_t,const double,double*,const std::int64_t);\n}\n' \
              'inline void cblas_dgemm(CBLAS_ORDER o,CBLAS_TRANSPOSE a,CBLAS_TRANSPOSE b,int m,int n,int k,double alpha,const double* A,int lda,const double* B,int ldb,double beta,double* C,int ldc){cblas_dgemm64_(o,a,b,m,n,k,alpha,A,lda,B,ldb,beta,C,ldc);}\n'
    (args.run / 'headers' / 'cblas.h').write_text(wrapper, encoding='ascii', newline='\n')
    (args.run / 'headers' / 'cgemm-smoke.cpp').write_text(wrapper.replace('#pragma once','') + r'''
#include <cmath>
int main(){
  double a[2]={2,1},b[2]={1,3},c[1]={0};
  cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,1,1,2,1.0,a,2,b,1,0.0,c,1);
  return std::abs(c[0]-5.0)<1e-12 ? 0 : 1;
}
''', encoding='ascii', newline='\n')
    args.lp64_home = args.lp64_blas_home
    require(args.lp64_home is not None,
            '--lp64-blas-home is required: FLINT needs LP64 cblas_dgemm; projector uses cblas_dgemm64_')
    lp64=locate([args.lp64_home],'bin/libopenblas.dll')
    if lp64 is None:
        lp64=locate([Path(args.lp64_home).resolve().parent],'libopenblas.dll')
    require(lp64 is not None, 'missing LP64 libopenblas.dll (FLINT CBLAS dependency)')
    require(has_export(lp64,'cblas_dgemm'),'not an LP64 CBLAS export')
    runtime_blas = args.run / 'libopenblas.dll'
    shutil.copyfile(lp64, runtime_blas)
    require(has_export(blas_dll, 'cblas_dgemm64_'),
            'OpenBLAS does not export cblas_dgemm64_ (the explicit ILP64 ABI)')
    roots=dll_roots(args,flint_dll,blas_dll,lp64,args.run)
    private_lp=args.run/'lib'
    private_lp.mkdir(exist_ok=True)
    libs=[runtime_blas]
    for direct in (blas_dll,flint_dll,lp64):
        out=subprocess.check_output([str(Path(args.llvm_home)/'llvm-readobj.exe'),'--coff-imports',str(direct)],text=True)
        for name in set(re.findall(r'^\s+Name: ([^\s]+\.dll)\s*$',out,re.I|re.M)):
            if name.lower().startswith('libg') or name=='libwinpthread-1.dll':
                root=next((r for r in roots if (r/name).is_file()),None)
                require(root is not None,'missing runtime '+name)
                lib=private_lp/name
                if not lib.exists(): shutil.copyfile(root/name,lib)
                libs.append(lib)
    pinned_libs='\n'.join(str(p.relative_to(args.run)).replace('\\','/')+' '+digest(p) for p in libs)+'\n'
    (args.run/'runtime-libraries.txt').write_text(pinned_libs,encoding='ascii',newline='\n')
    (args.run / 'dll-path.txt').write_text(
        os.pathsep.join(str(p) for p in roots)+'\n',encoding='ascii',newline='\n')
    native_environment(args.run)
    (args.run / 'cblas-smoke-base.cpp').write_text(r'''
#include <cblas.h>
#include <cmath>
int main(){
  double a[2]={2,1},b[2]={1,3},c[1]={0};
  cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,1,1,2,1.0,a,2,b,1,0.0,c,1);
  return std::abs(c[0]-5.0)<1e-12 ? 0 : 1;
}
''', encoding='ascii', newline='\n')
    flint_lib = generate_import_library(flint_dll, dlltool, args.run, 'libflint')
    blas_lib = generate_import_library(blas_dll, dlltool, args.run, 'libopenblas')
    require('cblas_dgemm64_' in (args.run / 'libopenblas.def').read_text('ascii'),
            'OpenBLAS DLL lacks required explicit cblas_dgemm64_ export')
    export_wrapper = '\n'.join([
        '#define main k28_validated_original_main_unused',
        '#include ' + include_string(generator), '#undef main',
        '#include <cstdint>', '#include <fstream>', '#include <iostream>',
        'int main(int argc,char**argv)try{',
        ' if(argc!=8)return 2;',
        ' int p=std::stoi(argv[2]),slab=std::stoi(argv[6]);',
        ' Fp fp(p); if(!is_prime(p)||slab<1||slab>160)throw std::runtime_error("bad prime/slab");',
        ' std::ifstream a(argv[1]);int m,n;if(!(a>>m>>n)||n<=0||m<n)throw std::runtime_error("bad A");',
        ' auto r=literal_minor(a,m,n,argv[3],argv[4],fp,slab);',
        ' if(p<=r.n)throw std::runtime_error("prime too small for central residues");',
        ' std::string name=std::string(argv[5])+"/campaign-core-"+argv[2]+".bin";',
        ' std::ofstream out(name,std::ios::binary);uint64_t magic=0x3154454f4352384bULL,prime=p,nOut=r.n;out.write((char*)&magic,8);out.write((char*)&prime,8);out.write((char*)&nOut,8);',
        ' for(double x:r.a){int v=fp.balance((int)fp.reduce(x));out.write((char*)&v,4);} out.close();if(!out)throw std::runtime_error("core write");',
        ' std::ofstream factor(name+".factor");factor<<(r.sign<0?p-1:1)<<"\\n";factor.close();if(!factor)throw std::runtime_error("factor write");',
        ' return 0;',
        '}catch(const std::exception&e){std::cerr<<"EXPORT_ERROR "<<e.what()<<"\\n";return 1;}',
    ]) + '\n'
    (args.run / 'export_original.cpp').write_text(export_wrapper, encoding='ascii', newline='\n')
    common = [*cxx, '/I', str(args.run / 'headers'), '/I', str(args.run),
              '/DK28_GENERATOR_FILE=' + include_string(args.run / 'ExactBlockedDet.cpp')]
    # Smoke both distinct native BLAS ABIs. Pinned import DLL name preserves
    # ILP64 cblas_dgemm64_; runtime LP64 satisfies FLINT's cblas_dgemm import.
    msvc_link(args.run / 'cblas-smoke-base.cpp', 'cblas-smoke-base.exe', [blas_lib],
              args.run, common, env)
    subprocess.run([str(args.run / 'cblas-smoke-base.exe')],
                   env=native_environment(args.run),check=True)
    msvc_link(args.run / 'FlintProjector.cpp', PROJECTION_BINARIES[0], [blas_lib],
              args.run, common, env)
    # Remove optional test fixture before source/build hash pin table.
    msvc_link(args.run / 'export_original.cpp', PROJECTION_BINARIES[1], [blas_lib],
              args.run, common, env)
    msvc_link(args.run / 'flint_lu.cpp', FLINT_BINARY, [flint_lib], args.run,
              common + ['/I', str(flint_include)], env)
    # Native launch validation needs the exact three raw-file paths in settings.
    explicit_inputs = resolve_input_paths(args)
    require(len(explicit_inputs)==3,'build requires explicit --matrix --rows --ops (or --input-dir) so launch has no ambient input')
    for role,path in explicit_inputs.items():
        require(Path(path).is_file() and digest(path)==PINNED[role],'wrong build raw input '+role)
    # No large raw digest is skipped: each actual file was just rechecked.
    outbound = '\n'.join(['projector_source_identity=' + PROJECTOR_SHA,
                          'detector_source_identity=' + FLINT_SHA]) + '\n'
    (args.run / 'source-identities.txt').write_text(outbound, encoding='ascii', newline='\n')
    for name in ('negative-smoke.matrix',):
        (args.run / name).write_text('3 3\n1 0 -2\n1 1 2\n1 2 -1\n', encoding='ascii')
        output = subprocess.check_output([str(args.run / FLINT_BINARY), '--text',
                                          str(args.run / name),'13','1','recursive'],
                                         env=native_environment(args.run), text=True)
        printed = output.strip()
        require('det=4' in printed, 'unmatched negative determinant smoke: ' + printed)
    require(smoke_native(args.run) == (13, 3), 'signed permutation determinant mismatch')
    (args.run / 'build-settings.txt').write_text('\n'.join([
        'campaign=' + str(args.campaign), 'matrix=' + str(explicit_inputs['matrix']),
        'rows=' + str(explicit_inputs['rows']), 'ops=' + str(explicit_inputs['ops']),
        'flint_home=' + str(home), 'blas_home=' + str(args.blas_home),
        'source_generator=' + str(generator.resolve()), 'primes=1381',
        'core_bytes=' + str(CORE_BYTES), 'sources_read_only=true',
        'native_windows=true', 'flint_dll=' + str(flint_dll), 'openblas_dll=' + str(blas_dll),
        'shell_worker_available=false', 'native_worker=FlintLane.py',
        'native_runtime_dependency=' + str(flint_dll), 'driver_sha256=' + digest(Path(__file__).resolve()),
        'native_blas_runtime_pinned=' + str(runtime_blas),
    ]) + '\n', encoding='ascii', newline='\n')
    return args.run


def native_environment(run):
    value = (run / 'dll-path.txt').read_text('ascii')
    require(value.endswith('\n') and '\n' not in value[:-1], 'invalid DLL roots')
    roots = value[:-1].split(os.pathsep)
    for root in roots:
        require(Path(root).is_dir(), 'DLL root vanished: '+root)
    return dict(os.environ, PATH=os.pathsep.join([str(run)] + roots) +
                os.pathsep + os.environ.get('PATH', ''))


def smoke_native(run):
    """Execute signed negative entries, a permutation, and actual CBLAS."""
    env = native_environment(run)
    for name,text,expected in (
        ('permutation-smoke.matrix','2 2\n2 0 0 1 1\n1 0 1\n','det=12'),
        ('permutation-negative-smoke.matrix','2 2\n2 0 0 1 1\n1 0 -1\n','det=1')):
        sample = run / name
        sample.write_text(text, encoding='ascii')
        output = subprocess.check_output([str(run / FLINT_BINARY), '--text', str(sample),
                                          '13', '1', 'recursive'], text=True, env=env)
        require('SECOND_EXACT_FLINT_LU' in output and 'n=2' in output and expected in output,
                'unexpected signed-permutation native FLINT receipt: ' + output)
    subprocess.run([str(run/'cblas-smoke-base.exe')],env=env,check=True)
    return 13, 3


def build(args):
    run = mapped(args.run, args.prefix)
    require(not run.exists(), '--run must not exist; never rebuild or merge a live run')
    require(not args.p and args.limit_primes is None, 'build has no prime-selection side effect')
    require(os.name == 'nt', 'supported fresh build path is native Windows; no WSL command is supported')
    try:
        native_build(args)
        names = ['ExactBlockedDet.cpp', 'FlintProjector.cpp', 'export_original.cpp',
                 'flint_lu.cpp', 'FlintOne.py', 'FlintLane.py',
                 *PROJECTION_BINARIES, FLINT_BINARY, 'libopenblas.dll', 'dll-path.txt', 'runtime-libraries.txt']
        (run / 'build-hashes.txt').write_text(
            ''.join(name + ' ' + digest(run / name) + '\n' for name in names),
            encoding='ascii', newline='\n')
        for name in names:
            print('PIN ' + name + ' sha256=' + digest(run / name))
        print('BUILD_COMPLETE run=' + str(run) +
              ' native_windows_smoke=negative_and_permutation_pass no_determinants_launched=1')
    except BaseException:
        if run.is_dir():
            (run / 'BUILD_INCOMPLETE').write_text(
            'Incomplete build: no replay is authorized.\n', encoding='ascii', newline='\n')
        raise


def settings(run):
    require(run.is_dir(), 'replay directory does not exist: ' + str(run))
    require(not (run / 'BUILD_INCOMPLETE').exists(), 'refusing an incomplete build')
    # The runtime-libraries receipt is separately validated on each launch.
    values = {}
    for line in (run / 'build-settings.txt').read_text('ascii').splitlines():
        require(line.count('=') == 1, 'malformed generated settings line')
        key, value = line.split('=', 1)
        require(key and key not in values, 'duplicate or empty generated setting')
        values[key] = value
    require(values.get('sources_read_only') == 'true', 'unknown run settings')
    return values


def pins(run):
    result = {}
    for line in (run / 'build-hashes.txt').read_text('ascii').splitlines():
        require(line.count(' ') == 1, 'malformed private build hash line')
        name, sha = line.split(' ')
        require(name not in result and re.fullmatch(r'[0-9a-f]{64}', sha), 'invalid build hash pin')
        require(re.fullmatch(r'(?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+',name) is not None,'unsafe build pin name')
        require((run / name).is_file() and digest(run / name) == sha,
                'frozen private build file differs: ' + name)
        result[name] = sha
    return result


def launch(args,cfg):
    require(sys.platform=='win32','new native launch is Windows only')
    run, campaign=mapped(args.run,args.prefix),mapped(args.campaign,args.prefix)
    require(run.is_dir() and campaign.is_dir(),'run/campaign must exist')
    cfg,plan,primes=read_campaign(campaign)
    settings_data=settings(run)
    require(Path(settings_data['campaign']).resolve()==campaign.resolve(),'run campaign differs from selected campaign')
    cfg=dict(cfg,files={role:{'path':settings_data[role]} for role in ('matrix','rows','ops')})
    require(1<=args.workers<=args.max_workers<=4,'explicit --workers 1..4; scale only after isolated single-worker validation')
    total=len(args.p) if args.p else args.limit_primes
    require(total is not None and 1<=total<=args.max_primes,
            'refuse implicit long campaign: choose explicit --p or --limit-primes <= --max-primes (default 1)')
    chosen=[p for p in primes[:total]] if not args.p else list(args.p)
    require(len(chosen)==len(set(chosen)) and set(chosen)<=set(primes),'prime not in campaign plan')
    inputs=resolve_input_paths(args,cfg)
    require(len(inputs)==3,'supply --matrix --rows --ops or --input-dir')
    workers=min(args.workers,8,len(chosen))
    require(not any((run/'records'/f'{p:07d}.log').exists() for p in chosen),'refuse overwrite receipt')
    require(not any((run/'work'/f'{primes.index(p)}-{p}').exists() for p in chosen),'refuse reuse work folder')
    (run/'reservations').mkdir(exist_ok=True)
    held=[]
    for p in chosen:
        reservation=run/'reservations'/f'{p:07d}.txt'
        try:
            with reservation.open('x',encoding='ascii',newline='\n') as f:
                f.write('native replay reserved; success receipt is authoritative\n')
            held.append(reservation)
        except FileExistsError:
            for item in held:
                item.unlink()
            raise RuntimeError('selected prime has an active or unresolved reservation: '+str(p))
    # Once reserved, every non-record exit must leave the reservation for review.
    # Hash the raw data once in the trusted dispatcher; the worker rechecks it.
    for role,source in inputs.items():
        require(source.is_file() and digest(source)==PINNED[role],'wrong raw input: '+role)
    for lane in range(workers):
        lane_primes=[p for p in chosen if primes.index(p)%workers==lane]
        subprocess.run([sys.executable,'-B',str(run/'FlintLane.py'),str(run),str(campaign),str(lane),
                        str(inputs['matrix']),str(inputs['rows']),str(inputs['ops']),'--p',','.join(map(str,lane_primes)),
                        '--workers',str(workers),'--dry-run'],check=True,env=dict(os.environ,K28_POSIX_MAP=args.prefix))
    require(not any((run/'records'/f'{p:07d}.new').exists() for p in chosen),'existing transient receipt')
    native_runtime_check(run)
    # A job sandbox may terminate this dispatcher after children detach; do not
    # rely on dispatcher lifetime to clear a reservation. It stays until success.
    # Unique short job name; no overwriting/reusing launch metadata.
    import datetime
    job=run/'work'/('launch-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ'))
    job.mkdir()
    lanes=[]
    for lane in range(workers): lanes.append(','.join(str(p) for p in chosen if primes.index(p)%workers==lane))
    env=dict(os.environ,K28_NATIVE='1',K28_POSIX_MAP=args.prefix,K28_DLL_PATH=(run/'dll-path.txt').read_text('ascii').strip(),
             K28_MATRIX_SHA256=PINNED['matrix'],K28_ROWS_SHA256=PINNED['rows'],K28_OPS_SHA256=PINNED['ops'],
             K28_FLINT_SOURCE_SHA256=FLINT_SHA)
    for lane,tasks in enumerate(lanes):
        script=run/'FlintLane.py'
        destination=job/f'lane-{lane}.log'
        with destination.open('x',encoding='ascii',newline='\n') as output:
            process=subprocess.Popen([sys.executable,'-B',str(script),str(run),str(campaign),str(lane),str(inputs['matrix']),str(inputs['rows']),str(inputs['ops']),'--workers',str(workers),'--p',tasks],stdout=output,stderr=subprocess.STDOUT,env=env)
            (job/f'lane-{lane}.pid').write_text(str(process.pid)+'\n',encoding='ascii')
    print(f'NATIVE_LAUNCHED run={run} workers={workers} primes={len(chosen)} metadata={job} not_finished=1')


def native_one(args):
    """One foreground p: a finite, optional diagnostic (no long campaign)."""
    cfg,_,primes=read_campaign(args.campaign)
    raw_settings=settings(args.run)
    require(args.campaign.is_absolute() and args.run.is_absolute(),'native-one requires absolute run/campaign')
    require(Path(raw_settings['campaign']).resolve()==args.campaign.resolve(),'native-one campaign differs from build')
    cfg=dict(cfg,files={role:{'path':raw_settings[role]} for role in ('matrix','rows','ops')})
    p=args.launch_primes[0]
    require(p in primes,'prime not in plan')
    inputs=resolve_input_paths(args,cfg)
    require(len(inputs)==3,'native-one needs all raw paths')
    require(not (args.run/'records'/f'{p:07d}.log').exists(),'refuse overwrite receipt')
    require(not (args.run/'work'/f'{primes.index(p)}-{p}').exists(),'refuse work reuse')
    reserved=args.run/'reservations'/f'{p:07d}.txt'
    reserved.parent.mkdir(exist_ok=True)
    require(not reserved.exists(),'selected prime is already reserved by an async launch')
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    subprocess.run([sys.executable,'-B',str(args.run/'FlintLane.py'),str(args.run),str(args.campaign),str(primes.index(p)%8),
                    str(inputs['matrix']),str(inputs['rows']),str(inputs['ops']),'--p',str(p),'--dry-run'],
                   check=True,env=dict(env,K28_POSIX_MAP=args.prefix))
    native_runtime_check(args.run)
    reserved=args.run/'reservations'/f'{p:07d}.txt'
    with reserved.open('x',encoding='ascii',newline='\n') as f:
        f.write('native replay reserved; success receipt is authoritative\n')
    environment=dict(os.environ,K28_NATIVE='1',K28_POSIX_MAP=args.prefix,K28_DLL_PATH=(args.run/'dll-path.txt').read_text('ascii').strip(),K28_FLINT_SOURCE_SHA256=FLINT_SHA)
    index=primes.index(p)
    try:
        subprocess.run([sys.executable,'-B',str(args.run/'FlintLane.py'),str(args.run),str(args.campaign),str(index%8),str(inputs['matrix']),str(inputs['rows']),str(inputs['ops']),'--p',str(p)],env=environment,check=True)
    except BaseException:
        if reserved.exists(): reserved.unlink()
        raise


def scan(args):
    run = mapped(args.run, args.prefix)
    valid, rejected = [], []
    folder = run / 'records'
    paths = sorted(folder.glob('*.log')) if folder.is_dir() else []
    for path in paths:
        text = path.read_text('ascii')
        if text.startswith('FLINT_REPLAY_V1\t') and text.endswith('\n') and text.count('\n') == 1:
            valid.append(path)
        else:
            rejected.append(path)
    reservation_dir=run/'reservations'
    pending=sorted(reservation_dir.glob('*.txt')) if reservation_dir.is_dir() else []
    print(f'ACTIVE_RESERVATIONS {len(pending)}')
    for path in pending[:16]:
        print('UNRESOLVED_RESERVATION prime=' + path.stem)
    if len(pending) > 16:
        print(f'RESERVATIONS_ELIDED {len(pending)-16}; read private directory for full list')
    for path in rejected:
        print('REJECTED_RECORD file=' + str(path))
    print('STATUS_ONLY no_arithmetic_guard=1 no_crt_proof=1')
    return 0 if len(valid) == 1381 else 1


def record(path, p, index, prefix, settings_file):
    text = path.read_text('ascii')
    require(text.startswith('FLINT_REPLAY_V1\t') and text.endswith('\n') and
            text.count('\n') == 1, 'missing or malformed replay receipt: ' + str(p))
    pairs = text[:-1].split('\t')[1:]
    require(all(pair.count('=') == 1 for pair in pairs), 'malformed replay key=value')
    fields = dict(pair.split('=', 1) for pair in pairs)
    require(set(fields) == FIELDS, 'missing/extra receipt fields: ' + str(p))
    for key in ('p', 'det', 'rank', 'n', 'raw_rank', 'factor', 'core_bytes', 'index', 'original_lane'):
        require(re.fullmatch(r'[0-9]+', fields[key]), 'nonintegral replay field: ' + key)
    for key in ('A_sha256', 'rows_sha256', 'ops_sha256', 'source_sha256', 'detector_sha256',
                'core_sha256', 'file_sha256', 'factor_sha256'):
        require(re.fullmatch(r'[0-9a-f]{64}', fields[key]), 'invalid replay hash: ' + key)
    require((int(fields['p']), int(fields['index']), int(fields['original_lane'])) ==
            (p, index, index % 8), 'wrong prime/index/global lane')
    require((fields['rank'], fields['n'], fields['raw_rank']) == ('9954', '9954', '92638'),
            'wrong core rank/dimension or raw rank')
    require(int(fields['core_bytes']) == CORE_BYTES, 'wrong literal core size')
    require((fields['A_sha256'], fields['rows_sha256'], fields['ops_sha256']) ==
            (PINNED['matrix'], PINNED['rows'], PINNED['ops']), 'receipt raw hashes differ')
    require(fields['source_sha256'] == PROJECTOR_SHA and fields['detector_sha256'] == FLINT_SHA,
            'unreviewed projection/detection source')
    require(int(fields['factor']) in (1, p - 1), 'sign factor is not +/-1')
    require(fields['core_sha256'] == fields['file_sha256'], 'detached core identity is missing')
    determinant = int(fields['det'])
    require(0 <= determinant < p, 'determinant out of field range')
    log = mapped(path.parent.parent / 'work' / f'{index}-{p}' / 'flint.log', prefix)
    actual = log.read_text('ascii').splitlines()
    require(len(actual) == 2 and actual[1] == 'Exit status: 0',
            'FLINT log must have exactly one output and one terminal exit row')
    require(re.fullmatch(fr'SECOND_EXACT_FLINT_LU prime={p} n=9954 det={determinant} '
                        fr'rank=9954 outer_factor={fields["factor"]} '
                        r'algorithm=recursive threads=1 lu_seconds=[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?',
                        actual[0]),
            'actual FLINT stdout/exit receipt mismatch: ' + str(p))
    return determinant


def verify(args):
    run, campaign = mapped(args.run, args.prefix), mapped(args.campaign, args.prefix)
    require(campaign.is_dir(), 'campaign does not exist: ' + str(campaign))
    cfg, plan, primes = read_campaign(campaign)
    require(math.prod(primes).bit_length() == plan['product_bits'], 'plan modulus bits differ')
    if args.verify_foreign:
        print('FOREIGN_RUN_AUDIT binary_reproduction=NOT_CLAIMED')
    else:
        frozen = settings(run)
    # Campaign schema describes the original POSIX roles. Allow a caller to
    # provide native files with identical hashes instead of shelling out to WSL.
    if args.input_dir is not None or any((args.matrix,args.rows,args.ops)):
        overrides = resolve_input_paths(args,cfg)
    else:
        overrides = {}
    for role in PINNED:
        if role in overrides:
            source = mapped(overrides[role], args.prefix)
        else:
            source = mapped(cfg['files'][role]['path'], args.prefix)
        require(digest(source) == PINNED[role], 'actual input identity mismatch: ' + role)
    bound_path = mapped(cfg['files']['bound']['path'], args.prefix)
    with bound_path.open('r', encoding='ascii') as f:
        match = re.fullmatch(r'index_bound ([0-9a-f]+)\n', f.readline())
    require(match, 'unrecognized original index bound')
    upper_bound = int(match.group(1), 16)
    certificate = None
    for witness in plan['witnesses']:
        path = mapped(witness['path'], args.prefix)
        require(digest(path) == witness['sha256'], 'campaign witness mismatch: ' + str(path))
        if path.suffix == '.cert':
            certificate = path
    require(certificate is not None, 'no full-row certificate witness')
    with certificate.open('r', encoding='ascii') as f:
        require(f.readline().split() == ['K28ROWORDER2', '149155', '92638', '4', '9954'],
                'wrong full-row certificate header')
        denominator = int(f.readline(), 16)
    require(denominator > 0 and all(math.gcd(p, denominator) == 1 for p in primes),
            'denominator is zero or not coprime to the plan')
    for source, expected in (('ExactBlockedDet.cpp', PROJECTOR_SHA), ('flint_lu.cpp', FLINT_SHA)):
        require(digest(run / source) == expected, 'frozen replay source changed: ' + source)
    quotient_bound = upper_bound // denominator
    require(int(plan['quotient_bound_hex'], 16) == quotient_bound,
            'original bound/certificate denominator mismatch')
    require(math.prod(primes) > 2 * quotient_bound, 'insufficient selected-minor quotient modulus')
    require(args.limit_primes is None or 0 < args.limit_primes <= 1381,
            '--limit-primes must be in 1..1381')
    require(not (args.p and args.limit_primes), 'choose --p or --limit-primes, not both')
    if args.p:
        require(len(args.p) == len(set(args.p)) and set(args.p) <= set(primes),
                '--p must select distinct planned primes')
        chosen = [p for p in primes if p in args.p]
    elif args.limit_primes:
        chosen = primes[:args.limit_primes]
    else:
        chosen = primes
    config_sha = hashlib.sha256((campaign / 'config.json').read_bytes()).hexdigest()
    indices = {p: i for i, p in enumerate(primes)}
    where = {p: lane['dir'] for lane in plan['lanes'] for p in lane['primes']}
    quotients = {}
    for p in chosen:
        determinant = record(run / 'records' / f'{p:07d}.log', p, indices[p], args.prefix, None)
        old = json.loads((campaign / where[p] / 'records' / f'{p:07d}.json').read_text('ascii'))
        require(old == {'config_sha256': config_sha, 'det_mod_p': determinant, 'p': p},
                'independent/original determinant mismatch: ' + str(p))
        quotient = determinant * pow(denominator, -1, p) % p
        require(denominator * quotient % p == determinant, 'denominator direction mismatch')
        quotients[p] = quotient
    if len(chosen) != len(primes):
        print(f'FLINT_SELECTED_RESIDUES_OK count={len(chosen)} no_crt_claim=1')
        return
    value, modulus = 0, 1
    for p in primes:
        value += ((quotients[p] - value) * pow(modulus, -1, p) % p) * modulus
        modulus *= p
    centered = value - modulus if 2 * value > modulus else value
    require(abs(centered) <= quotient_bound, 'quotient exceeds selected-minor bound')
    print('INDEPENDENT_FLINT_CRT_COMPLETE all_replays=1381 original_comparison=PASS')
    print(f'product_bits={modulus.bit_length()} q_hex={centered:x} q_mod_4={centered % 4}')
    print('DENOMINATOR_SOURCE=full-row-GMP-certificate scope=selected_minor_quotient_only')
    print('NO_UNQUALIFIED_GLOBAL_ORDER_CLAIM')


def parse():
    ap = argparse.ArgumentParser(description=__doc__)
    actions = ap.add_mutually_exclusive_group(required=True)
    actions.add_argument('--build', action='store_true', help='freeze/build native Windows; no work launched')
    actions.add_argument('--launch', action='store_true', help='native Windows finite launch; POSIX Python only via FlintLane --posix')
    actions.add_argument('--status', action='store_true')
    actions.add_argument('--verify', '--finished', action='store_true')
    actions.add_argument('--verify-foreign', action='store_true')
    actions.add_argument('--native-one',action='store_true',help='one selected planned prime, explicit foreground execution')
    ap.add_argument('--max-primes',type=int,default=1,help='caps native launch (user must explicitly enlarge; no automatic full run)')
    ap.add_argument('--max-workers',type=int,default=4,help='maximum new native worker concurrency; hard cap 4 per lead')
    ap.add_argument('--run', type=Path, required=True, help='private generated directory, must not exist for --build')
    ap.add_argument('--workers', type=int, default=0, help='explicit native finite worker count 1..2; default 0 launches none')
    ap.add_argument('--projector-source', type=Path, default=LOCAL_ROOT if (LOCAL_ROOT / 'ExactBlockedDet.cpp').is_file() else LEGACY_ROOT)
    ap.add_argument('--generator-base', type=Path, help='alias of --projector-source directory')
    ap.add_argument('--campaign', type=Path)
    ap.add_argument('--matrix', type=Path, help='explicit native mapped raw input override')
    ap.add_argument('--rows', type=Path)
    ap.add_argument('--ops', type=Path)
    ap.add_argument('--input-dir', type=Path,
                    help='folder with source.sparse, v2minor.ids, v2minor-inact.ops')
    ap.add_argument('--flint-home', type=Path, help='native LLVM FLINT prefix, include/ and bin/libflint.dll')
    ap.add_argument('--blas-home', type=Path, help='native Julia OpenBLAS artifact prefix or another explicit bin/')
    ap.add_argument('--cxx', help=argparse.SUPPRESS)
    ap.add_argument('--llvm-home', type=Path, default='C:/Users/centa/scoop/apps/llvm/current/bin',
                    help='directory containing llvm-dlltool.exe; no C++ compiler selected')
    ap.add_argument('--msvc-home', type=Path, help='complete MSVC x64 prefix, no MinGW sysroot')
    ap.add_argument('--lp64-blas-home', type=Path, help='installed FLINT LP64 OpenBLAS prefix or bin (NOT the projector ILP64 DLL)')
    ap.add_argument('--dll-path', help='DLL-directory list; flight/runtime only, not ad-hoc libraries in source')
    ap.add_argument('--prefix', default=DEFAULT_PREFIX,
                    help='optional UNC prefix for legacy recorded POSIX paths; never invokes WSL')
    ap.add_argument('--limit-primes', type=int, help='build/launch first-N planned assignments total; verifier prefix')
    ap.add_argument('--prime', type=int, action='append', dest='launch_primes', help='explicit planned prime(s), launch only')
    ap.add_argument('--p', type=int, action='append', help='explicit planned prime, repeatable')
    args = ap.parse_args()
    if args.generator_base:
        require(args.projector_source in (LOCAL_ROOT, LEGACY_ROOT), 'use only one generator-directory override')
        args.projector_source = args.generator_base
    require(0 <= args.workers <= args.max_workers <= 2 and args.max_primes >= 1,
            'worker count/cap must stay within native 1..2 (or zero when not launching)')
    if args.workers:
        require(args.workers >= 1, 'native launch requires one or two workers')
    require('--campaign' in sys.argv or args.status, 'explicit absolute --campaign is required except for --status')
    if args.campaign:
        args.campaign = mapped(args.campaign.expanduser(), args.prefix)
    if args.build:
        require(os.name == 'nt', 'no POSIX/WSL fresh build is supported by this public driver')
        require(args.run.is_absolute(), 'absolute --run is required')
        require(args.campaign is not None, 'record the intended --campaign explicitly')
        require(not args.p and args.limit_primes is None, 'build has no prime-selection side effect')
        build(args)
    elif args.launch:
        require(not args.p and bool(args.limit_primes or args.launch_primes),
                'launch needs bounded --prime or --limit-primes')
        args.p=args.launch_primes or []
        launch(args, None)
    elif args.native_one:
        require(len(args.launch_primes)==1 and not args.p,'--native-one needs exactly one --prime')
        native_one(args)
    elif args.status:
        require(not args.p and args.limit_primes is None, 'status has no mathematical filters')
        return scan(args)
    else:
        require(args.campaign is not None and args.campaign.is_absolute(), 'absolute --campaign is required')
        require(args.run.is_absolute(), 'absolute --run is required')
        verify(args)
    return 0


if __name__ == '__main__':
    try:
        raise SystemExit(parse())
    except (RuntimeError, OSError, ValueError, KeyError, TypeError,
            subprocess.CalledProcessError, json.JSONDecodeError) as error:
        print('FLINT_REPLAY_FAILED ' + str(error), file=sys.stderr)
        raise SystemExit(1)
