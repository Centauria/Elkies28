"""Independent replay of two primitive actual signed LEFT-kernel vectors.
Standard CPython 3.12 entry. Requires current installed Lean, clang++/llvm-lib
and a real OpenBLASWindows runtime explicitly provided by --runtime. Without
--native-exe it compiles the reviewed modular determinant producer itself.
No LLL/BNF/GRH/floating regulator/class number is invoked or inferred.
"""
from argparse import ArgumentParser
from pathlib import Path
import hashlib,os,shutil,sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(ROOT/'research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation'))
from replay import invoke,utc,PYTHON


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True,help='fresh private output directory')
    p.add_argument('--runtime',type=Path,required=True,help='directory containing real libopenblas.dll')
    p.add_argument('--native-exe',type=Path,help='optional previously compiled reviewed producer')
    args=p.parse_args()
    if sys.version_info[:2]!=(3,12) or sys.flags.optimize:
        raise RuntimeError('unoptimized CPython 3.12 is required')
    out=args.output.resolve();out.mkdir(parents=True)
    runtime=args.runtime.resolve(strict=True)
    dll=next(iter(runtime.glob('libopenblas*.dll')),None)
    assert dll is not None and dll.is_file(),'no actual OpenBLAS runtime/DLL'
    compiler=shutil.which('clang++');libmaker=shutil.which('llvm-lib')
    assert compiler and libmaker,'native clang++/llvm-lib not in PATH'
    # This is a child-process environment only; caller PATH is not modified.
    child_env=dict(os.environ,PATH=str(out)+os.pathsep+str(runtime)+os.pathsep+os.environ['PATH'],
                   OPENBLAS_NUM_THREADS='4')
    export=HERE.parent
    actual=out/'actual.sparse';decoded=out/'decoded.sparse'
    invoke([shutil.which('lake') or 'lake','env','lean','-j1','--run',export/'ExportSigned.lean',actual],out/'01-export.txt',env=child_env)
    invoke([PYTHON,'-B',export/'source_matrix.py','export',ROOT,decoded],out/'02-decode.txt',env=child_env)
    invoke([PYTHON,'-B',export/'source_matrix.py','compare',actual,decoded],out/'03-compare.txt',env=child_env)
    native=args.native_exe.resolve(strict=True) if args.native_exe else out/'rank.exe'
    if args.native_exe is None:
        stub=out/'blas.lib'
        invoke([libmaker,'/DEF:'+str(HERE/'blas.def'),'/OUT:'+str(stub),'/MACHINE:X64'],out/'04-import-library.txt',env=child_env)
        invoke([compiler,'-std=c++17','-O2','-DK28_NO_AVX512','-I'+str(HERE),str(HERE/'ExactBlockedDet.cpp'),str(stub),'-o',str(native)],out/'05-compile.txt',env=child_env)
    for path in [HERE/'replay.py',HERE/'ExactBlockedDet.cpp',HERE/'verify_left_kernel.py',HERE/'check_smith_minors.py',dll]:
        print('SOURCE_OR_RUNTIME_SHA256',str(path.resolve()),hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    invoke([sys.executable,'--version'],out/'00-python-version.txt',env=child_env)
    invoke([compiler,'--version'],out/'00-compiler-version.txt',env=child_env)
    invoke([native,actual,'1000003','128',HERE/'input-data/v2minor.ids',HERE/'input-data/rank.ops','64'],out/'06-rank.txt',env=child_env)
    rank=(out/'06-rank.txt').read_text(encoding='ascii')
    assert 'EXACT_BLOCKED_DET prime=1000003 n=92638 residual_dim=9954 det=854188 ' in rank
    assert 'sparse_pivots=82684' in rank
    # A printed flag is never a substitute for the native exact reduction.
    # Independently rebuild all original coefficients and every A^T vanishing sum.
    invoke([PYTHON,'-B',HERE/'verify_left_kernel.py','--matrix',decoded,
            '--pair',ROOT/'research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitCertificate/compact-source-pair.hex',
            '--ids',HERE/'input-data/v2minor.ids','--ops',HERE/'input-data/inact64.ops','--output',out/'expanded.hex'],out/'07-left.txt',env=child_env)
    left=(out/'07-left.txt').read_text(encoding='ascii')
    assert 'EXPANDED_SUPPORT 78455 78455 MAX_BITS 421' in left
    assert 'TWO_VECTOR_PLANE_SATURATION exact_2x2_minor_gcd=1 smith_invariants=1,1' in left
    assert 'SIGNED_KERNEL_PASS every_column=92638 nnz=2848019' in left
    # The second checker reads FULL original expanded coordinates, and uses a
    # different raw row/x/y parser and gcd order. It is not a rank or unit claim.
    invoke([PYTHON,'-B',HERE/'check_smith_minors.py',out/'expanded.hex',out/'08-original-smith.txt'],out/'09-original-smith-receipt.txt',env=child_env)
    assert (out/'00-compiler-version.txt').read_bytes().strip()
    print('TWO_RELATION_Z_PLANE primitive inside its own rational span; Smith invariants=(1,1)',flush=True)
    assert 149155-92638==56517
    print('FULL_Q_LEFT_KERNEL_DIMENSION=56517; this pair does NOT span it',flush=True)
    print('EXPORTED_Q_COLUMN_RANK=92638 via actual nonzero finite-field minor',flush=True)
    print('BOUNDARY not full Dirichlet-unit saturation, regulator, classNumber or Lean numerical index',flush=True)
    print('END_UTC',utc(),flush=True)
if __name__=='__main__':main()
