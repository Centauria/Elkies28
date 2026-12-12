"""Plain CPython 3.12 replay of the short pair's signed rows and exact units.
Required installed tools: Lean/Lake pinned by the repository and native PARI/GP
2.18.1.  No Python package, uv, Bash, BNF, class-group or native_decide route.
"""
from argparse import ArgumentParser
from pathlib import Path
import shutil,sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(HERE.parent/'UnitSaturation'))
from replay import invoke,utc
from produce import produce
from check_matrix import verify
from independent_check import check
from log_rank import check as check_log_rank


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--gp',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--data',type=Path,help='optional zip with exactly the same three literal input files')
    args=p.parse_args()
    if sys.version_info[:2]!=(3,12) or sys.flags.optimize:
        raise RuntimeError('unoptimized native CPython 3.12 required for assertions')
    if not args.gp.is_file():
        raise ValueError('supply an actual native PARI/GP binary explicitly')
    out=args.output.resolve();out.mkdir(parents=True)
    data=out/'input-data'
    assert not data.exists()
    import zipfile
    with zipfile.ZipFile(args.data.resolve() if args.data is not None else HERE/'input-data.zip') as z:
        assert set(z.namelist())=={'RelationInput.txt','v2minor.ids','inact64.ops'}
        z.extractall(data)
    export=ROOT/'research/elkies28-rank/checks/K28GlobalIndex'
    invoke([shutil.which('lake') or 'lake','env','lean','-j1','--run',export/'ExportSigned.lean',out/'actual.sparse'],out/'01-export.txt')
    invoke([sys.executable,'-B',export/'source_matrix.py','export',ROOT,out/'decoded.sparse'],out/'02-decode.txt')
    invoke([sys.executable,'-B',export/'source_matrix.py','compare',out/'actual.sparse',out/'decoded.sparse'],out/'03-compare.txt')
    print('START_UTC',utc(),flush=True)
    produce(data,HERE/'compact-source-pair.hex',out/'expanded.hex')
    verify(out/'actual.sparse',out/'expanded.hex',out/'raw-unit-input.txt',data/'RelationInput.txt')
    invoke([args.gp.resolve(strict=True),'-q','-f','-s','536870912','--default','parisizemax=1600000000',HERE/'certify.gp'],out/'04-finite-places.txt',cwd=out)
    check(out/'04-finite-places.txt',out/'raw-unit-input.txt')
    check_log_rank(data/'RelationInput.txt',out/'expanded.hex',out/'05-dyadic.txt',800)
    logs=(out/'05-dyadic.txt').read_text(encoding='ascii')
    raw_rows = [line.split() for line in logs.splitlines()]
    determinant = [parts for parts in raw_rows if parts and parts[0] == 'subgroup_regulator']
    assert len(determinant) == 1 and len(determinant[0]) == 4
    low, high, precision = determinant[0][1:]
    assert int(precision) == 1600
    assert int(low, 16) * int(high, 16) > 0
    from UnitPlane import log_bounds as lb
    for name, low, high, precision in raw_rows:
        assert len(precision) <= 4
        assert int(precision) in (800, 1600)
        lb.enclose(name, (int(low, 16), int(high, 16)), int(precision), sys.stdout)
    print('SHORT_UNIT_CERTIFICATE_COMPLETE exact finite valuations=0 and rank=2; this is not a full unit or class-number certificate',flush=True)
    print('END_UTC',utc(),flush=True)
if __name__=='__main__':main()
