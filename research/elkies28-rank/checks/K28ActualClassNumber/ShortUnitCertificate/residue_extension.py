"""Exact finite-field nonpower certificates for THIS authenticated short pair.
No source text is patched or eval'ed. The shared finite-field engine receives
explicit identity guards computed from this component's compact tape, not the
old long pair's support. This does not prove full unit saturation or classNumber.
"""
from argparse import ArgumentParser
from pathlib import Path
import hashlib,sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]
sys.path.insert(0,str(HERE.parent/'UnitSaturation'))
import residue_saturation as rs


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('q',type=int)
    p.add_argument('primes',nargs='+',type=int)
    p.add_argument('--source',type=Path,required=True)
    p.add_argument('--raw',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    path=out/'pair.txt'
    count=[0,0]
    with path.open('x',encoding='ascii',newline='\n') as stream:
        for line in args.source.open(encoding='ascii'):
            row,x,y=line.split()
            for k,w in enumerate((-int(y,16),-int(x,16))):
                if w:
                    stream.write(f'{k} {row} {w}\n');count[k]+=1
    assert count==[78455,78455],count
    print('ADAPTED_SHORT_WEIGHTS support',count,'raw_iso_semantics_preserves_sign',flush=True)
    digest=hashlib.sha256(path.read_bytes()).hexdigest()
    assert digest=='cfb68ed5d76201e33bff8b7b3a50fff5f42b358701deaa566b9d2601dde8c476'
    return 0 if rs.run(args.q,args.raw,path,saturation_primes=tuple(args.primes),
        expected_support=count,expected_union=78455,
        expected_weight_l1_bits=[32438902,32444416],expected_digest=digest) else 2
if __name__=='__main__':sys.exit(main())
