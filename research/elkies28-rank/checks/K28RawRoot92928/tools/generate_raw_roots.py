#!/usr/bin/env python3
"""Generate checked Lean RootCert tables from the retained Columns.txt.

Only non-special raw `r` columns are emitted.  Each translated root is
recomputed from the original raw root and checked independently in Python.
"""
from pathlib import Path
import argparse, hashlib, json
C1=64023127168000
K=3436517841995946837496929249
CUBA=-35676022072134269484503481261046298223875964999429256003
CUBC=-81734190921553911625559669772737848345984148653181341176726216553622238508296306498
SPECIAL={2,3,5,7,11,13,17,19,48463,20650099,
 376018840263193489397987439236873583997122096511452343225772113000611087671413,
 315574902691581877528345013999136728634663121}

def load(path):
    out=[]
    for line in Path(path).read_text().splitlines():
        i,p,tag=line.split(); i=int(i);p=int(p)
        assert i==len(out) or i<=92944
        if tag.startswith('r'):
            assert p not in SPECIAL,(i,p,tag)
            r=int(tag[1:]); t=(-C1*r-K)%p
            assert 0<=r<p and 0<=t<p
            assert (C1*r**3+int('10309553525987840512490787747')*r*r+
                    int('-3858878002265332645698861066081585182608')*r+
                    int('-69043295714402138353376748510210837676894689434302674'))%p==0
            assert (t**3+CUBA*t+CUBC)%p==0
            out.append((i,p,r,t))
    assert len(out)==92928
    assert [x[0] for x in out]==list(range(15,4899))+list(range(4901,92945))
    return out

def cert(entry):
    i,p,r,t=entry
    return ('{ original := ⟨%d, by norm_num⟩, p := %d, hp := by norm_num, '
            'r := %d, t := %d, hrt := by decide, hc1 := by decide, '
            'hpExp := not_dvd_exponent_of_norm %d '
            '(by norm_num [K28Cubic.cubA, K28Cubic.cubC]), ht := by decide }')%(i,p,r,t,p)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('columns');ap.add_argument('--start',type=int,default=0);ap.add_argument('--size',type=int,default=256);ap.add_argument('--out',required=True);args=ap.parse_args()
    data=load(args.columns)[args.start:args.start+args.size]
    n=len(data); assert n>0
    name='RawRoot.C%05d'%args.start
    lines=['import K28CompactRoot','','set_option maxRecDepth 100000','set_option maxHeartbeats 400000','',
      'open Polynomial NumberField IsDedekindDomain','open scoped BigOperators','',
      'namespace Elkies28.K28CompactRoot.RawRoot','noncomputable section','',
      'open Elkies28.K28PrimeThree Elkies28.K28RawSegment','',
      '/-- Raw-root certificates %d through %d; original columns are stored explicitly. -/'%(args.start,args.start+n-1),
      'def cert%05d : Fin %d → RootCert := !['% (args.start,n),
      ',\n'.join('  '+cert(x) for x in data),']','',
      '/-- Actual maximal-order primes indexed by this raw-root block. -/',
      'noncomputable def prime%05d (i : Fin %d) : HeightOneSpectrum (𝓞 K28Cubic.K) :='%(args.start,n),
      '  primeOfCert (cert%05d i)'%args.start,'',
      '/-- The literal original-column indexing is checked for all entries. -/',
      'theorem cert%05d_original : CertSeq %d cert%05d := by intro i; fin_cases i <;> rfl'%(args.start,args.start,args.start),'',
      '@[simp] theorem prime%05d_absNorm (i : Fin %d) :'%(args.start,n),
      '    (prime%05d i).asIdeal.absNorm = (cert%05d i).p := by'%(args.start,args.start),
      '  simp [prime%05d]'%args.start,'',
      '@[simp] theorem prime%05d_inertiaDeg (i : Fin %d) :'%(args.start,n),
      '    (prime%05d i).asIdeal.inertiaDeg ℤ = 1 := by'%args.start,
      '  simp [prime%05d]'%args.start,'',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.cert%05d_original'%args.start,
      '#print axioms Elkies28.K28CompactRoot.RawRoot.prime%05d_absNorm'%args.start,
      '#print axioms Elkies28.K28CompactRoot.RawRoot.prime%05d_inertiaDeg'%args.start,
      'end','end Elkies28.K28CompactRoot.RawRoot','']
    out=Path(args.out);out.parent.mkdir(parents=True,exist_ok=True);out.write_text('\n'.join(lines))
    print(json.dumps({'file':str(out),'start':args.start,'count':n,'first_original':data[0][0],'last_original':data[-1][0],'sha256':hashlib.sha256(out.read_bytes()).hexdigest()}))
if __name__=='__main__':main()
