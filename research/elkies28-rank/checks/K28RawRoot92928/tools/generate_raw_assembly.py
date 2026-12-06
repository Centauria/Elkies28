#!/usr/bin/env python3
"""Generate or byte-check the full 92928-entry raw-root Lean certificate.

363 blocks of 256 entries are assembled as 11 groups of 33 blocks, then as
one Fin 92928 family.  No generated declaration concerns generation or exactness.
"""
from pathlib import Path
import argparse, hashlib, json
import generate_raw_roots as roots
SIZE=256
BLOCKS=363
PER_GROUP=33
GROUP_SIZE=SIZE*PER_GROUP

def expected_blocks(args):
    out=[]
    for b in range(BLOCKS):
        start=b*SIZE
        data=roots.load(args.columns)[start:start+SIZE]
        # Reuse the single-block generator into a temporary free buffer by
        # constructing exactly its deterministic text here through its API.
        # Calling main would require filesystem writes, so this branch is below.
        out.append((start,data))
    return out

def shared_cert(start,entry):
    i,p,r,t=entry
    return ('{ original := ⟨%d, by norm_num⟩, p := %d, hp := Block%05d.hp%d, '
            'r := %d, t := %d, hrt := by decide, hc1 := Block%05d.hc1%d, '
            'hpExp := Block%05d.hpExp%d, ht := by decide }')%(i,p,start,p,r,t,start,p,start,p)

def legacy_block_text(start,data):
    """Original independent-proof format, retained for already replayed blocks."""
    n=len(data)
    lines=['import K28CompactRoot','','set_option maxRecDepth 100000','set_option maxHeartbeats 400000','',
      'open Polynomial NumberField IsDedekindDomain','open scoped BigOperators','',
      'namespace Elkies28.K28CompactRoot.RawRoot','noncomputable section','',
      'open Elkies28.K28PrimeThree Elkies28.K28RawSegment','',
      '/-- Raw-root certificates %d through %d; original columns are stored explicitly. -/'%(start,start+n-1),
      'def cert%05d : Fin %d → RootCert := !['% (start,n),
      ',\n'.join('  '+roots.cert(x) for x in data),']','',
      '/-- Actual maximal-order primes indexed by this raw-root block. -/',
      'noncomputable def prime%05d (i : Fin %d) : HeightOneSpectrum (𝓞 K28Cubic.K) :='%(start,n),
      '  primeOfCert (cert%05d i)'%start,'',
      '/-- The literal original-column indexing is checked for all entries. -/',
      'theorem cert%05d_original : CertSeq %d cert%05d := by intro i; fin_cases i <;> rfl'%(start,start,start),'',
      'theorem cert%05d_rawRoot (i : Fin %d) : rawEval (cert%05d i).p (cert%05d i).r = 0 := by'%(start,n,start,start),
      '  exact cert_rawRoot (cert%05d i)'%start,'',
      '@[simp] theorem prime%05d_absNorm (i : Fin %d) :'%(start,n),
      '    (prime%05d i).asIdeal.absNorm = (cert%05d i).p := by'%(start,start),
      '  simp [prime%05d]'%start,'',
      '@[simp] theorem prime%05d_inertiaDeg (i : Fin %d) :'%(start,n),
      '    (prime%05d i).asIdeal.inertiaDeg ℤ = 1 := by'%start,
      '  simp [prime%05d]'%start,'',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.cert%05d_original'%start,
      '#print axioms Elkies28.K28CompactRoot.RawRoot.cert%05d_rawRoot'%start,
      '#print axioms Elkies28.K28CompactRoot.RawRoot.prime%05d_absNorm'%start,
      '#print axioms Elkies28.K28CompactRoot.RawRoot.prime%05d_inertiaDeg'%start,
      'end','end Elkies28.K28CompactRoot.RawRoot','']
    return '\n'.join(lines)

def block_text(start,data):
    if start < 15360:
        return legacy_block_text(start,data)
    return shared_block_text(start,data)

def shared_block_text(start,data):
    n=len(data)
    helpers=[]
    seen=set()
    for i,p,r,t in data:
        if p in seen: continue
        seen.add(p)
        helpers += ['theorem hp%d : Nat.Prime %d := by norm_num'%(p,p),
          'theorem hc1%d : (K28Cubic.c1 : ZMod %d) ≠ 0 := by decide'%(p,p),
          'theorem hpExp%d : ¬ %d ∣ RingOfIntegers.exponent theta :='%(p,p),
          '  not_dvd_exponent_of_norm %d (by norm_num [K28Cubic.cubA, K28Cubic.cubC])'%p]
    lines=['import K28CompactRoot','','set_option maxRecDepth 100000','set_option maxHeartbeats 400000','',
      'open Polynomial NumberField IsDedekindDomain','open scoped BigOperators','',
      'namespace Elkies28.K28CompactRoot.RawRoot','noncomputable section','',
      'open Elkies28.K28PrimeThree Elkies28.K28RawSegment','',
      'namespace Block%05d'%start]
    lines += helpers
    lines += ['end Block%05d'%start,'',
      '/-- Raw-root certificates %d through %d; original columns are stored explicitly. -/'%(start,start+n-1),
      'def cert%05d : Fin %d → RootCert := !['% (start,n),
      ',\n'.join('  '+shared_cert(start,x) for x in data),']','',
      '/-- Actual maximal-order primes indexed by this raw-root block. -/',
      'noncomputable def prime%05d (i : Fin %d) : HeightOneSpectrum (𝓞 K28Cubic.K) :='%(start,n),
      '  primeOfCert (cert%05d i)'%start,'',
      '/-- The literal original-column indexing is checked for all entries. -/',
      'theorem cert%05d_original : CertSeq %d cert%05d := by intro i; fin_cases i <;> rfl'%(start,start,start),'',
      'theorem cert%05d_rawRoot (i : Fin %d) : rawEval (cert%05d i).p (cert%05d i).r = 0 := by'%(start,n,start,start),
      '  exact cert_rawRoot (cert%05d i)'%start,'',
      '@[simp] theorem prime%05d_absNorm (i : Fin %d) :'%(start,n),
      '    (prime%05d i).asIdeal.absNorm = (cert%05d i).p := by'%(start,start),
      '  simp [prime%05d]'%start,'',
      '@[simp] theorem prime%05d_inertiaDeg (i : Fin %d) :'%(start,n),
      '    (prime%05d i).asIdeal.inertiaDeg ℤ = 1 := by'%start,
      '  simp [prime%05d]'%start,'',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.cert%05d_original'%start,
      '#print axioms Elkies28.K28CompactRoot.RawRoot.cert%05d_rawRoot'%start,
      '#print axioms Elkies28.K28CompactRoot.RawRoot.prime%05d_absNorm'%start,
      '#print axioms Elkies28.K28CompactRoot.RawRoot.prime%05d_inertiaDeg'%start,
      'end','end Elkies28.K28CompactRoot.RawRoot','']
    return '\n'.join(lines)

def tree(items, cert=True):
    """Balanced append (or CertSeq proof) tree for [(base,size,name),...]."""
    if len(items)==1:
        base,size,name=items[0]
        return ('cert%05d'%name if cert else 'cert%05d_original'%name)
    mid=len(items)//2
    left,right=items[:mid],items[mid:]
    lsize=sum(x[1] for x in left)
    if cert:
        return 'Fin.append (%s) (%s)'%(tree(left,True),tree(right,True))
    return ('CertSeq.append _ _ (%s) (%s)'%
            (tree(left,False),tree(right,False)))

def header(imports):
    return imports+['','set_option maxRecDepth 1000000','set_option maxHeartbeats 1000000','',
      'open Polynomial NumberField IsDedekindDomain','open scoped BigOperators','',
      'namespace Elkies28.K28CompactRoot.RawRoot','noncomputable section','',
      'open Elkies28.K28PrimeThree Elkies28.K28RawSegment','']

def group_text(g):
    start=g*PER_GROUP*SIZE
    items=[(b*SIZE,SIZE,b*SIZE) for b in range(g*PER_GROUP,(g+1)*PER_GROUP)]
    lines=header(['import RawRoot.C%05d'%(b*SIZE) for b in range(g*PER_GROUP,(g+1)*PER_GROUP)])
    lines += ['/-- A balanced block of 8448 literals, retaining the exact source indices. -/',
      'def certGroup%02d : Fin %d → RootCert :='%(g,GROUP_SIZE),'  '+tree(items,True),'',
      'theorem certGroup%02d_original : CertSeq %d certGroup%02d := by'%(g,start,g),
      '  unfold certGroup%02d'%g,'  exact '+tree(items,False),'',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup%02d_original'%g,
      'end','end Elkies28.K28CompactRoot.RawRoot','']
    return '\n'.join(lines)

def top_text():
    items=[(g*GROUP_SIZE,GROUP_SIZE,g) for g in range(11)]
    ctree=tree([(b,s,'certGroup%02d'%n if False else b) for b,s,n in items],True)
    # The leaf naming helper uses numeric names; make the group tree explicitly.
    def gt(es,proof=False):
        if len(es)==1:
            b,s,n=es[0]
            return 'certGroup%02d'%n+('_original' if proof else '')
        mid=len(es)//2
        if not proof:
            return 'Fin.append (%s) (%s)'%(gt(es[:mid]),gt(es[mid:]))
        return 'CertSeq.append _ _ (%s) (%s)'%(gt(es[:mid],True),gt(es[mid:],True))
    lines=header(['import RawRoot.G%02d'%g for g in range(11)])
    lines += ['/-- All 92928 raw `r` columns in literal raw-file order. -/',
      'def rawCert92928 : Fin 92928 → RootCert :=','  '+gt(items),'',
      'theorem rawCert92928_seq : CertSeq 0 rawCert92928 := by',
      '  unfold rawCert92928','  exact '+gt(items,True),'',
      '/-- Their genuine maximal-order primes. -/',
      'noncomputable def rawPrime92928 (i : Fin 92928) : HeightOneSpectrum (𝓞 K28Cubic.K) :=',
      '  primeOfCert (rawCert92928 i)','',
      '@[simp] theorem rawPrime92928_absNorm (i : Fin 92928) :',
      '    (rawPrime92928 i).asIdeal.absNorm = (rawCert92928 i).p := by',
      '  simp [rawPrime92928]','',
      '@[simp] theorem rawPrime92928_inertiaDeg (i : Fin 92928) :',
      '    (rawPrime92928 i).asIdeal.inertiaDeg ℤ = 1 := by',
      '  simp [rawPrime92928]','',
      'theorem rawCert92928_original (i : Fin 92928) :',
      '    (rawCert92928 i).original = rawOriginalFin i := by',
      '  apply Fin.ext','  change (rawCert92928 i).original.val = rawOriginalAt i.val',
      '  simpa using rawCert92928_seq i','',
      'def rawOriginal92928 (i : Fin 92928) : Fin 92945 := (rawCert92928 i).original','',
      'theorem rawOriginal92928_eq : rawOriginal92928 = rawOriginalFin := by',
      '  funext i','  exact rawCert92928_original i','',
      'theorem rawOriginal92928_injective : Function.Injective rawOriginal92928 := by',
      '  rw [rawOriginal92928_eq]','  intro i j h','  apply Fin.ext',
      '  apply rawOriginalAt_strictMono.injective','  exact congrArg Fin.val h','',
      '/-- Their classes in the genuine ordinary ideal class group. -/',
      'noncomputable def rawClass92928 (i : Fin 92928) :',
      '    Additive (ClassGroup (𝓞 K28Cubic.K)) :=',
      '  Additive.ofMul (rawPrime92928 i).classGroupMk','',
      '/-- The free-class map on all 92928 raw-root columns. -/',
      'noncomputable def rawPi92928 : (Fin 92928 → ℤ) →ₗ[ℤ]',
      '    Additive (ClassGroup (𝓞 K28Cubic.K)) :=',
      '  ∑ i, (LinearMap.proj i).smulRight (rawClass92928 i)','',
      'lemma rawPi92928_apply (x : Fin 92928 → ℤ) :',
      '    rawPi92928 x = ∑ i, x i • rawClass92928 i := by',
      '  simp [rawPi92928]','',
      '#print rawPrime92928','#print rawPi92928',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.rawCert92928_seq',
      'theorem rawCert92928_rawRoot (i : Fin 92928) :',
      '    rawEval (rawCert92928 i).p (rawCert92928 i).r = 0 := by',
      '  exact cert_rawRoot (rawCert92928 i)','',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.rawCert92928_rawRoot',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.rawPrime92928_absNorm',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.rawPrime92928_inertiaDeg',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.rawOriginal92928_injective',
      '#print axioms Elkies28.K28CompactRoot.RawRoot.rawPi92928_apply',
      'end','end Elkies28.K28CompactRoot.RawRoot','']
    return '\n'.join(lines)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('columns');ap.add_argument('--out',required=True);ap.add_argument('--check',action='store_true');args=ap.parse_args()
    out=Path(args.out); data=roots.load(args.columns)
    files={}
    for b in range(BLOCKS):
        start=b*SIZE
        files[out/'RawRoot'/('C%05d.lean'%start)]=block_text(start,data[start:start+SIZE])
    for g in range(11): files[out/'RawRoot'/('G%02d.lean'%g)]=group_text(g)
    files[out/'RawRootAll.lean']=top_text()
    changes=[]
    for p,text in sorted(files.items(),key=lambda x:str(x[0])):
        if args.check:
            assert p.exists(),str(p)
            assert p.read_text()==text,'byte mismatch: '+str(p)
        else:
            p.parent.mkdir(parents=True,exist_ok=True)
            if not p.exists() or p.read_text()!=text:
                p.write_text(text);changes.append(str(p))
    manifest={'columns_sha256':hashlib.sha256(Path(args.columns).read_bytes()).hexdigest(),
      'raw_root_columns':92928,'block_size':256,'blocks':363,'groups':11,'group_size':8448,
      'check':args.check,'files':len(files),'changed':changes,
      'source_sha256':{str(p.relative_to(out)):hashlib.sha256(text.encode()).hexdigest() for p,text in files.items()}}
    if not args.check:
        (out/'raw-root-manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'files':len(files),'changed':len(changes),'check':args.check,'columns_sha256':manifest['columns_sha256']}))
if __name__=='__main__':main()
