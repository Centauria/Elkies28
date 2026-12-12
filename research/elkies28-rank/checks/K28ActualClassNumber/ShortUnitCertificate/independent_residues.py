"""Independent small-Q character replay from the compact tape and literal rows.
Different code from the producer's stream traversal. No GP, BNF, supply of a
field-to-finite-field ring homomorphism, or assumption of full unit saturation.
The exact source-pair finite-place proof is also compared, not just a green flag.
"""
from pathlib import Path
from io import TextIOWrapper
from zipfile import ZipFile
from math import isqrt,prod
import hashlib,re

ROOT=Path(__file__).resolve().parents[4]
SRC=Path(__file__).resolve().parent
EXPANDED_SHA='d2fb5c3ebc7277c4884c2dd686743413b8e0fdfb229617da1460950afd7c7246'
GP_SHA='8815e821f3f4a09248698d8e3eaaeef5a93e6f4199f14e77f2bca2e8a64fdac4'
ADAPTER_SHA='cfb68ed5d76201e33bff8b7b3a50fff5f42b358701deaa566b9d2601dde8c476'
A=-35676022072134269484503481261046298223875964999429256003
C=-81734190921553911625559669772737848345984148653181341176726216553622238508296306498
C1=64023127168000
K=3436517841995946837496929249
F=(C1,3*K,-3858878002265332645698861066081585182608,
   -69043295714402138353376748510210837676894689434302674)
D=306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184
M,N=149155,92638


def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(1<<20),b''):h.update(block)
    return h.hexdigest()


def unique_line(lines,prefix):
    found=[line for line in lines if line.startswith(prefix)]
    assert len(found)==1,(prefix,len(found))
    return found[0]


def ints(line,label):
    match=re.search(label+r'=\[([0-9, -]+)\]',line)
    assert match,line
    return [int(x) for x in match.group(1).replace(' ','').split(',')]


def check(public,receipts,source=SRC):
    source=Path(source).resolve(strict=True)
    expected=((1000001137,(2,3)),(1003242241,(5,7,11,13,29)),(1003806481,(17,19,23)))
    assert len(receipts)==3
    contexts=[]
    for (expected_q,expected_primes),record in zip(expected,receipts,strict=True):
        receipt=Path(record).resolve(strict=True)
        path=receipt.with_suffix('')/'pair.txt'
        text=receipt.read_text(encoding='ascii');lines=text.splitlines()
        terminal=re.fullmatch(r'EXPECTED_END_MARKER RESIDUE_SATURATION_COMPLETE q=(\d+) saturation_primes=([0-9,]+) seconds=[0-9.]+',lines[-1])
        assert terminal
        q=int(terminal.group(1));primes=tuple(map(int,terminal.group(2).split(',')))
        assert (q,primes)==(expected_q,expected_primes)
        assert 2<q<2**32 and all(q%d for d in range(2,isqrt(q)+1))
        assert q%12==1 and C1%q and D%q
        roots=ints(unique_line(lines,'SPLIT_ROOTS_CERTIFIED'),'roots')
        assert len(roots)==len(set(roots))==3
        assert all((r*r*r+A*r+C)%q==0 for r in roots)
        isos=[-(r+K)*pow(C1,-1,q)%q for r in roots]
        assert isos==ints(unique_line(lines,'RAW_ISO_CERTIFIED'),'isos')
        assert len(set(isos))==3 and all(sum(t*z**(3-j) for j,t in enumerate(F))%q==0 for z in isos)
        assert unique_line(lines,'ADAPTED_SHORT_WEIGHTS')=='ADAPTED_SHORT_WEIGHTS support [78455, 78455] raw_iso_semantics_preserves_sign'
        assert unique_line(lines,'RAW_FACTOR_RESIDUE_PRECHECK').endswith('zero_examples=[]')
        assert unique_line(lines,'SUPPORT_COUNTS')=='SUPPORT_COUNTS [78455, 78455] union=78455 nonzero_terms=156910'
        assert unique_line(lines,'SUPPORT_LF_SHA256')=='SUPPORT_LF_SHA256 '+ADAPTER_SHA
        assert sha(path)==ADAPTER_SHA
        contexts.append(dict(q=q,primes=primes,roots=roots,isos=isos,
            text=text,lines=lines,residues=[[1]*3,[1]*3]))
    expanded_hash=hashlib.sha256();gp_hash=hashlib.sha256();adapter_hash=hashlib.sha256()
    counts=[0,0];l1_bits=[0,0];negative_counts=[0,0];support=0
    with ZipFile(source/'input-data.zip') as archive:
        assert set(archive.namelist())=={'RelationInput.txt','v2minor.ids','inact64.ops'}
        with TextIOWrapper(archive.open('v2minor.ids'),encoding='ascii') as stream:
            assert stream.readline().split()==['K28ROWS1',str(M),str(N),str(N)]
            selected=list(map(int,stream))
        chosen=set(selected)
        assert selected==sorted(chosen) and len(chosen)==N
        additions=[];pivoted=set();columns=set()
        with TextIOWrapper(archive.open('inact64.ops'),encoding='ascii') as stream:
            assert stream.readline().split()==['K28INACTOPS1',str(M),str(N)]
            for line in stream:
                op,*args=line.split()
                if op=='+':
                    i,j,a=map(int,args)
                    assert i not in pivoted and j in chosen and j not in pivoted and i!=j and a
                    additions.append((i,j,a));continue
                if op=='p':
                    i,c=map(int,args);assert i in chosen and i not in pivoted;pivoted.add(i)
                else:
                    assert op=='s';c,=map(int,args)
                assert c not in columns and 0<=c<N;columns.add(c)
        assert len(columns)==N and len(chosen-pivoted)==9954
        seeds=sorted((chosen-pivoted)|set(sorted(set(range(M))-chosen)[:96]))
        weights=[(0,0)]*M
        with (source/'compact-source-pair.hex').open(encoding='ascii') as stream:
            for i in seeds:
                row,x,y=stream.readline().split()
                assert int(row)==i and all(re.fullmatch(r'-?[0-9a-f]+',s) for s in (x,y))
                weights[i]=int(x,16),int(y,16)
            assert not stream.read().strip()
        for i,j,a in reversed(additions):
            x,y=weights[i]
            if x or y:
                u,v=weights[j];weights[j]=u-a*x,v-a*y
        del additions
        with TextIOWrapper(archive.open('RelationInput.txt'),encoding='ascii') as stream:
            for i,line in enumerate(stream):
                a,b,numerator,denominator=map(int,line.strip()[1:-1].split(','))
                x,y=weights[i]
                if not(x or y):continue
                support+=1
                assert denominator>0 and numerator
                t=b*K-C1*a
                assert (-t**3-A*t*b*b+C*b**3)*denominator==numerator*C1**3,i
                expanded_hash.update(f'{i} {x:x} {y:x}\n'.encode('ascii'))
                gp_hash.update(f'[{i}, {a}, {b}, {numerator}, {denominator}, {x}, {y}]\n'.encode('ascii'))
                for k,w in enumerate((-y,-x)):
                    if not w:continue
                    adapter_hash.update(f'{k} {i} {w}\n'.encode('ascii'))
                    counts[k]+=1;l1_bits[k]+=abs(w).bit_length();negative_counts[k]+=w<0
                    for ctx in contexts:
                        q=ctx['q']
                        for j,iso in enumerate(ctx['isos']):
                            z=(a+b*iso)%q
                            assert z,(i,j)
                            ctx['residues'][k][j]=ctx['residues'][k][j]*pow(z,w%(q-1),q)%q
            assert i==M-1 and not stream.read().strip()
    assert support==78455 and counts==[78455,78455]
    assert l1_bits==[32438902,32444416] and negative_counts==[39284,39224]
    assert expanded_hash.hexdigest()==EXPANDED_SHA
    assert gp_hash.hexdigest()==GP_SHA
    assert adapter_hash.hexdigest()==ADAPTER_SHA
    assert sha(Path(public)/'expanded.hex')==EXPANDED_SHA
    raw_bytes=(Path(public)/'raw-unit-input.txt').read_bytes().replace(b'\r\n',b'\n')
    assert b'\r' not in raw_bytes and hashlib.sha256(raw_bytes).hexdigest()==GP_SHA
    print('COMPACT_SOURCE_EXPANSION_MATCH',EXPANDED_SHA,'support',support,flush=True)
    print('PUBLIC_GP_RAW_INPUT_MATCH',GP_SHA,'ADAPTED_STREAM_MATCH_ALL_THREE',ADAPTER_SHA,flush=True)
    assert (Path(public)/'04-finite-places.txt').read_text(encoding='ascii').splitlines()==[
        'SHORT_UNIT_ALL_FINITE_PLACES_VANISH support=78455 nonzero valuations=1433477 union=78361']
    base=contexts[0]
    old_x=[775408276,744545540,351397134]
    old_y=[608845992,501028031,585142568]
    assert base['residues'][0]==[pow(v,-1,base['q']) for v in old_y]
    assert base['residues'][1]==[pow(v,-1,base['q']) for v in old_x]
    print('ADAPTER_GROUP_IDENTITY candidate3=U2^-1 candidate4=U1^-1 determinant_absolute=1',flush=True)
    for ctx in contexts:
        q,lines,primes=ctx['q'],ctx['lines'],ctx['primes']
        u={3:ctx['residues'][0],4:ctx['residues'][1]}
        for candidate in (3,4):
            got=ints(unique_line(lines,f'UNIT_RESIDUES q={q} candidate={candidate} '),'values')
            assert got==u[candidate] and all(0<z<q for z in got) and prod(got)%q in (1,q-1)
        begins=re.findall(r'^P_BEGIN p=(\d+) quotient_exponent=(\d+)$',ctx['text'],re.MULTILINE)
        assert tuple(int(p) for p,_ in begins)==primes
        assert unique_line(lines,'WEIGHT_L1_BITS')==(
            'WEIGHT_L1_BITS [32438902, 32444416] max_abs_weight_bits=[421, 421] negative_counts=[39284, 39224]')
        for pt,expt in begins:
            p,exponent=int(pt),int(expt)
            assert all(p%d for d in range(2,isqrt(p)+1)) and q%p==1 and exponent==(q-1)//p
            reps=([(1,0),(0,1),(1,1)] if p==2 else [(1,0),(0,1),(1,1),(1,2)] if p==3 else
                  [(1,b) for b in range(p)]+[(0,1)])
            classes=set()
            for a in range(p):
                for b in range(p):
                    if a or b:classes.add(min((s*a%p,s*b%p) for s in range(1,p)))
            assert classes==set(reps) and len(classes)==p+1
            for a,b in reps:
                values=[pow(u[3][j],a,q)*pow(u[4][j],b,q)%q for j in range(3)]
                characters=[pow(z,exponent,q) for z in values]
                assert all(pow(chi,p,q)==1 for chi in characters)
                assert any(chi!=1 for chi in characters),(q,p,a,b)
                line=unique_line(lines,f'P_CHARACTER p={p} rep={a},{b} ')
                assert ints(line,'residues')==values and ints(line,'characters')==characters
                certificate=unique_line(lines,f'P_NONPOWER_CERT p={p} rep={a},{b} ')
                assert 'accepted=True' in certificate and 'reason=FINITE_FIELD_CHARACTER' in certificate
            assert unique_line(lines,f'P_SATURATION_OF_TWO_GENERATOR_SUBGROUP_MOD_TORSION p={p} ').endswith(f'certified=True projective_cases={p+1}/{p+1}')
            print('INDEPENDENT_CHARACTERS_OK',f'q={q}',f'p={p}',f'projective={p+1}/{p+1}',flush=True)
        assert pow(q-1,(q-1)//2,q)==1
    q=base['q']
    quadratic=[[int(pow(base['residues'][k][j],(q-1)//2,q)==q-1) for k in (0,1)] for j in range(3)]
    assert any((quadratic[i][0]*quadratic[j][1]-quadratic[i][1]*quadratic[j][0])%2 for i in range(3) for j in range(i+1,3))
    real_signs=[1 if x*(x*x+A)+C>0 else -1 if x*(x*x+A)+C<0 else 0 for x in [-10**28,-34*10**26,0,10**28]]
    assert real_signs==[-1,1,-1,1]
    all_primes=sorted(p for ctx in contexts for p in ctx['primes'])
    assert all_primes==[2,3,5,7,11,13,17,19,23,29]
    radical=prod(all_primes);assert radical==6469693230
    print('RANK_TWO_NEW_ADAPTED_PAIR quadratic_matrix='+str(quadratic)+' real_cubic=True',flush=True)
    print('TORSION_OK p=2:q_mod_4=1 odd_p:-u=(-v)^p',flush=True)
    print('CONSEQUENCE_SAME_RANK_TWO_SUBGROUP gcd(I,'+str(radical)+')=1',flush=True)
    print('NOT_FULL_SATURATION_NOT_EXACT_INDEX_NOT_REGULATOR_NOT_CLASS_NUMBER',flush=True)
    return radical
