#!/usr/bin/env python3
"""Small exact integer sanity tests of selected-to-core labels and determinant sign.
The reference computes Bareiss determinants and tracks all original row labels
independently from the public C++ engine; each native C++ command is really run.
"""
import argparse, json, pathlib, random, subprocess

def det_dense(a):
    """Fraction-free Bareiss, with the updated previous diagonal as denominator."""
    a=[r[:] for r in a]; sign=1
    for k in range(len(a)-1):
        r=next((r for r in range(k,len(a)) if a[r][k]),None)
        if r is None: return 0
        if r!=k: a[r],a[k]=a[k],a[r]; sign=-sign
        previous=a[k-1][k-1] if k else 1
        pivot=a[k][k]
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                t=pivot*a[i][j]-a[i][k]*a[k][j]
                assert previous and t%previous==0
                a[i][j]=t//previous
            a[i][k]=0
    return sign*a[-1][-1] if a else 1

def permutation_parity(p):
    seen=set(); odd=False
    for i in range(len(p)):
        if i in seen: continue
        j=i
        while j not in seen:
            seen.add(j); j=p[j]
            if j!=i: odd=not odd
    return -1 if odd else 1

def sparse_records(a):
    def entries(r): return [v for j,x in enumerate(r) if x!=0 for v in (j,x)]
    return [sum(x!=0 for x in a)]+entries(a)

def write_matrix(path,a):
    with open(path,'w') as f:
        f.write(f'{len(a)} {len(a)}\n')
        for row in a: f.write(' '.join(map(str,sparse_records(row)))+'\n')

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--compiler',required=True); ap.add_argument('--output-dir',required=True)
    args=ap.parse_args(); out=pathlib.Path(args.output_dir).resolve(); out.mkdir(parents=True,exist_ok=False)
    exe=out/'unit-bridge.exe'
    compiler=subprocess.run([args.compiler,'-O2','-std=c++17','-Wall','-Wextra',str(pathlib.Path(__file__).with_name('unit_bridge.cpp')),'-o',str(exe)])
    assert compiler.returncode==0
    rng=random.Random(281861); checked=[]
    for case in range(100):
        n=4+case%7
        b=[[int(i==j) for j in range(n)] for i in range(n)]
        # Random exact unimodular operations guarantee nonsingularity, including -1 pivots.
        for _ in range(10*n):
            i,j=rng.randrange(n),rng.randrange(n)
            if i==j: continue
            f=rng.choice([-2,-1,1,2])
            b[i]=[b[i][k]+f*b[j][k] for k in range(n)]
            if rng.randrange(5)==0: b[i]=[-x for x in b[i]]
        a=[r[:] for r in b]
        active_rows=set(range(n))
        active_columns=set(range(n)); trace=[]; cof=0
        while len(active_rows)>4:
            piv=[(i,c) for i in active_rows for c in active_columns if abs(a[i][c])==1]
            if not piv: break
            r,c=rng.choice(piv)
            row_labels=sorted(active_rows); column_labels=sorted(active_columns)
            rank=row_labels.index(r)
            cof ^= (rank+column_labels.index(c))&1; cof ^= a[r][c]<0
            x=a[r][c]
            for i in active_rows:
                if i!=r and a[i][c]:
                    f=a[i][c]*x
                    for j in column_labels: a[i][j]-=f*a[r][j]
            active_rows.remove(r); active_columns.remove(c); trace.append((r,c))
        if len(active_rows)!=4: continue
        rows=sorted(active_rows); cols=sorted(active_columns)
        core=[[a[i][c] for c in cols] for i in rows]
        db,dc=det_dense(b),det_dense(core)
        if not dc or db not in (-dc,dc):
            (out/'reference-failure.json').write_text(json.dumps({'case':case,'n':n,'B':b,'core':core,'trace':trace,'detB':db,'detCore':dc,'active_rows':rows,'active_columns':cols},indent=2))
            raise AssertionError(('reference determinant mismatch',case,db,dc))
        # Physical rows are unchanged: the last active-label permutation is identity.
        deleted=set(range(n))-active_rows
        output=[i-sum(j<i for j in deleted) for i in rows]
        assert output==list(range(len(output))), (case, rows, trace, output)
        assert db==((-1)**cof)*permutation_parity(output)*dc
        # All assertions above are reference assertions; now run the native replay too.
        write_matrix(out/'sample.sparse',b)
        with open(out/'sample.ops','w') as f:
            f.write(f'K28UNIT1 {n} {n}\n'); f.writelines(f'{r} {c}\n' for r,c in trace)
        p=subprocess.run([str(exe),str(out/'sample.sparse'),str(out/'sample.ops'),str(out/'sample.core.sparse'),str(out/'sample.core.map'),str(out/'sample.index')],stdout=subprocess.DEVNULL)
        assert p.returncode==0
        with open(out/'sample.core.sparse') as f:
            assert f.readline().split()==[str(4),str(4)]
            expected=[str(v) for row in core for v in sparse_records(row)]
            assert f.read().split()==expected
        lines=(out/'sample.index').read_text().splitlines()
        assert lines[0]=='K28SELECTEDCORE1 4 4'
        assert lines[1]=='original_selected_row_ids'+''.join(' '+str(i) for i in rows)
        assert lines[2]=='original_retained_column_ids'+''.join(' '+str(c) for c in cols)
        assert f'selected_to_core_det_sign {db//dc}' in lines
        checked.append({'case':case,'n':n,'pivots':len(trace),'relative_sign':db//dc})
        for suffix in ['sparse','ops','core.sparse','core.map','index']:
            source=out/f'sample.{suffix}'; target=out/f'sample-{case}.{suffix}'
            assert source.is_file() and not target.exists() and source.parent==out and target.parent==out
            source.rename(target)
        if len(checked)>=25: break
    assert len(checked)>=10
    (out/'samples.json').write_text(json.dumps(checked,indent=2))
    print('EXACT_SIGN_TEST_NATIVE_EXECUTION_OK',len(checked),'actual C++ replays checked')
if __name__=='__main__': main()
