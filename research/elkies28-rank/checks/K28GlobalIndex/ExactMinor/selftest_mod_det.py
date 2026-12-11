#!/usr/bin/env python3
"""Genuine small DLL execution and independent integer-reference check."""
import argparse, json, os, pathlib, subprocess, sys
sys.dont_write_bytecode=True
from selftest_sign import det_dense

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--checker',required=True)
    ap.add_argument('--sign-samples',required=True)
    ap.add_argument('--output-dir',required=True)
    ap.add_argument('--prime',type=int,default=4194319)
    args=ap.parse_args(); src=pathlib.Path(args.sign_samples).resolve()
    out=pathlib.Path(args.output_dir).resolve(); out.mkdir(exist_ok=False)
    checkpoints=json.loads((src/'samples.json').read_text())
    chosen=[x for x in checkpoints if x['pivots']>0]
    results=[]
    for case in chosen:
        tag=case['case']; core=src/f'sample-{tag}.core.sparse'
        with core.open() as f:
            nr,nc=map(int,f.readline().split()); assert nr==nc
            a=[]
            for i in range(nr):
                t=list(map(int,f.readline().split())); assert 0<=t[0]<=nc and len(t)==1+2*t[0]
                r=[0]*nc
                for j in range(t[0]):
                    col,x=t[1+2*j:3+2*j]; assert 0<=col<nc and x and a is not None
                    if j: assert t[1+2*(j-1)]<col
                    r[col]=x
                a.append(r)
            assert f.read().strip()==''
        lines=(src/f'sample-{tag}.index').read_text().splitlines()
        original_sign=int(next(x.split()[1] for x in lines if x.startswith('selected_to_core_det_sign ')))
        assert original_sign==case['relative_sign']
        with (src/f'sample-{tag}.core.map').open() as f:
            assert list(map(int,f.readline().split()))==[nr,nc]
            rows=[int(f.readline()) for _ in range(nr)]
            columns=[int(f.readline()) for _ in range(nc)]
            assert not f.read().strip()
        assert rows==[int(x) for x in lines[1].split()[1:]]
        assert columns==[int(x) for x in lines[2].split()[1:]]
        receipt=out/f'sample-{tag}.receipt'
        env=os.environ.copy(); env['PATH']=str(pathlib.Path(args.checker).resolve().parent)+';'+env['PATH']
        env.update(OPENBLAS_NUM_THREADS='2',OMP_NUM_THREADS='2')
        command=[str(pathlib.Path(args.checker).resolve()),str(core),str(src/f'sample-{tag}.core.map'),
                 str(src/f'sample-{tag}.index'),str(args.prime),'2',str(original_sign),str(receipt),'classical']
        p=subprocess.run(command,env=env)
        expected=det_dense(a)
        record={'case':tag,'argv':command,'returncode':p.returncode}
        assert p.returncode==(0 if expected else 3), (tag, p.returncode, expected, 'process mismatch')
        fields={}
        with receipt.open() as f:
            assert f.readline().strip()=='K28_SELECTED_MODDET1'
            for line in f:
                k,v=line.split(' ',1); fields[k]=v.strip()
        assert fields['flint_version']=='3.6.0' and fields['flint_threads']=='2'
        assert int(fields['core_det_mod_prime'])==expected%args.prime
        assert int(fields['independent_lu_det_mod_prime'])==expected%args.prime
        assert int(fields['selected_det_mod_prime'])==(original_sign*expected)%args.prime
        expected_status='exact_modular_nonzero_candidate_only_no_integer_determinant' if expected else 'exact_modular_zero_unusable_for_quotient_branch'
        assert fields['STATUS']==expected_status
        record.update(core_integer_determinant=expected,receipt_fields=fields)
        results.append(record)
    # A real zero determinant must be distinguished from a usable nonzero modular receipt.
    zero=out/'singular'
    zero.mkdir()
    (zero/'core.sparse').write_text('4 4\n0\n1 1 1\n1 2 1\n1 3 1\n',encoding='ascii')
    (zero/'core.map').write_text('4 4\n0\n1\n2\n3\n0\n1\n2\n3\n',encoding='ascii')
    (zero/'index').write_text('K28SELECTEDCORE1 4 4\noriginal_selected_row_ids 0 1 2 3\n'
        'original_retained_column_ids 0 1 2 3\npivots 0\nrow_additions 0\n'
        'physical_row_permutation identity_after_pivot_row_deletion\noutput_column_order ascending_original_column_labels\n'
        'pivot_unit_sign 1\nactive_label_cofactor_sign 1\ncore_output_row_permutation_sign 1\n'
        'selected_to_core_det_sign 1\nRELATION det_selected = (1) * det_core\n',encoding='ascii')
    receipt=zero/'receipt'
    command=[str(pathlib.Path(args.checker).resolve()),str(zero/'core.sparse'),str(zero/'core.map'),
             str(zero/'index'),str(args.prime),'2','1',str(receipt),'classical']
    env=os.environ.copy();env['PATH']=str(pathlib.Path(args.checker).resolve().parent)+';'+env['PATH']
    env.update(OPENBLAS_NUM_THREADS='2',OMP_NUM_THREADS='2')
    p=subprocess.run(command,env=env)
    assert p.returncode==3,('zero fixture did not return the specified unusable-receipt code',p.returncode)
    fields={}
    with receipt.open() as f:
        assert f.readline().strip()=='K28_SELECTED_MODDET1'
        for line in f:
            k,v=line.split(' ',1);fields[k]=v.strip()
    assert fields['rank_mod_prime']=='3' and fields['core_det_mod_prime']=='0'
    assert fields['independent_lu_det_mod_prime']=='0' and fields['selected_det_mod_prime']=='0'
    assert fields['STATUS']=='exact_modular_zero_unusable_for_quotient_branch'
    (out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
    print('FLINT_SELECTED_MODDET_ZERO_RECEIPT_REJECTED rank=3 det=0 returncode=3')
    print('FLINT_SELECTED_MODDET_SMALL_REFERENCES_OK',len(results),'actual DLL runs;',
          'nonzero=',sum(x['core_integer_determinant']!=0 for x in results),
          'zero=',sum(x['core_integer_determinant']==0 for x in results))
    assert sum(x['core_integer_determinant']!=0 for x in results)>=1
    # Any genuinely zero core is checked against RC 3 and the nonzero-only
    # status too. Do not invent a zero datum just to exercise that branch.

if __name__=='__main__': main()
