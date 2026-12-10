#!/usr/bin/env python3
"""Read-only complete FLINT_REPLAY_V1 audit. No skipped/implicit replay fields.

python VerifyFlintCRT.py --replays /home/.../run
--campaign defaults to actual 1381 plan, may be UNC Linux source if explicitly supplied.
"""
import argparse,datetime,hashlib,json,math,os,pathlib,re,subprocess,sys

FIELDS={'p','det','rank','n','raw_rank','factor','factor_sha256','core_sha256','file_sha256',
        'core_bytes','A_sha256','rows_sha256','ops_sha256','source_sha256','detector_sha256','index','original_lane','utc'}
HEX64=re.compile(r'[0-9a-f]{64}\Z')
INT=re.compile(r'[0-9]+\Z')

def sha(p):
    h=hashlib.sha256()
    with pathlib.Path(p).open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()

def need(x,s):
    if not x:raise RuntimeError(s)

def integer(s,key):
    need(type(s) is str and INT.fullmatch(s) is not None,'bad integer '+key)
    return int(s)

def main():
    ar=argparse.ArgumentParser(description=__doc__)
    ar.add_argument('--replays',type=pathlib.Path,required=True)
    ar.add_argument('--campaign',type=pathlib.Path,default=pathlib.Path('/home/centauria/k28-index-compute/campaign-v2-row4-v1'))
    # H is a quotient upper bound source; no low-density theorem is inferred here.
    ar.add_argument('--p',action='append',type=int,help='restrict actual residue cache recheck, not complete final claim')
    ar.add_argument('--recompute',type=int,action='append',default=[],help='strict intended PRIVATE output root only; refuses live workdir and never overwrites raw campaign')
    ar.add_argument('--trace',action='store_true')
    # The robust read-only interface is --p; partial secondary-lane flag deferred.
    a=ar.parse_args()
    start=datetime.datetime.now(datetime.timezone.utc)
    root=a.replays
    need(root.is_dir(),'non-existing replay dir')
    cfgbytes=(a.campaign/'config.json').read_bytes()
    planbytes=(a.campaign/'plan.json').read_bytes()
    cfgsha=hashlib.sha256(cfgbytes).hexdigest()
    c=json.loads(cfgbytes);plan=json.loads(planbytes)
    need(c['version']=='K28CRT1','invalid campaign')
    need(plan['schema']=='K28CRTPLAN1' and plan['crt_config_sha256']==cfgsha,'plan config mismatch')
    need(c['m']==149155 and c['n']==92638,'wrong raw dimensions')
    need(cfgsha=='5f20b934eccea5fefc7b6552465079a7e444e3251c14427667388ca69381b7a4','unreviewed or changed campaign config identity')
    need(cfgbytes==(json.dumps(c,sort_keys=True,separators=(',',':'))+'\n').encode('ascii'),'noncanonical cfg')
    need(planbytes==(json.dumps(plan,sort_keys=True,separators=(',',':'))+'\n').encode('ascii'),'noncanonical plan')
    # For a copied private campaign directory use campaign-relative original sources,
    # preserving exact config identity. Snapshot path pinning is handled explicitly below.
    def source_path(value):
        path=pathlib.Path(value)
        if path.is_file():return path
        candidate=pathlib.Path(__file__).resolve().parent/value.lstrip('/')
        if candidate.is_file():return candidate
        return path
    pinned={
      'matrix':'64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45',
      'rows':'455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f',
      'ops':'08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d',
      'bound':'5687a49118eb64c27b96dc851a438a18a1590e8ac537bae884fc79910c106ac3'}
    need(set(pinned)<=set(c['files']),'missing raw input roles')
    for i,entry in enumerate(c['identity_files']):
        need(sha(source_path(entry['path']))==entry['sha256'],'unreviewed identity file '+str(i))
    need(sha(source_path(c['files']['engine']['path']))==c['files']['engine']['sha256'],'unreviewed primary engine')
    # This audit belongs to the actual run whose command hashes we reviewed.
    # A newly compiled FLINT run must use its own freshly reviewed launcher/pins,
    # not pretend to be this run by writing congruent text fields.
    expected_live={
      'crt_one.sh':'efc7fdfbd884f83b189a7c1a59eb988135292e08379eb261749f833359cdac29',
      'flint-lu':'35d2c01b5780479ccde72386d78a27d88e33591e9217a39a0f94fb1fedc4979d',
      'export-original':'4b7867c2554a630c2ce73aa027f710274b639cbd414f17d8ba3b74951bbdff01',
      'export_original.cpp':'9c3f1f606743e71ef48515b45ca592ae974e3ea062ed5a38bb7969adde72a07d',
      'crt_worker.py':'24d9b5768c4c0d5c6b64cd16fb2bfbf5ad9c0c5f70bcc4f519918eb292c22e63'}
    for name,want in expected_live.items():need(sha(root/name)==want,'frozen execution/printer identity '+name)
    for k,want in pinned.items():need(c['files'][k]['sha256']==want,'unexpected reviewed input identity '+k)
    for k,want in pinned.items():need(sha(source_path(c['files'][k]['path']))==want,'bad input SHA '+k)
    cert = None
    for w in plan['witnesses']:
        need(sha(source_path(w['path']))==w['sha256'],'bad original witness '+w['path'])
        if w['path'].endswith('.cert'):cert=source_path(w['path'])
    need(cert.name=='dixon-extra4-full.cert' and sha(cert)=='83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2','wrong saturation certificate')
    cc=cert.open('r',encoding='ascii');need(cc.readline().split()==['K28ROWORDER2','149155','92638','4','9954'],'wrong row cert');den=int(cc.readline(),16)
    need(cert.read_text().splitlines()[1].strip()==format(den,'x'),'denominator is not canonical')
    with source_path(c['files']['bound']['path']).open('r',encoding='ascii') as f:
        bounded=f.readline();mm=re.fullmatch(r'index_bound ([0-9a-f]+)\n',bounded);need(mm is not None,'bad H')
        H=int(mm.group(1),16)
    need(int(plan['quotient_bound_hex'],16)==H//den,'H/d relation mismatch')
    assert den>0
    allp=[p for la in plan['lanes'] for p in la['primes']]
    need(allp==sorted(allp,reverse=True),'not descending')
    need(len(allp)==len(set(allp))==1381==plan['primes'],'wrong count')
    from math import isqrt
    for p in allp:
        need(2**19<p<2**20 and p%2==1 and all(p%q for q in range(3,isqrt(p)+1,2)),'planned nonprime/20-bit scope')
        need(den%p!=0,'plan p divides row denominator')
    need(math.gcd(math.prod(allp),den)==1,'full plan shares factor with denominator')
    need(math.prod(allp).bit_length()==plan['product_bits'],'plan modulus bits mismatch')
    a_remap={p:i for i,p in enumerate(allp)}
    need(len(a_remap)==1381,'duplicate plan primes')
    chosen={int(p) for p in a.p} if a.p else set(allp)
    # Repeated --p is the only partial-success interface; default is full 1381.
    need(chosen <= set(allp),'--p must belong to the exact 1381 prime plan')
    rows=[]
    paths=sorted((root/'records').glob('[0-9][0-9][0-9][0-9][0-9][0-9][0-9].log'))
    seen=set()
    pending_primary=set()
    for path in paths:
        line=path.read_text('ascii')
        if not line.startswith('FLINT_REPLAY_V1\t'):
            print('EXPLICIT_NOT_ACCEPTED path='+str(path)+' status=non_receipt',flush=True)
            continue
        need(line.endswith('\n') and line.count('\n')==1,'line framing failure '+str(path))
        fields=line[:-1].split('\t')
        need(fields[0]=='FLINT_REPLAY_V1' and len(fields)==len(FIELDS)+1,'wrong count line '+str(path))
        rec={}
        for field in fields[1:]:
            need(field.count('=')==1,'malformed k=v field '+str(path))
            k,v=field.split('=')
            need(k in FIELDS and k not in rec,'duplicate/bad field')
            rec[k]=v
        need(set(rec)==FIELDS,'missing fields '+str(path))
        p=integer(rec['p'],'p')
        if p not in a_remap:need(False,'unplanned p '+str(p))
        if p not in chosen:continue
        need(path.name==f'{p:07d}.log','fname != p '+str(path))
        i=a_remap[p]
        need(integer(rec['index'],'index')==i and integer(rec['original_lane'],'lane')==i%8,'wrong lane scheme')
        for k in ['n','rank','det','raw_rank','factor','core_bytes']:
            integer(rec[k],k)
        need(rec['rank']=='9954','not actual core rank')
        need(rec['raw_rank']=='92638','not original 92638')
        # Accept only explicit core rank. Raw rank never substitutes for det core rank.
        need(rec['rank']=='9954' and rec['n']=='9954' and rec['raw_rank']=='92638','wrong core/raw rank')
        need(rec['core_sha256']==rec['file_sha256'] and HEX64.fullmatch(rec['core_sha256']),'core/link hash missing')
        for key,sourcekey in [('A_sha256','matrix'),('rows_sha256','rows'),('ops_sha256','ops')]:
            need(rec[key]==pinned[sourcekey],'unbound input hash '+key)
        for k in ['factor_sha256','source_sha256','detector_sha256']:
            need(HEX64.fullmatch(rec[k]),'missing source hash '+k)
        need(rec['core_bytes']==str(24+9954*9954*4),'wrong raw literal core file bytes')
        need(p not in seen,'duplicate p receipt');seen.add(p)
        if rec['core_bytes']==str(24+9954*9954*4):
            need(rec['source_sha256']==sha(root/'ExactBlockedDet.cpp'),'core exporter source mismatch or directory missing')
            need(rec['detector_sha256']==sha(root/'flint_lu.cpp'),'FLINT source mismatch')
            need((int(rec['factor'])==p-1) != (int(rec['factor'])==1),'factor must be exactly +/-1')
            # A hash of an observed output is not replacement for deterministic arithmetic;
            # exact LU and core rank are source-side defined by the frozen checked binary.
        need(int(rec['factor']) in (1,p-1),'outer sign wrong')
        need(0<=int(rec['det'])<p,'det range')
        expected_path=next(a.campaign/la['dir']/f'records'/f'{p:07d}.json' for la in plan['lanes'] if p in la['primes'])
        if not expected_path.is_file():
            # Only an incomplete total audit may separate present/pending primary records.
            pending_primary.add(p)
            continue
        eraw=expected_path.read_bytes();old=json.loads(eraw)
        need(old=={'config_sha256':cfgsha,'det_mod_p':int(rec['det']),'p':p},'fresh/original mismatch '+str(p))
        need(eraw==(json.dumps(old,sort_keys=True,separators=(',',':'))+'\n').encode('ascii'),'unacceptable original JSON')
        r=int(rec['det']);q=r*pow(den,-1,p)%p
        need(den*q%p==r,'denominator orientation fail')
        rec['q']=q
        rows.append((p,r,q,path,rec))
    selected=[r for r in rows if r[0] in chosen]
    need(not pending_primary or not a.p,'only incomplete full audit permits primary pending')
    for p in sorted(pending_primary):print(f'PRIMARY_PENDING p={p} comparison=NOT_RUN',flush=True)
    if a.p:need({r[0] for r in selected}==chosen,'explicit --p missing requested receipts')
    else:need(all(p in chosen or p in seen for p in allp),'forgotten full-plan replay: every p must be accepted or explicitly false/failure')
    complete=len(rows)==len(allp)==1381
    if complete:
        x=0;mod=1
        for p in allp:
            rr=next(z for z in rows if z[0]==p)
            q=rr[2];lift=(q-x)*pow(mod,-1,p)%p;x+=mod*lift;mod*=p
        assert mod.bit_length()==plan['product_bits']
        assert mod>2*(H//den)
        q=x-mod if 2*x>mod else x
        assert abs(q)<=H//den
        for p,r,qmod,_,_ in rows:
            need(x%p==qmod and den*x%p==r,'CRT mismatch '+str(p))
        text=['INDEPENDENT_FLINT_CRT_COMPLETE all_replays=1381 no_skip=true original_comparison=PASS',
              f'product_bits={mod.bit_length()} H_bits={H.bit_length()} den_bits={den.bit_length()} q_bits={abs(q).bit_length()}',
              f'q_hex={q:x}',f'd_times_q_hex={den*q:x}',f'q_mod_4={q%4}',f'upper_bound_H_bits={H.bit_length()}',
              'scope=selected_minor_quotient_upper_bound not_an_unqualified_global_order_claim lower_bound_not_computed_by_this_script=True',
              'source_remains_read_only=yes']
        print('\n'.join(text))
    else:
        print(f'INCOMPLETE count={len(rows)}/1381 requested={len(chosen)} missing={len(absent:=chosen-seen)}')
        print('NO_PRIOR_QUOTIENT_RECONSTRUCTION_CLAIM')
    need(not a.recompute,'--recompute is under explicit fresh-dir isolation design and not enabled; never run through live workdir')
    if a.recompute:
        for p in a.recompute:
            need(p in a_remap,'not planned p')
            row=next((z for z in rows if z[0]==p),None);need(row is not None,'cannot compare missing')
            w=root/'work'/f'{a_remap[p]}-{p}'
            if w.exists():raise RuntimeError('nonempty recomputation dir')
            w.mkdir(parents=True)
            A=str(source_path(c['files']['matrix']['path']));rowsP=str(source_path(c['files']['rows']['path']));ops=str(source_path(c['files']['ops']['path']))
            env=dict(os.environ,LC_ALL='C',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',OPENBLAS_DEFAULT_NUM_THREADS='1',
              LD_LIBRARY_PATH='/home/centauria/k28-index-compute/openblas-local/sdk/usr/lib/x86_64-linux-gnu/openblas-pthread:/home/centauria/k28-index-compute/openblas-local/sdk/usr/lib/x86_64-linux-gnu')
            cmd=[str(root/'export-original'),A,str(p),rowsP,ops,str(w),'128','192']
            subprocess.run(['/usr/bin/time','-v']+cmd,env=env,check=True)
            core=w/f'campaign-core-{p}.bin'
            actual=sha(core);factual=sha(core.with_name(core.name+'.factor'))
            need(actual==row[4]['core_sha256'],'recomputed core mismatch')
            need(factual==row[4]['factor_sha256'],'recomputed factor mismatch')
            d=subprocess.check_output([str(root/'flint-lu'),'--core',str(core),str(p),'1','original'],text=True)
            need(f'det={row[1]} rank=9954' in d,'recomputed determinant mismatch')
            print('RECOMPUTE_OK p='+str(p)+' '+d.strip())
    need(not pending_primary or (not a.p and not complete),'only incomplete full audit permits primary receipts pending independent campaign')
    for p in sorted(pending_primary):print(f'PRIMARY_RECEIPT_PENDING p={p} comparison=NOT_RUN no_skip=true')
    if not complete and not a.p:
        print('INCOMPLETE_FULL_AUDIT_NO_CLAIM secondary='+str(len(rows))+' primary_comparison_pending='+str(len(pending_primary)))
        return 1
    missing=[p for p in chosen if p not in seen]
    for p in allp if not a.p else []:
        recorded=root/'records'/f'{p:07d}.log'
        if not recorded.is_file():print(f'EXPLICIT_MISSING p={p} no_skip=true')
        elif not recorded.read_text('ascii').startswith('FLINT_REPLAY_V1\t'):print(f'UNACCEPTED_RECORD p={p} no_skip=true')
    print(f'FLINT_AUDIT_EXIT_OK count={len(rows)} complete={complete} requested={len(chosen)} selected_independent_matches=YES')
    return 0 if complete or a.p else 1

if __name__=='__main__':
    try:raise SystemExit(main())
    except Exception as e:
        print('FLINT_AUDIT_FAILED '+repr(e),file=sys.stderr)
        if '--trace' in sys.argv:raise
        raise SystemExit(1)
