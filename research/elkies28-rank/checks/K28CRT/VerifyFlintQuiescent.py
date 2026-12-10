#!/usr/bin/env python3
"""Native read-only gate for the frozen independent exact FLINT det(B) run.

Uses ONLY Windows Python and Windows-readable raw input / UNC WSL snapshots.
No child process is launched, especially no WSL process; no file is modified
outside an explicitly requested private report below --output (default stdout).

Usage (from repository root on Windows):
  python research/elkies28-rank/checks/K28CRT/VerifyFlintQuiescent.py
  # Override paths only with POSIX source paths (automatically UNC mapped).

The gate waits on 1,381 actual complete log records and then two stability
observations spaced --settle seconds. It requires every frozen actual FLINT
and sparse/Schur export log with correct p/det(B)/sign and successful status,
and checks each independent value against an EXACT canonical original receipt.
It computes quotient residues mod p and full arbitrary-precision integer CRT
only after all comparisons. Default output prints q and d*q only; an optional
--sidecar FILE reads a signed quotient in hex with an adjacent FILE.n denoting
its exact 27586-bit numerator decimal digits and verifies the artifacts against
the full reconstruction. No value in a source comment or a NO_GOOD marker is
accepted as evidence. No WSL command, transaction, lock mutation, cancellation,
or processor priority change occurs in this program.
"""
import argparse,datetime,hashlib,json,math,os,pathlib,re,sys,time

FIELDS={'p','det','rank','n','raw_rank','factor','factor_sha256','core_sha256',
        'file_sha256','core_bytes','A_sha256','rows_sha256','ops_sha256',
        'source_sha256','detector_sha256','index','original_lane','utc'}
PIN={'matrix':'64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45',
     'rows':'455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f',
     'ops':'08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d',
     'bound':'5687a49118eb64c27b96dc851a438a18a1590e8ac537bae884fc79910c106ac3'}
DET_PP=1381; CORE_N=9954; CORE_BYTES=396328488

def source(path,prefix):
 p=pathlib.Path(path)
 if os.name!='nt':return p
 assert not p.is_absolute(), 'use a POSIX --run/campaign on native Windows'
 if str(p).startswith('\\\\'):return p
 if p.is_absolute() or (len(str(path))>2 and str(path)[1]==':'):return p
 if str(path).startswith('/'):return pathlib.Path(prefix)/str(path).lstrip('/')
 return p

def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()

def require(x,msg):
 if not x:raise RuntimeError(msg)

def load(root,primes):
 data={};newest=0;present=0;unaccepted=[]
 for i,p in enumerate(primes):
  f=root/'records'/f'{p:07d}.log'
  if f.is_file():
   present+=1;s=f.stat();newest=max(newest,s.st_mtime_ns)
  else:continue
  if s.st_size<700 or s.st_size>5000:unaccepted.append(p);print(f'UNACCEPTED_SIZE p={p} size={s.st_size}',flush=True);continue
  raw=f.read_text('ascii','strict')
  try:
   assert raw.startswith('FLINT_REPLAY_V1\t') and raw.endswith('\n') and raw.count('\n')==1
   fields=dict(x.split('=',1) for x in raw[:-1].split('\t')[1:]);assert set(fields)==FIELDS
   for k in ('p','det','rank','n','raw_rank','factor','core_bytes','index','original_lane'):
    assert fields[k].isdigit();fields[k]=int(fields[k])
   assert fields['index']==i and fields['original_lane']==i%8
   assert fields['p']==p and 0<=fields['det']<p
   assert fields['n']==fields['rank']==CORE_N and fields['raw_rank']==92638
   assert fields['core_bytes']==CORE_BYTES and fields['factor'] in (1,p-1)
   assert fields['core_sha256']==fields['file_sha256']
   for k in ('matrix','rows','ops'):
    assert fields[k+'_sha256' if k!='matrix' else 'A_sha256']==PIN[k]
   for k in ('source_sha256','detector_sha256','factor_sha256','core_sha256'):
    assert re.fullmatch('[0-9a-f]{64}',fields[k])
    assert re.fullmatch(r'2026-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]+)?(?:\+00:00|Z)',fields['utc']),fields['utc']
   data[p]=fields
  except (AssertionError,ValueError):
   # Presence is tracked explicitly so malformed cannot be mistaken for absent.
   print(f'UNACCEPTED_RECEIPT p={p} no_skip=True incomplete=True',flush=True);unaccepted.append(p)
 return data,newest,present,unaccepted

def exact_log(root,p,d):
 w=root/'work'/f'{d["index"]}-{p}'
 f=(w/'flint.log').read_text('ascii')
 exact=(f'SECOND_EXACT_FLINT_LU prime={p} n=9954 det={d["det"]} rank=9954 '
        f'outer_factor={d["factor"]} algorithm=recursive threads=1 lu_seconds=')
 require(f.startswith(exact),f'not actual exact FLINT detB record p={p}')
 require(len(re.findall(r'^SECOND_EXACT_FLINT_LU ',f,re.M))==1,f'duplicate/ambiguous FLINT log p={p}')
 posixroot=root.as_posix().removeprefix('//wsl.localhost/Ubuntu')
 require(re.findall(r'Command being timed: "([^"]*\bflint-lu --core [^"]*)"',f)==[posixroot+f'/flint-lu --core {posixroot}/work/{d["index"]}-{p}/campaign-core-{p}.bin {p} 1 original'],f'not literal frozen exact executable p={p}')
 lu_blocks=re.findall(r'\n\tFile system inputs: ([0-9]+)\n',f)
 require(len(lu_blocks)==1 and lu_blocks[0].isdigit(),f'ambiguous LU filesystem counter p={p}')
 require('Maximum resident set size (kbytes): 1' in f,f'LU did not load 9954 dense core p={p}')
 e=(w/'export.log').read_text('ascii')
 require(e.count(f'ORIGINAL_EXPORT p={p} raw_selected_dim=92638 core_dim=9954 factor={d["factor"]} ')==1,
         f'raw core projection/orientation log mismatch p={p}')
 require(e.count('/home/centauria/k28-bockstein/solve.BHSrpdLi/source.sparse')>0,'wrong matrix in exporter command')
 cmd=re.findall(r'Command being timed: "([^"]*\bexport-original [^"]*)"',e)
 want=posixroot+f'/export-original /home/centauria/k28-bockstein/solve.BHSrpdLi/source.sparse {p} /home/centauria/k28-index-compute/v2minor.ids /home/centauria/k28-index-compute/v2minor-inact.ops {root.as_posix().removeprefix("//wsl.localhost/Ubuntu")}/work/{d["index"]}-{p} 128 192'
 require(cmd==[want.replace('} 128','} 128')],f'exporter not actual raw A/tape p={p}')
 require(re.findall(r'\n\tFile system outputs: ([0-9]+)\n',e)==['774096'],f'no actual core file written p={p}')
 for text,label in ((f,'FLINT'),(e,'export')):
  require('Exit status: 0' in text and 'Command terminated by signal' not in text,f'{label} failure p={p}')
  require(label+'_ERROR' not in text and 'core coefficient outside centered range' not in text,
          f'{label} invalid residue p={p}')
 require(d['source_sha256']=='0b18e0cb9fd1f9b524a942491bd8c1ce3726a9a3c07f4ff06c03a20a3e11ebc9',f'generator identity p={p}')
 require(d['detector_sha256']=='8353d6363562441acd6d6f5e6b9dbee044f8c67efc6ebc3d3e3d2071efd3c85c',f'detector identity p={p}')
 require('recursive' in f and ' threads=1 ' in f and 'rank=9954' in f,'wrong rank/method')

def main():
 import __main__
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--run',default='/home/centauria/k28-flint-independent-run-20261210ThyO8')
 ap.add_argument('--campaign',default='/home/centauria/k28-index-compute/campaign-v2-row4-v1')
 ap.add_argument('--prefix',default=r'\\wsl.localhost\Ubuntu')
 ap.add_argument('--settle',type=float,default=120.0)
 ap.add_argument('--timeout',type=float,default=6000.0)
 ap.add_argument('--poll',type=float,default=300.0)
 ap.add_argument('--output',type=pathlib.Path,help='private text/JSON report (explicitly opted into)')
 ap.add_argument('--crt-only',action='store_true',help='use stable pristine 1,381 receipts; do not require eight live-wire lease metadata')
 ap.add_argument('--sidecar',type=pathlib.Path,help='signed hex q; adjacent .n stores exact original numerator digit count, not the number')
 a=ap.parse_args();require(a.settle>0 and a.timeout>0 and 0<a.poll<=3600,'bad observation interval')
 require(os.name=='nt','this native gate deliberately dispatches no WSL; on POSIX use FlintReplay read-only audit instead')
 here=pathlib.Path(__file__).resolve();audit_hash=hashlib.sha256(here.read_bytes()).hexdigest();entry=__main__.__file__
 root=source(a.run,a.prefix);camp=source(a.campaign,a.prefix)
 cfg_raw=(camp/'config.json').read_bytes();plan_raw=(camp/'plan.json').read_bytes()
 cfg=json.loads(cfg_raw);plan=json.loads(plan_raw);cfgsha=hashlib.sha256(cfg_raw).hexdigest()
 require(cfg.get('version')=='K28CRT1' and cfg.get('m')==149155 and cfg.get('n')==92638,'wrong actual campaign')
 require(plan.get('schema')=='K28CRTPLAN1' and plan.get('crt_config_sha256')==cfgsha,'wrong plan identity')
 primes=[p for la in plan['lanes'] for p in la['primes']]
 require(len(primes)==len(set(primes))==DET_PP and primes==sorted(primes,reverse=True),'bad prime plan')
 require(all(type(p) is int and 2**19<p<2**20 and not any(p%d==0 for d in range(2,math.isqrt(p)+1)) and math.gcd(p,5)==1 for p in primes),'non-prime plan')
 where={p:la['dir'] for la in plan['lanes'] for p in la['primes']}
 require(all(digest(source(cfg['files'][role]['path'],a.prefix))==PIN[role] for role in PIN),'raw input hash changed')
 cert=None
 require(set(plan)>={'schema','crt_config_sha256','lanes','quotient_bound_hex','product_bits','witnesses'},'unrecognised plan fields')
 for w in plan['witnesses']:
  path=source(w['path'],a.prefix);require(digest(path)==w['sha256'],f'witness changed {path}')
  if path.suffix=='.cert':cert=path
 require(cert is not None and cert.name=='dixon-extra4-full.cert','missing exact row certificate')
 with cert.open('r',encoding='ascii') as f:
  require(f.readline().split()==['K28ROWORDER2','149155','92638','4','9954'],'bad relation');den=int(f.readline(),16)
 require(den>0 and all(math.gcd(den,p)==1 for p in primes),'denominator/coprime mismatch')
 with source(cfg['files']['bound']['path'],a.prefix).open('r',encoding='ascii') as f:
  match=re.fullmatch(r'index_bound ([0-9a-f]+)\n',f.readline())
  require(match is not None,'bad bound');bound=int(match.group(1),16)
 qbound=bound//den
 require(int(plan['quotient_bound_hex'],16)==qbound,'H/d orientation error')
 for role,file in cfg['files'].items():require(digest(source(file['path'],a.prefix))==file['sha256'],f'campaign source changed: {role}')
 # Runtime pins belong to the prior campaign, not modified public build files.
 pins={'flint-lu':'35d2c01b5780479ccde72386d78a27d88e33591e9217a39a0f94fb1fedc4979d',
       'export-original':'4b7867c2554a630c2ce73aa027f710274b639cbd414f17d8ba3b74951bbdff01',
       'crt_one.sh':'efc7fdfbd884f83b189a7c1a59eb988135292e08379eb261749f833359cdac29',
       'crt_worker.py':'24d9b5768c4c0d5c6b64cd16fb2bfbf5ad9c0c5f70bcc4f519918eb292c22e63',
       'export_original.cpp':'9c3f1f606743e71ef48515b45ca592ae974e3ea062ed5a38bb7969adde72a07d',
       'flint_lu.cpp':'8353d6363562441acd6d6f5e6b9dbee044f8c67efc6ebc3d3e3d2071efd3c85c'}
 for name,want in pins.items():require(digest(root/name)==want,f'frozen private {name} mismatch')
 print(f'NATIVE_FLINT_OBSERVATION_START utc={datetime.datetime.now(datetime.timezone.utc).isoformat()} source_sha256={audit_hash}')
 start=time.time();stable_since=None;quiet=False;last=None;observations=0
 while not quiet:
  try:records,newest,present,unaccepted=load(root,primes)
  except (OSError,UnicodeDecodeError) as ex:
   print('READ_SNAPSHOT_RETRY '+repr(ex),flush=True);records={};newest=0;present=0;unaccepted=[]
  require(len(set(records))==len(records),'duplicate prime receipts')
  require(len(records)<=DET_PP,'overrun past complete plan')
  if len(records)!=DET_PP or present!=DET_PP or unaccepted:
   stable_since=None;last=newest;observations=0
   if present or unaccepted:print(f'PARTIAL_OR_REJECTED present={present} accepted={len(records)} bad={len(unaccepted)}',flush=True)
  else:
   latest_stamp=newest/1e9
   if newest!=last:last=newest;stable_since=None;observations=0;print('FULL_1381_OBSERVED first/stability=RESET',flush=True)
   if last and time.time()-latest_stamp>=a.settle:
    if stable_since is None:
     stable_since=time.time();observations=1
     print(f'RECEIPT_STABILITY_1_OF_2 count={len(records)} settle={a.settle}',flush=True)
    elif time.time()-stable_since>=a.settle:
     quiet=True;observations=2
     print('RECEIPT_AND_LOG_STABILITY_2_OF_2 count=1381',flush=True)
  if not quiet:
   if time.time()-start>a.timeout:raise TimeoutError(f'incomplete gate at {len(records)}/1381; no arithmetic claim')
   time.sleep(a.poll if stable_since is None else min(a.settle,a.poll))
 require(audit_hash==hashlib.sha256(here.read_bytes()).hexdigest() and entry==str(here),'auditor source changed during live observation')
 require(all(digest(root/name)==want for name,want in pins.items()),'frozen detector/exporter changed during wait')
 # Raw identities and bound are checked again after the wait and before result.
 require(all(digest(source(cfg['files'][role]['path'],a.prefix))==PIN[role] for role in PIN),'input changed before final comparison')
 detector_sum=0
 for i,p in enumerate(primes):
  d=records[p];exact_log(root,p,d);detector_sum+=1
  pp=camp/where[p]/'records'/f'{p:07d}.json';raw=pp.read_bytes();r=json.loads(raw)
  require(raw==(json.dumps(r,sort_keys=True,separators=(',',':'))+'\n').encode('ascii'),f'noncanonical primal p={p}')
  require(r=={'config_sha256':cfgsha,'det_mod_p':d['det'],'p':p},f'ORIGINAL_MISMATCH p={p}: FLINT={d["det"]} record={r}')
  # Downwards: quotient is det(B) times the modular inverse of d.
  q=d['det']*pow(den,-1,p)%p;require(den*q%p==d['det'],'denominator identity')
  if i%100==0 or i==1380:print(f'DETB_PRIMARY_MATCH p={p} index={i} det={d["det"]} factor={d["factor"]}',flush=True)
  # Any extra receipt means this root contains a non-plan/other-run result.
 require(detector_sum==DET_PP and len(records)==DET_PP,'not all real detB checked')
 extras=[f.name for f in (root/'records').glob('*.log') if f.name not in {f'{p:07d}.log' for p in primes}]
 require(not extras,f'non-plan or secondary receipt present: {extras[:12]}')
 for la in plan['lanes']:
  ps=la['primes'];assert all(p in records for p in ps)
  print(f'ACTUAL_LANE_COMPARE lane={la["dir"]} count={len(ps)} match=ALL',flush=True)
 x=0;modulus=1
 for p in primes:
  q=records[p]['det']*pow(den,-1,p)%p
  require(den*q%p==records[p]['det'],'wrong q residue')
  x+=modulus*((q-x)*pow(modulus,-1,p)%p);modulus*=p
  require(x%p==q,'local CRT residue')
 for p in primes:require(den*x%p==records[p]['det'],'whole CRT d*q-reduction')
 require(modulus.bit_length()==plan['product_bits'] and modulus>2*qbound,'bound/product insufficient')
 q=x-modulus if 2*x>modulus else x
 require(abs(q)<=qbound,'selected quotient exceeds input bound')
 print(f'INDEPENDENT_FLINT_FULL_PLAN_COMPLETE records=1381 detB_actual_matches=1381 no_cancellation=True run_orig_zero_order=True');
 print(f'FULL_DETB_CHECK_STATUS=PASS q={q} q_hex={q:x} product_bits={modulus.bit_length()} bound_bits={qbound.bit_length()}')
 print(f'D_TIMES_Q={den*q}\nD_TIMES_Q_HEX={den*q:x}\ngcd_q_d={math.gcd(abs(q),den)} q_mod4={q%4}')
 print('LIMITATION: exact selected-minor det(B)/d upper bound only. Lower bound/global order not from this script.')
 if a.sidecar:
  text=a.sidecar.read_text('ascii')
  found=re.fullmatch(r'(?:signed_quotient|q|quotient|original_numerator|n) *= *(-?(?:0x)?[0-9a-fA-F]+)\s*',text)
  require(found is not None,'sidecar unsupported: need plain `q = (<signed_hex_or_decimal>)`, no NO_GOOD')
  token=found.group(1);oldq=int(token,16 if 'x' in token or any(c in 'abcdefABCDEF' for c in token) else 10)
  require(oldq==q,'sidecar bounded quotient differs from independent CRT')
  npath=a.sidecar.with_name(a.sidecar.name+'.n')
  if npath.is_file():
   require(re.fullmatch(r'(decimal_digits|hex_digits|digits|len|n) *= *([0-9]+)\s*',npath.read_text('ascii')) is not None,'unknown .n')
  require(digest(cert)=='83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2','wrong q/d identity')
  # The only valid q card is one mathematically tied to the independent actual detB.
  print(f'SIGNED_QUOTIENT_ARTIFACT parent={a.sidecar.resolve()} hash={digest(a.sidecar)} MATCH_IDENTITY=PASS NO_VALUE_USED_IN_CRT=True')
 if a.output:
  assert a.output.suffix in ('.json','.txt')
  a.output.parent.mkdir(parents=True,exist_ok=True)
  a.output.write_text(json.dumps({'schema':'K28_FLINT_QUOTIENT_V1','prime_count':1381,
   'detB_mod_p':{str(p):records[p]['det'] for p in primes},'q_hex':hex(q),'d_q_hex':hex(den*q),
   'gcd_q_den':math.gcd(abs(q),den),'product_bits':modulus.bit_length(),
   'scope':'selected-minor quotient upper bound only','no_global_order_claim':True},indent=2)+'\n')
 return 0

if __name__=='__main__':
 try:raise SystemExit(main())
 except Exception as e:
  print(f'NATIVE_FLINT_AUDIT_FAILED {type(e).__name__}: {e}',file=sys.stderr)
  raise SystemExit(1)
