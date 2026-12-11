#!/usr/bin/env python3
"""Bounded native replay worker; receipt lane identity remains modulo eight.

Current interactive invocation:
  python -B FlintReplay.py --launch \
    --run RUN --campaign CAMPAIGN --workers 2 --limit-primes 1
The native dispatcher invokes this frozen worker directly through the same uv
Python executable. One or two native workers never use WSL or DSH Python.
An explicit caller-chosen input share is only a Windows file mapping, not a shell.
Explicitly POSIX native-Python only (not the current replay route):
  FlintLane.py RUN CAMPAIGN LANE MATRIX ROW_IDS OPS LIMIT --workers 8 --posix
The independent arithmetic is native FLINT LUP, not the projector's float LU.
"""
from __future__ import annotations
import argparse, datetime, hashlib, json, math, os, re, subprocess, sys
os.environ['PYTHONDONTWRITEBYTECODE']='1'
from pathlib import Path

CORE_DIMENSION=9954
RAW_RANK=92638
CORE_BYTES=24+4*CORE_DIMENSION**2
PROJECTOR_SHA='0b18e0cb9fd1f9b524a942491bd8c1ce3726a9a3c07f4ff06c03a20a3e11ebc9'
FLINT_SHA='9c366351aaf301df573ec06f4dee452b26817a719d1322cc012bf1ac017c7379'
PINNED={'matrix':'64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45',
        'rows':'455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f',
        'ops':'08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d'}
RECORD='FLINT_REPLAY_V1\t'


def req(x,msg):
    if not x: raise RuntimeError(msg)


def sha(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda:f.read(1<<20),b''): h.update(block)
    return h.hexdigest()


def mapped(path):
    # Path('/recorded/path') has a leading backslash on Windows, not '/'.
    normalized=str(path).replace('\\','/') if os.name=='nt' else str(path)
    if os.name=='nt' and normalized.startswith('/'):
        if normalized.startswith('//'): req(False,'ambiguous POSIX double-slash path')
        req(os.environ.get('K28_POSIX_MAP'), 'legacy absolute path on Windows needs explicit input-share root')
        path=Path(os.environ['K28_POSIX_MAP'])/normalized.lstrip('/')
    return Path(path)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('run',type=Path);ap.add_argument('campaign',type=Path)
    ap.add_argument('lane',type=int);ap.add_argument('matrix',type=Path)
    ap.add_argument('rows',type=Path);ap.add_argument('ops',type=Path)
    ap.add_argument('limit',nargs='?',type=int)
    ap.add_argument('--p',help='comma-separated explicit planned primes (finite)')
    ap.add_argument('--workers',type=int,default=2 if os.name=='nt' else 8)
    ap.add_argument('--posix',action='store_true',help='explicitly reviewed POSIX Python path only')
    ap.add_argument('--dry-run',action='store_true',help='validate bounded assignment/build/data/campaign without working')
    if '--self-check' in sys.argv: ap.error('unexpected --self-check')
    args=ap.parse_args()
    run,campaign=args.run.resolve(),mapped(args.campaign)
    req(run.is_dir() and campaign.is_dir(),'run/campaign absent')
    req(1<=args.workers<=(2 if os.name=='nt' else 8) and 0<=args.lane<args.workers,'native workers 1..2; lane 0..workers-1')
    if os.name=='nt': req(not args.posix,'POSIX Python is deliberately disabled on native Windows')
    cfg=json.loads((campaign/'config.json').read_text('ascii'))
    plan=json.loads((campaign/'plan.json').read_text('ascii'))
    req((cfg.get('version'),cfg.get('n'),cfg.get('m'))==('K28CRT1',92638,149155),'bad campaign dimensions')
    req(plan['schema']=='K28CRTPLAN1','unrecognized plan')
    primes=[p for l in plan['lanes'] for p in l['primes']]
    req(primes==sorted(primes,reverse=True) and len(primes)==len(set(primes))==1381,'bad prime plan')
    req(len(plan['lanes'])==8,'expected source campaign has eight lanes')
    req(type(plan['primes']) is int and plan['primes']==1381,'wrong plan count')
    req(all(type(p) is int and 2<p<=1048576 and all(p%q for q in range(2,math.isqrt(p)+1)) for p in primes),'nonprime plan entry')
    for role in PINNED: req(cfg['files'][role]['sha256']==PINNED[role],'wrong raw hash pin '+role)
    req({p for l in plan['lanes'] for p in l['primes']}==set(primes),'plan lanes duplicate')
    req(bool(args.p)!=bool(args.limit is not None),'choose explicit --p or finite positional limit, not both/full')
    if args.p:
        selected=[int(p) for p in args.p.split(',')]
        requested=[x.strip() for x in args.p.split(',')]
        req(all(str(p)==x for p,x in zip(selected,requested)),'invalid prime list')
        req(len(requested)==len(set(requested))==len(selected)==len(set(selected)) and set(requested)==set(map(str,selected)),'prime absent or repeated')
        selected=[p for p in primes if p in set(selected)]
        indices=[primes.index(p) for p in selected]
    else:
        end=args.limit if args.limit is not None else len(primes)
        req(1<=end<=1381,'lane bound must be 1..1381')
        indices=list(range(args.lane,min(end,len(primes)),args.workers))
    native=os.name=='nt'
    req(indices,'empty selected assignment')
    req(len(indices)<=1381 and indices==sorted(indices),'unordered assignment')
    req(all(mapped(args.__dict__[role]).is_file() and sha(mapped(args.__dict__[role]))==PINNED[role] for role in PINNED),'raw input identity mismatch')
    suffix='.exe' if native else ''
    binaries={'flint-projector':None,'export-original':None,'flint-lu':None}
    hashes={}
    required_pins={'ExactBlockedDet.cpp','FlintProjector.cpp','export_original.cpp','flint_lu.cpp','FlintOne.py','FlintLane.py',*(name+suffix for name in ('flint-projector','export-original','flint-lu'))}
    if native: required_pins|={'libopenblas.dll','dll-path.txt','runtime-libraries.txt'}
    for line in (run/'build-hashes.txt').read_text('ascii').splitlines():
        req(line.count(' ')==1,'invalid build hash row')
        name,value=line.split(' ')
        req(name not in hashes and re.fullmatch('(?:[A-Za-z0-9_.-]+/)*[A-Za-z0-9_.-]+',name),'unsafe build pin filename')
        req(re.fullmatch('[0-9a-f]{64}',value) is not None,'invalid build pin')
        req((run/name).is_file() and sha(run/name)==value,'frozen build mismatch '+name)
        hashes[name]=value
    req(set(hashes)==required_pins,'extra/missing build pins')
    req(hashes['ExactBlockedDet.cpp']==PROJECTOR_SHA and hashes['flint_lu.cpp']==FLINT_SHA,'source identity mismatch')
    req((run/'FlintLane.py').resolve()==Path(__file__).resolve() and sha(run/'FlintLane.py')==sha(Path(__file__).resolve()),'wrong worker path')
    req(sha(Path(__file__).resolve())==hashes['FlintLane.py'],'public/native worker differs from build pin')
    plan_raw=(campaign/'plan.json').read_bytes()
    cfg_raw=(campaign/'config.json').read_bytes()
    req(hashlib.sha256(cfg_raw).hexdigest()==plan['crt_config_sha256'],'plan/config identity mismatch')
    for witness in plan.get('witnesses',[]):
        p=mapped(witness['path']);req(p.is_file() and sha(p)==witness['sha256'],'campaign witness mismatch '+str(p))
    for k in binaries:
        binaries[k]=str(run/(k+suffix))
        req(Path(binaries[k]).is_file(),'missing private built engine')
    if native:
        for line in (run/'runtime-libraries.txt').read_text('ascii').splitlines():
            req(line.count(' ')==1,'bad runtime pin')
            name,value=line.split(' ')
            req(name in ('libopenblas.dll',) or (name.startswith('lib/') and not Path(name).is_absolute() and '..' not in Path(name).parts),'unsafe DLL pin')
            req(re.fullmatch('[0-9a-f]{64}',value) and sha(run/name)==value,'native runtime library mismatch '+name)
        dirs=(run/'dll-path.txt').read_text('ascii').strip()
        env=dict(os.environ,PATH=str(run)+os.pathsep+dirs+os.pathsep+os.pathsep.join(str(run/k) for k in ('flint-projector','export-original','flint-lu'))+os.pathsep+os.environ.get('PATH',''),OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    else:
        blas_home=os.environ.get('K28_BLAS_HOME',
            os.path.join(os.environ.get('K28_INPUT_DIR','/home/centauria/k28-index-compute'),
                         'openblas-local','sdk','usr'))
        solver_root=Path(blas_home)/'lib'/'x86_64-linux-gnu'
        env=dict(os.environ,
                 LD_LIBRARY_PATH=str(solver_root/'openblas-pthread')+os.pathsep+str(solver_root)+
                     (os.pathsep+os.environ['LD_LIBRARY_PATH'] if os.environ.get('LD_LIBRARY_PATH') else ''),
                 K28_FLINT_SOURCE_SHA256=FLINT_SHA,
                 K28_PROJECTOR_SOURCE_SHA256=hashes['ExactBlockedDet.cpp'],
                 K28_PROJECTOR_BINARY_SHA256=hashes['flint-projector'],
                 K28_EXPORT_BINARY_SHA256=hashes['export-original'],
                 K28_FLINT_BINARY_SHA256=hashes['flint-lu'],
                 K28_MATRIX_SHA256=PINNED['matrix'],K28_ROWS_SHA256=PINNED['rows'],K28_OPS_SHA256=PINNED['ops'],
                 K28_EXPECTED_EXPORT_SHA256=hashes['export_original.cpp'])
    if args.dry_run:
        print('FLINT_DRY_OK count='+str(len(indices)),flush=True)
        return
    for index in indices:
        p=primes[index];receipt=run/'records'/f'{p:07d}.log'
        req(not receipt.exists(),'refuse overwrite existing receipt '+str(p))
        reservation=run/'reservations'/f'{p:07d}.txt'
        req(reservation.is_file(),'public dispatcher must reserve this prime')
        work=run/'work'/f'{index}-{p}';req(not work.exists(),'work directory exists')
        work.mkdir(parents=True)
        core=work/f'campaign-core-{p}.bin'
        factor=Path(str(core)+'.factor')
        if native:
            cmd=[binaries['flint-projector'],str(mapped(args.matrix)),str(p),str(mapped(args.rows)),str(mapped(args.ops)),str(work),'128','192']
            with (work/'export.log').open('xb') as out: subprocess.run(cmd,env=env,check=True,stdout=out,stderr=subprocess.STDOUT)
            req(core.is_file() and factor.is_file() and core.stat().st_size==CORE_BYTES,'wrong native core size')
            text=factor.read_text('ascii');req(re.fullmatch('[0-9]+\n',text) is not None,'bad sign file')
            factor_value=int(text.strip())
            export=(work/'export.log').read_text('ascii')
            export='\n'.join(export.splitlines())+'\n'
            lines=export.splitlines()
            marker=[line for line in lines if line.startswith('ORIGINAL_EXPORT ')]
            req(len(marker)==1 and re.fullmatch(fr'ORIGINAL_EXPORT p={p} raw_selected_dim={RAW_RANK} core_dim={CORE_DIMENSION} factor={factor_value} output=[^\r\n]+',marker[0]),'projector/export receipt mismatch')
            with (work/'flint.log').open('xb') as out: subprocess.run([binaries['flint-lu'],'--core',str(core),str(p),'1','original'],env=env,check=True,stdout=out,stderr=subprocess.STDOUT)
            raw=(work/'flint.log').read_text('ascii')
        else:
            cmd=[sys.executable,'-B',str(run/'FlintOne.py'),str(run),str(index),str(p),str(args.matrix),str(args.rows),str(args.ops)]
            raw=subprocess.check_output(cmd,env=env,text=True)
        match=re.search(r'SECOND_EXACT_FLINT_LU prime=(\d+) n=(\d+) det=(\d+) rank=(\d+) outer_factor=(\d+) algorithm=recursive threads=1 lu_seconds=[0-9.eE+\-]+',raw)
        req(match,'missing exact FLINT receipt')
        prime,n,det,rank,outer=map(int,match.groups())
        req(prime==p and n==rank==CORE_DIMENSION and 0<=det<p and 0<outer<p and outer in (1,p-1),'FLINT dimensions/residue/sign wrong')
        if native: req(outer==factor_value,'projector/FLINT factor mismatch')
        req(len(re.findall(r'SECOND_EXACT_FLINT_LU [^\r\n]+',raw))==1,'ambiguous exact FLINT receipt')
        hashes_core=sha(core)
        known_dir=next(l['dir'] for l in plan['lanes'] if p in l['primes'])
        old=json.loads((campaign/known_dir/'records'/f'{p:07d}.json').read_text('ascii'))
        req(old=={'config_sha256':hashlib.sha256(cfg_raw).hexdigest(),'det_mod_p':det,'p':p},f'original independent det mismatch p={p}')
        text=RECORD+'\t'.join([
            f'p={p}',f'det={det}',f'rank=9954','n=9954','raw_rank=92638',f'factor={outer}',
            f'factor_sha256={sha(factor)}',f'core_sha256={hashes_core}',f'file_sha256={hashes_core}',
            f'core_bytes={CORE_BYTES}',f'A_sha256={PINNED["matrix"]}',f'rows_sha256={PINNED["rows"]}',
            f'ops_sha256={PINNED["ops"]}',f'source_sha256={PROJECTOR_SHA}',f'detector_sha256={FLINT_SHA}',
            f'index={index}',f'original_lane={index%8}',f'utc={datetime.datetime.now(datetime.timezone.utc).isoformat()}'])+'\n'
        # Retain actual FLINT stdout AND shell exit-status framing for the verifier.
        if native:
            with (work/'flint.log').open('a',encoding='ascii',newline='\n') as f: f.write('Exit status: 0\n')
        temporary=receipt.with_suffix('.new');req(not temporary.exists(),'stale receipt .new')
        temporary.write_text(text,encoding='ascii',newline='\n')
        req(temporary.read_bytes()==text.encode('ascii'),'receipt readback mismatch')
        temporary.rename(receipt)
        print(f'FLINT_PROGRESS lane={args.lane} global_index={index} original_lane={index%8} p={p}',flush=True)
        # The audit preserves identity; private replay cores need not be retained.
        core.unlink()
        factor.unlink()
        if native:
            req(reservation.is_file() and receipt.is_file(),'receipt/reservation vanished')
            reservation.unlink()
    print('FLINT_FINITE_LANE_COMPLETE count='+str(len(indices)),flush=True)


if __name__=='__main__':
    main()
