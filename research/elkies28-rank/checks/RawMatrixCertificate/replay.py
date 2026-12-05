"""Own Linux clean replay driver from frozen archive sources, never uses cache."""
from pathlib import Path
import hashlib,os,json,subprocess,time,sys,importlib.util
R=Path('/workspace/nucleus/work/projects/p-07bf544c1b8d43219f4ab1330ca01c21/repo')
D=R/'.scratch/raw-matrix-certificate-replay-v1'
base=Path(__file__).resolve().parent
SRC=(base/'src').resolve()
OUT=(D/'own-replay/olean').resolve()
LOG=(D/'own-replay/logs').resolve()
DEPS=(base/'tools/build_lean_graph.py').resolve()
ELAN=os.environ['HOME']+'/.elan/bin/elan'
LP=os.environ['PINNED_LEAN_PATH'].strip()
assert LP and '/opt/mathlib' not in LP and '/opt/lean' not in LP
for name in ('DirectExportAudit','FullData.Exact'):
 assert (SRC/'{}.lean'.format(name.replace('.','/'))).is_file(),name
spec=importlib.util.spec_from_file_location('read_only_build_graph',DEPS)
reader=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=reader
spec.loader.exec_module(reader) # Dependency parser was manually read; calling closure writes no outputs.
mods,graph,order=reader.closure(SRC,['DirectExportAudit','FullData.Exact'])
assert len(order)==1351 and set(order)==set(mods),len(order)
plan={n:{'source':str(mods[n].source),'source_sha256':mods[n].sha256,'bytes':mods[n].size,'local_imports':list(graph[n]),'external_imports':list(mods[n].external)} for n in order}
(D/'own-replay/plan.json').write_text(json.dumps(plan,indent=2)+'\n')
env={k:v for k,v in os.environ.items() if k not in {'LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT'}}
env['LEAN_PATH']=str(OUT)+':'+LP
OUT.mkdir();LOG.mkdir(); assert not list(OUT.rglob('*.olean'))
record=LOG/'results.jsonl'
print('REPLAY_START',len(order),'modules; new own output directories; no inherited artifacts',flush=True)
for idx,n in enumerate(order,1):
 m=mods[n]
 if hashlib.sha256(m.source.read_bytes()).hexdigest()!=m.sha256:raise RuntimeError('Source changed '+n)
 rel=Path(*n.split('.')).with_suffix('.olean')
 out=OUT/rel
 assert not out.exists(),out
 out.parent.mkdir(parents=True,exist_ok=True)
 argv=[ELAN,'run','leanprover/lean4:v4.36.0','lean','-j1','--tstack=400000','-R',str(SRC),'-M','12000','-o',str(out),str(m.source)]
 t=time.monotonic()
 with (LOG/(str(idx).zfill(4)+'-'+n+'.stdout.log')).open('w') as log:
  result=subprocess.run(argv,cwd=OUT.parent,env=env,stdout=log,stderr=subprocess.STDOUT)
 sec=time.monotonic()-t
 item={'index':idx,'name':n,'source_sha256':m.sha256,'exit_status':result.returncode,'wall_seconds':sec,'fresh_compile':True,'argv':argv}
 if out.is_file():
  with out.open('rb') as handle:item['olean_sha256']=hashlib.file_digest(handle,'sha256').hexdigest()
 with record.open('a') as f:f.write(json.dumps(item)+'\n')
 print('MODULE',idx,'/',len(order),n,'exit',result.returncode,'wall',round(sec,3),flush=True)
 if result.returncode:
  print('REPLAY_FAILURE',n,'original log retained',flush=True)
  sys.exit(result.returncode)
(D/'own-replay/SUCCESS.json').write_text(json.dumps({'modules':len(order),'targets':['DirectExportAudit','FullData.Exact'],'fresh':True,'results':str(record)},indent=2)+'\n')
print('REPLAY_SUCCESS: all 1351 modules fresh, Lean exits 0. Now read audit stdout and axiom lines.',flush=True)
