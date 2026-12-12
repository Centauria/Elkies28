"""One-command exact bounded replay from explicit prepared and candidate data.

Example (all paths chosen by the caller):
  python replay.py --prepared PREPARED --candidate-tables TABLES ^
    --gp GP_EXECUTABLE --output-dir FRESH_OUTPUT

prepare_weighted.py converts actual raw input/CSR and literal W into the prepared
layer. The bounded --prepared entry does not re-run that conversion. The explicit
--from-raw entry additionally runs the public raw-label exporter and preparation:
  python replay.py --from-raw --weights LITERAL_W --raw-input RAW_INPUT \
    --raw-csr RAW_CSR --proof-root REPOSITORY_ROOT \
    --candidate-tables TABLES --gp GP_EXECUTABLE --output-dir FRESH_OUTPUT

From-raw does not reproduce the entire Lean repository or the weight matrix from
a different JSON export: literal W and candidate tables are explicit verified
inputs (or caller-generated artifacts), and their schemas/hashes are checked.
Both modes then execute all 73924 literal used rows in native PARI/GP with exact
NF norms, every norm/index branch, complete HNF ideals, source roots and full
20-integer weighted valuations, comparing against the candidate tables.

Neither a successful old stdout nor a preparation JSON flag is an acceptance
substitute. --generate-only may run only preparation/canonicalization, never GP;
it is not an arithmetic certificate and still requires a fresh output directory.
"""
from __future__ import annotations
import argparse, ast, ctypes, hashlib, json, os
from pathlib import Path
import subprocess, sys, threading, time
from ctypes import wintypes
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
MARKER = 'WEIGHTED_TABLE_REPLAY_COMPLETE'
sys.dont_write_bytecode = True

if sys.version_info[:2] != (3,12):
    raise RuntimeError('Standard CPython 3.12 is required')
if sys.flags.optimize:
    raise RuntimeError('PYTHONOPTIMIZE must not disable certificate assertions')
# Child subprocesses must not inherit an assertion-disabling interpreter setting.
os.environ.pop('PYTHONOPTIMIZE',None)


def sha(path: Path) -> str:
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1<<20),b''):
            h.update(block)
    return h.hexdigest()


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def allowed_stack(line: str) -> bool:
    t=line.lower()
    return ('warning: new stack size =' in t or 'warning: new maximum stack size =' in t or 'warning: increasing stack' in t)


def decoded(data: bytes) -> str:
    # PARI's normal diagnostics are ASCII. Preserve UTF-16 diagnostics if present.
    if data.startswith(b'\xff\xfe'):
        return data.decode('utf-16',errors='strict')
    return data.decode('utf-8-sig',errors='strict')


class ProcessMemory64(ctypes.Structure):
    _fields_=[('cb',wintypes.DWORD),('PageFaultCount',wintypes.DWORD),
        ('PeakWorkingSetSize',ctypes.c_size_t),('WorkingSetSize',ctypes.c_size_t),
        ('QuotaPeakPagedPoolUsage',ctypes.c_size_t),('QuotaPagedPoolUsage',ctypes.c_size_t),
        ('QuotaPeakNonPagedPoolUsage',ctypes.c_size_t),('QuotaNonPagedPoolUsage',ctypes.c_size_t),
        ('PagefileUsage',ctypes.c_size_t),('PeakPagefileUsage',ctypes.c_size_t)]


def memory_snapshot(proc: subprocess.Popen) -> dict | None:
    if os.name!='nt':
        return None
    kernel=ctypes.WinDLL('kernel32',use_last_error=True)
    psapi=ctypes.WinDLL('psapi',use_last_error=True)
    kernel.OpenProcess.argtypes=[wintypes.DWORD,wintypes.BOOL,wintypes.DWORD]
    kernel.OpenProcess.restype=wintypes.HANDLE
    psapi.GetProcessMemoryInfo.argtypes=[wintypes.HANDLE,ctypes.POINTER(ProcessMemory64),wintypes.DWORD]
    psapi.GetProcessMemoryInfo.restype=wintypes.BOOL
    kernel.CloseHandle.argtypes=[wintypes.HANDLE]
    kernel.CloseHandle.restype=wintypes.BOOL
    handle=kernel.OpenProcess(0x0410,False,proc.pid)
    if not handle:
        return None
    try:
        data=ProcessMemory64()
        data.cb=ctypes.sizeof(data)
        if not psapi.GetProcessMemoryInfo(handle,ctypes.byref(data),data.cb):
            return None
        return {'peak_working_set_bytes':data.PeakWorkingSetSize,'current_working_set_bytes':data.WorkingSetSize,
                'peak_private_pagefile_bytes':data.PeakPagefileUsage,'pagefault_count':data.PageFaultCount,
                'counter_size':data.cb}
    finally:
        kernel.CloseHandle(handle)


def run_native(gp_arg: str, source: Path, destination: Path, marker: str) -> dict:
    if os.name!='nt' and not Path(gp_arg).is_file():
        raise FileNotFoundError('an explicit PARI/GP 2.18.1 executable is required: '+gp_arg)
    if os.name=='nt' and Path(gp_arg).is_absolute() and not Path(gp_arg).is_file():
        raise FileNotFoundError('explicit native GP executable does not exist: '+gp_arg)
    snap=destination/'input-script.gp'
    plan=source.read_bytes()
    if snap.exists():
        raise RuntimeError('refusing to overwrite an existing immutable native snapshot')
    snap.write_bytes(plan)
    if snap.read_bytes()!=plan:
        raise RuntimeError('immutable source snapshot could not be preserved')
    before=snap.stat().st_mtime_ns
    started=utc();tic=time.monotonic();samples=[];monitor_errors=[];stop=threading.Event()
    cmd=[gp_arg,'-s','512000000','--default','parisizemax=1200000000',str(snap.resolve())]
    with (destination/'stdout.txt').open('wb') as stdout,(destination/'stderr.txt').open('wb') as stderr:
        proc=subprocess.Popen(cmd,stdout=stdout,stderr=stderr,cwd=str(destination),env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
        def monitor() -> None:
            while not stop.wait(0.5):
                try:
                    m=memory_snapshot(proc)
                    if m is not None:
                        samples.append(m)
                except Exception as exc:
                    monitor_errors.append(type(exc).__name__+': '+str(exc))
                    return
        mp=threading.Thread(target=monitor,name='native-memory-observer',daemon=True)
        mp.start()
        try:
            # Deliberately no arithmetic timeout: a real exact computation is retained.
            rc=proc.wait()
        except KeyboardInterrupt:
            # Only the explicit user's interruption terminates this new child.
            proc.terminate()
            proc.wait()
            stop.set();mp.join()
            raise
        finally:
            stop.set();mp.join()
    ended=utc()
    stdout_bytes=(destination/'stdout.txt').read_bytes()
    stderr_bytes=(destination/'stderr.txt').read_bytes()
    out=decoded(stdout_bytes)
    err=decoded(stderr_bytes)
    bad=[line for line in err.splitlines() if line and not allowed_stack(line)]
    marker_found=any(line.startswith(marker) for line in out.splitlines())
    unchanged=snap.stat().st_mtime_ns==before and sha(snap)==hashlib.sha256(plan).hexdigest()
    accepted=(rc==0 and marker_found and not bad and unchanged)
    record={
        'mode':'fresh native execution, not a reread of an old log',
        'command':cmd,'cwd':str(destination),'native_gp_argument':gp_arg,
        'source_sha256':hashlib.sha256(plan).hexdigest(),'snapshot_path':str(snap),
        'started_utc':started,'finished_utc':ended,'elapsed_seconds':time.monotonic()-tic,
        'returncode':rc,'marker':marker,'marker_found':marker_found,
        'non_stack_stderr_lines':bad,'all_checks_accepted':accepted,'script_immutable_during_run':unchanged,
        'stdout':'stdout.txt','stderr':'stderr.txt','stdout_sha256':sha(destination/'stdout.txt'),
        'stderr_sha256':sha(destination/'stderr.txt'),
        'memory_samples':samples,'memory_last_observed':samples[-1] if samples else None,
        'observer_errors':monitor_errors,
        'acceptance':'native RC0, fresh GP marker only possible after complete row/G-to-T/norm checks, no non-stack stderr, source unchanged'
    }
    (destination/'receipt.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
    if not accepted:
        raise RuntimeError('native GP was not accepted; see '+str(destination/'receipt.json'))
    return record


def split_sparse_halves(input_file: Path, out: Path) -> dict:
    files=[(out/f'J-{i:02d}.tsv').open('w',encoding='ascii') for i in range(20)]
    totals=[0]*20;seen={};records=0
    try:
        for f in files:
            f.write('# rationalPrime oneBasedGPindex rawColumnOrMinusOne exactHalfExponent\n')
        with input_file.open(encoding='utf-8') as f:
            for line_no,line in enumerate(f,1):
                vals=ast.literal_eval(line)
                if type(vals) is not list or len(vals)!=4 or type(vals[3]) is not list or len(vals[3])!=20:
                    raise ValueError(('half row schema',line_no))
                p,k,col,vector=vals
                if any(type(x) is not int for x in vals[:3]) or any(type(x) is not int for x in vector):
                    raise ValueError(('half row must contain exact integers',line_no))
                key=p*4+k
                if not 1<=k<=3 or key in seen:
                    raise ValueError(('bad/duplicate half key',line_no,key))
                seen[key]=True;records+=1
                for t,exp in enumerate(vector):
                    if exp:
                        files[t].write(f'{p} {k} {col} {exp}\n');totals[t]+=1
    finally:
        for f in files:
            f.close()
    if records!=73927:
        raise RuntimeError(('incomplete half source',records))
    return {'per_component_counts':totals,'total_nonzero_components':sum(totals),'source_half_path':str(input_file),'source_half_sha256':sha(input_file)}


def validate_and_prepare(args: argparse.Namespace, ap: argparse.ArgumentParser, out: Path) -> tuple[Path,dict]:
    """Validate paths before creating anything, then run only explicit Python stages."""
    if args.from_raw:
        if args.prepared is not None:
            ap.error('--prepared and --from-raw are mutually exclusive entry modes')
        required={'--weights':args.weights,'--raw-input':args.raw_input,
                  '--raw-csr':args.raw_csr,'--proof-root':args.proof_root}
        missing=[name for name,value in required.items() if value is None]
        if missing:
            ap.error('--from-raw also requires '+', '.join(missing))
        for flag,value in required.items():
            if flag=='--proof-root':
                root=value.resolve()
                if not (root/'proof'/'roots').is_dir() or not (root/'proof'/'raw'/'K28C000.lean').is_file():
                    raise FileNotFoundError('--proof-root must be a repository root containing the literal proof/raw and proof/roots data: '+str(root))
            elif not value.is_file():
                raise FileNotFoundError(flag+' must name the actual literal input file: '+str(value))
        out.mkdir(parents=True)
        labels=out/'labels';prepared=out/'prepared'
        source_files=[HERE/'export_raw_labels.py',HERE/'prepare_weighted.py']
        if not all(path.is_file() for path in source_files):
            raise FileNotFoundError('public source preparation helpers are required beside replay.py')
        started=utc()
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
        label_cmd=[sys.executable,str(source_files[0]),'--proof-root',str(args.proof_root.resolve()),'--output-dir',str(labels)]
        prepare_cmd=[sys.executable,str(source_files[1]),'--weights',str(args.weights.resolve()),
                     '--raw-input',str(args.raw_input.resolve()),'--raw-csr',str(args.raw_csr.resolve()),
                     '--root-labels',str(labels/'raw-root-labels.tsv'),'--output-dir',str(prepared)]
        # These are Python preparation commands only. No GP process is launched.
        subprocess.run(label_cmd,check=True,env=env)
        subprocess.run(prepare_cmd,check=True,env=env)
        label_manifest=json.loads((labels/'source-labels.json').read_text(encoding='utf-8'))
        preparation=json.loads((prepared/'preparation.json').read_text(encoding='utf-8'))
        if label_manifest.get('raw_table_length')!=92945 or label_manifest.get('nonSpecialRows')!=92928:
            raise RuntimeError('expected genuine 92945-column label output, not a truncated root family')
        if preparation.get('used_rows')!=73924 or preparation.get('raw_csr_records_read_to_EOF')!=149155:
            raise RuntimeError('literal preparation did not produce the full used-W corpus')
        if preparation.get('native_valuations_proved') is not False:
            raise RuntimeError('preparation must not be marked as native valuation proof')
        return prepared,{
            'input_mode':'from-raw-local-preparation',
            'scope':'literal W/raw input/CSR/proof-root preparation followed by literal/candidate replay; not whole Lean/weight-JSON or candidate-table production',
            'raw_paths':{flag:str(value.resolve()) for flag,value in required.items()},
            'label_directory':str(labels),'prepared_directory':str(prepared),
            'label_manifest_sha256':sha(labels/'source-labels.json'),
            'preparation_manifest_sha256':sha(prepared/'preparation.json'),
            'literal_weight_rows':149155,'ordinary_and_special_root_labels':92945,
            'source_prepared_used_rows':73924,
            'started_utc':started,'finished_utc':datetime.now(timezone.utc).isoformat(),
            'python_stages':[{'purpose':'literal RootDatum export','command':label_cmd},
                             {'purpose':'strict literal W/raw CSR preparation and weak mod-4 check','command':prepare_cmd}],
            'native_GP_started_by_this_preparation':False}
    if args.prepared is None:
        ap.error('bounded mode requires --prepared; alternatively use --from-raw with weights, raw-input, raw-csr and proof-root')
    if any(value is not None for value in (args.weights,args.raw_input,args.raw_csr,args.proof_root)):
        ap.error('--weights/--raw-input/--raw-csr/--proof-root belong only to --from-raw mode')
    prepared=args.prepared.resolve()
    if not prepared.is_dir():
        raise FileNotFoundError('explicit prepared literal-data directory does not exist: '+str(prepared))
    return prepared,{'input_mode':'explicit-prepared','scope':'bounded prepared/candidate replay, not whole-source production'}
    # Only preparation differs: the existing native literal replay is unchanged.


def main() -> int:
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--prepared',type=Path,help='bounded mode: previously prepared literal rows')
    ap.add_argument('--from-raw',action='store_true',help='run public label/prepared-row stages from the explicit literal inputs, without claiming to reproduce all Lean/weight exports')
    ap.add_argument('--weights',type=Path,help='--from-raw: Lean-produced literal 20x149155 weights with matching schema/hash')
    ap.add_argument('--raw-input','--relation-input',dest='raw_input',type=Path,
                    help='--from-raw: literal raw [a,b,NN,dn] rows')
    ap.add_argument('--raw-csr',type=Path,help='--from-raw: literal raw CSR with exactly 149155 records before EOF')
    ap.add_argument('--proof-root',type=Path,help='--from-raw: repository root containing proof/raw and proof/roots')
    ap.add_argument('--candidate-tables',required=True,type=Path,help='explicit candidate full/half corpus; its own prior production is not regenerated here')
    ap.add_argument('--gp',help='explicit native PARI/GP 2.18.1 executable path')
    ap.add_argument('--output-dir',required=True,type=Path)
    ap.add_argument('--generate-only',action='store_true',help='only build/prepare/canonicalize input; never starts GP and is not a mathematical certificate')
    args=ap.parse_args()
    out=args.output_dir.resolve()
    if out.exists():
        raise RuntimeError('fresh user-designated output directory required: '+str(out))
    if HERE in out.parents:
        raise RuntimeError('output must be outside the public source directory (and not a repository log/cache)')
    if not args.candidate_tables.resolve().is_dir():
        raise FileNotFoundError('explicit candidate-table directory does not exist: '+str(args.candidate_tables.resolve()))
    prepared,preparation=validate_and_prepare(args,ap,out)
    cmd=[sys.executable,str(HERE/'make_candidate.py'),'--prepared',str(prepared),
         '--candidate-tables',str(args.candidate_tables.resolve()),'--output-dir',str(out)]
    if args.from_raw:
        # Permit only the two new private preparation directories created above;
        # unrelated pre-existing output (or cached candidates) remains forbidden.
        cmd += ['--owned-prepare-dirs','labels','prepared']
    subprocess.run(cmd,check=True,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
    generation=json.loads((out/'generation.json').read_text(encoding='utf-8'))
    generation['input_preparation']=preparation
    (out/'generation.json').write_text(json.dumps(generation,indent=2)+'\n',encoding='utf-8')
    if args.generate_only:
        print(json.dumps({'generated_only':True,'arithmetic_proved':False,'entry_mode':preparation['input_mode'],
                          'scope':preparation['scope'],'preparation':preparation,'source':str(out/'ReplaySquareIdeals.gp')}))
        return 0
    if not args.gp:
        raise ValueError('--gp is explicit and required for actual native replay')
    receipt=run_native(args.gp,out/'ReplaySquareIdeals.gp',out,MARKER)
    # Splitting is integer formatting ONLY after the independently weighted full
    # literal rows were rerun and required to equal this candidate table.
    sparse=split_sparse_halves(out/'candidate-tables'/'half.gp',out)
    summary=(out/'replay-summary.tsv').read_text(encoding='utf-8').splitlines()
    if len(summary)!=21:
        raise RuntimeError('missing or malformed per-selector terminal report')
    drops=[0,5,11,14,15,16,17,18,20,21,22,24,25,26,27,28,29,30,32,33]
    selectors=[]
    for t,line in enumerate(summary[1:]):
        fields=line.split()
        if len(fields)<8:
            raise RuntimeError(('malformed selector record',t,line))
        try:
            col,p,key,selector_val,other,outside=map(int,fields[1:7])
        except ValueError as exc:
            raise RuntimeError(('noninteger selector record',t)) from exc
        if fields[0]!=str(t) or col!=drops[t] or key!=p*4+(key%4) or key%4 not in (1,2,3):
            raise RuntimeError(('wrong selector/source branch at terminal',t,line))
        if selector_val%2!=0 or other<0 or outside<0:
            raise RuntimeError(('non-even or negative selector counter',t))
        selectors.append({'t':t,'rawColumn':col,'rationalPrime':p,'GPindex':key%4,
                          'completeSelectorValuation':selector_val,'otherRawNonzeroBranches':other,
                          'outsideFamilyNonzeroBranches':outside,'native_semantic':fields[7]})
    result={
        'scope':preparation['scope'],
        'entry_mode':preparation['input_mode'],
        'input_preparation':preparation,
        'source_identity':generation,
        'native_receipt':receipt,
        'all_73924_used_literal_rows_recomputed_in_native_GP':True,
        'aggregate_and_half_source_counters':73927,
        'entire_complete_weighted_20-vector_equality_with_recomputed_G':True,
        'all_degree_literal_norm_balances_and_principal_HNF_checks':True,
        'sparse_J_components':sparse,
        'per_selector_native_outcome':selectors,
        'ordinary_principal_component':'vanishes from complete spanSingleton principal-ideal data, by the existing semantic interface',
        'generic_J_principal_square_input':'explicit finite maximal-order fractional-ideal half products, all residuals retained',
        'ordinary_selector_class_equality':'NOT identified by these computations; this is separate from arbitrary-J two-torsion',
        'ordinary_generation':'not proved here',
        'class_number_completion':'NOT claimed',
        'hrows_or_hpi_substitute':'NOT claimed',
        'Lean_global_index_instantiation':'not executed by this component',
        'kernel_algebraic_proof_instantiation':'not executed by this component',
        'unit_cover':'not proved or claimed here',
        'full_ordinary_two_torsion_rank':'not computed by this arithmetic alone; requires separate injectivity',
        'one_native_worker_at_a_time':True,
        'python':sys.version,
        'no_BNF_or_GRH':True
    }
    (out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'accepted':True,'output_dir':str(out),'literal_rows_recomputed':73924,'branches':73927,
                      'selector_class_equality':'not identified; generic J only','class_number_completion':False,
                      'J_components':result['sparse_J_components']}))
    return 0

if __name__=='__main__':
    raise SystemExit(main())
