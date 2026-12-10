#!/usr/bin/env python3
"""Historical POSIX planner/resumer for the signed quotient CRT runs.

No public Windows production launch or WSL fallback is implied. Its --verify
flag targets the historical PrivateDixon wrapper, NOT native-row-verify.exe.
The current global audit verifies d BEFORE receipts with its explicit four
argument native executable. Input version/tapes are still pinned by recipes.
"""
import argparse
import fcntl
import math
import os
import multiprocessing
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time
from types import SimpleNamespace

import crt_minor as crt


LIMIT_BYTES = 1392640 * 1024


def plan(args):
    root, cfg, cfg_sha = crt.load(args.workdir)
    if not 1 <= args.lanes <= 8:
        raise ValueError('expected 1–8 CPU lanes')
    witnesses = [crt.artifact(x) for x in args.row_order]
    divisor = crt.known_order(SimpleNamespace(row_order=[x['path'] for x in witnesses], timeout=90), cfg)
    H = int(cfg['bound_hex'], 16) // divisor
    if H <= 0:
        raise ValueError('impossible quotient bound')
    p_is_prime = crt.primes()
    used = []
    product = 1
    for p in range(crt.LIMIT-1, 1 << 19, -1):
        if not p_is_prime[p] or divisor % p == 0:
            continue
        product *= p
        used.append(p)
        if product > 2*H:
            break
    if product <= 2*H:
        raise ValueError('20-bit prime interval insufficient')
    lanes = []
    hi = crt.LIMIT
    for i in range(args.lanes):
        start, end = len(used)*i//args.lanes, len(used)*(i+1)//args.lanes
        if start == end:
            continue
        expect = used[start:end]
        lo = expect[-1]
        lane = root / f'lane-{i}'
        lane.mkdir()
        (lane / 'records').mkdir()
        os.link(root / 'config.json', lane / 'config.json')
        lanes.append({'dir': lane.name, 'lo': lo, 'hi': hi, 'primes': expect})
        hi = lo
    p = {'schema': 'K28CRTPLAN1', 'crt_config_sha256': cfg_sha, 'quotient_bound_hex': f'{H:x}',
         'primes': len(used), 'product_bits': product.bit_length(), 'witnesses': witnesses, 'lanes': lanes}
    crt.write_once(root / 'plan.json', crt.encode(p))
    print(f'CRT_PLAN primes={len(used)} product_bits={product.bit_length()} bound_bits={H.bit_length()} min_prime={used[-1]} max_prime={used[0]} lanes={len(lanes)}')
    for info in lanes:
        print(f'{info["dir"]} lo={info["lo"]} hi={info["hi"]} count={len(info["primes"])}')


def get_plan(directory):
    import json
    root, cfg, cfg_sha = crt.load(directory)
    raw = (root/'plan.json').read_bytes()
    p = json.loads(raw)
    if p['schema'] != 'K28CRTPLAN1' or p['crt_config_sha256'] != cfg_sha or crt.encode(p) != raw:
        raise ValueError('bad campaign plan')
    for x in p['witnesses']:
        if crt.sha(x['path']) != x['sha256']:
            raise ValueError('witness changed since plan creation')
    lanes = p['lanes']
    ids = [prime for lane in lanes for prime in lane['primes']]
    sieved = crt.primes()
    if (len(ids) != p['primes'] or any(not (0 <= q < crt.LIMIT and sieved[q]) for q in ids) or
            any(a <= b for a,b in zip(ids,ids[1:])) or len(lanes) > 8 or not lanes):
        raise ValueError('bad planned prime lists')
    last = crt.LIMIT
    for lane in lanes:
        if lane['hi'] != last or lane['lo'] >= lane['hi'] or not all(lane['lo'] <= q < lane['hi'] for q in lane['primes']):
            raise ValueError('overlapping or out-of-range lane')
        last = lane['lo']
    prod = math.prod(ids)
    if prod.bit_length() != p['product_bits'] or prod <= 2*int(p['quotient_bound_hex'],16):
        raise ValueError('planned primes cannot certify the stated quotient range')
    return root, cfg_sha, p


def run(args):
    if not 1 <= args.limit <= 5000:
        raise ValueError('explicit maximum new primes per lane must be 1..5000')
    root, _, plan = get_plan(args.workdir)
    with (root/'supervisor.lock').open('a+b') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        soft, hard = resource.getrlimit(resource.RLIMIT_AS)
        rlimit = LIMIT_BYTES if hard == resource.RLIM_INFINITY else min(hard, LIMIT_BYTES)
        resource.setrlimit(resource.RLIMIT_AS, (rlimit if soft == resource.RLIM_INFINITY else min(rlimit,soft), hard))
        os.nice(8)
        script = str(Path(crt.__file__).resolve(strict=True))
        workers = []
        start = time.monotonic()
        def interrupt(sig, _):
            raise KeyboardInterrupt(f'supervisor signal {sig}')
        old_handler = signal.signal(signal.SIGTERM, interrupt)
        try:
            for info in plan['lanes']:
                lane = root / info['dir']
                cmd = [sys.executable, script, 'work', str(lane), str(info['lo']), str(info['hi']),
                       '--limit', str(args.limit), '--threads', '1', '--timeout', '90']
                env = crt.detached_environment(1)
                env.update(OPENBLAS_DEFAULT_NUM_THREADS='1', MKL_NUM_THREADS='1', BLIS_NUM_THREADS='1')
                log_file = lane / f'worker.{time.time_ns()}.log'
                with log_file.open('xb') as log:
                    w = subprocess.Popen(cmd, start_new_session=True, pass_fds=(lock.fileno(),), env=env,
                                         stdout=log, stderr=subprocess.STDOUT)
                    workers.append((lane.name, w, str(log_file)))
                print(f'START {lane.name} pid={w.pid} log={log_file}', flush=True)
            first_failed = False
            for name, proc, log in workers:
                rc = proc.wait()
                print(f'EXIT {name} status={rc} log={log}', flush=True)
                if rc != 0:
                    first_failed = True
            print(f'CAMPAIGN_RUN done elapsed={time.monotonic()-start:.3f}', flush=True)
            if first_failed:
                raise RuntimeError('at least one CRT worker failed; other atomic checkpoints remain valid')
        finally:
            for _, proc, _ in workers:
                if proc.poll() is None:
                    os.killpg(proc.pid,signal.SIGTERM)
            signal.signal(signal.SIGTERM,old_handler)


def status(args):
    root, cfg_sha, plan = get_plan(args.workdir)
    prod = 1
    H = int(plan['quotient_bound_hex'],16)
    for lane in plan['lanes']:
        lane_dir = root / lane['dir']
        if (lane_dir/'config.json').read_bytes() != (root/'config.json').read_bytes():
            raise ValueError('lane identity changed')
        count = 0
        for prime in lane['primes']:
            name = f'{prime:07d}.json'
            path = lane_dir / 'records' / name
            if not path.exists():
                continue
            a = crt.read_receipt(path,cfg_sha,prime)
            count += 1
            prod *= prime
            if args.merge:
                crt.write_once(root/'records'/name, crt.encode(crt.record(cfg_sha,prime,a)))
        print(f'LANE {lane["dir"]} {count}/{len(lane["primes"])}')
    print(f'CHECKPOINT_SNAPSHOT product_bits={prod.bit_length()} bound_bits={H.bit_length()} '
          f'unique_range_reached={int(prod > 2*H)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='mode',required=True)
    p = sub.add_parser('plan'); p.add_argument('workdir'); p.add_argument('--lanes',type=int,default=8)
    p.add_argument('--row-order',nargs=3,required=True,metavar=('CERT','GLOBAL_OPS','VERIFIER'))
    r = sub.add_parser('run'); r.add_argument('workdir'); r.add_argument('--limit',type=int,required=True)
    s = sub.add_parser('status'); s.add_argument('workdir'); s.add_argument('--merge',action='store_true')
    args = parser.parse_args()
    {'plan':plan,'run':run,'status':status}[args.mode](args)


if __name__ == '__main__':
    main()
