#!/usr/bin/env python3
"""Deterministic CRT checkpointing for modular LU runs (historical POSIX producer).

PUBLIC REPRODUCER PATCH: the constructor here remains ``--verify`` / six
arguments because it records the historical private-dixon wrapper CLI.  It must
not be mistaken for the four-argument ``NativeRowVerifier.cpp`` executable.
``GlobalCertificate.py`` deliberately avoids that constructor and invokes the
native four-input relation verifier before its independent arithmetic audit.
The old wrapper-based CLI is incompatible with the native current verifier;
this difference is preserved explicitly rather than papered over.

`init` records artifact identities, not mathematical validity of the bound.
Run the separate exact Hadamard/trace replay before using that bound. `collect`
uses local cached residues; `audit` recomputes *each used residue* before CRT.
Each worker is explicitly bounded and atomically publishes immutable receipts.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile

LIMIT = 1 << 20
RECORD = re.compile(r'([0-9]{7})\.json\Z')
RECEIPT = re.compile(r'EXACT_BLOCKED_DET prime=(\d+) n=(\d+) residual_dim=(\d+) det=(\d+) ')


def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def encode(data):
    return (json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n').encode('ascii')


def fsync_dir(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def write_once(path, content):
    """No truncate or overwrite; a racing worker must publish the same residue."""
    fd, name = tempfile.mkstemp(dir=path.parent, prefix='.stage-')
    tmp = Path(name)
    try:
        with os.fdopen(fd, 'wb') as f:
            f.write(content)
            f.flush()
            os.fsync(f.fileno())
        try:
            os.link(tmp, path)
            fsync_dir(path.parent)
        except FileExistsError:
            if path.read_bytes() != content:
                raise ValueError(f'conflicting receipt: {path}')
    finally:
        tmp.unlink()


def artifact(path):
    path = Path(path).resolve(strict=True)
    return {'path': str(path), 'sha256': sha(path)}


def bound_value(path):
    with Path(path).open() as f:
        line = f.readline()
    match = re.fullmatch(r'index_bound ([0-9a-f]+)\n', line)
    if not match or int(match.group(1), 16) <= 0:
        raise ValueError('expected exact Hadamard file starting with nonzero index_bound HEX')
    return int(match.group(1), 16)


def shape(path):
    with Path(path).open() as f:
        m, n = map(int, f.readline().split())
    if not 0 < n <= m:
        raise ValueError('invalid input shape')
    return m, n


def initialize(args):
    if bool(args.rows) != bool(args.ops):
        raise ValueError('provide both literal rows and separately replayed ops, or neither')
    if not 1 <= args.panel <= 256 or not 1 <= args.slab <= 160:
        raise ValueError('invalid panel/slab')
    matrix = artifact(args.matrix)
    m, n = shape(matrix['path'])
    if not args.rows and m != n:
        raise ValueError('direct input must be a square matrix')
    files = {
        'matrix': matrix, 'engine': artifact(args.engine), 'bound': artifact(args.bound),
    }
    if args.rows:
        files.update(rows=artifact(args.rows), ops=artifact(args.ops))
    aux = [artifact(path) for path in args.identity_file]
    config = {'version': 'K28CRT1', 'panel': args.panel, 'slab': args.slab, 'm': m, 'n': n, 'files': files,
              'identity_files': aux, 'bound_hex': format(bound_value(args.bound), 'x')}
    root = Path(args.workdir).resolve()
    root.mkdir()
    (root / 'records').mkdir()
    write_once(root / 'config.json', encode(config))


def load(root):
    root = Path(root).resolve(strict=True)
    raw = (root / 'config.json').read_bytes()
    config = json.loads(raw)
    if config['version'] != 'K28CRT1' or encode(config) != raw:
        raise ValueError('invalid or noncanonical config')
    for file in [*config['files'].values(), *config['identity_files']]:
        if sha(file['path']) != file['sha256']:
            raise ValueError(f'changed input/build artifact: {file["path"]}')
    if bound_value(config['files']['bound']['path']) != int(config['bound_hex'], 16):
        raise ValueError('inconsistent bound')
    return root, config, hashlib.sha256(raw).hexdigest()


def primes():
    bits = bytearray(b'\x01') * LIMIT
    bits[0] = bits[1] = bits[2] = 0  # Odd primes only in this experiment.
    bits[4::2] = bytes((LIMIT - 3) // 2)
    for p in range(3, math.isqrt(LIMIT - 1) + 1, 2):
        if bits[p]:
            count = (LIMIT - 1 - p*p) // p + 1
            bits[p*p::p] = bytes(count)
    return bits


def record(config_id, p, a):
    return {'config_sha256': config_id, 'p': p, 'det_mod_p': a}


def read_receipt(path, config_id, p):
    raw = path.read_bytes()
    item = json.loads(raw)
    a = item['det_mod_p']
    if type(a) is not int or not 0 <= a < p or encode(record(config_id,p,a)) != raw:
        raise ValueError(f'invalid or mismatched receipt {path}')
    return a


def detached_environment(threads):
    return dict(os.environ, OPENBLAS_NUM_THREADS=str(threads), OMP_NUM_THREADS=str(threads), LC_ALL='C')


def minor_mod(config, p, threads, timeout):
    files = config['files']
    command = [files['engine']['path'], files['matrix']['path'], str(p), str(config['panel'])]
    if 'rows' in files:
        command += [files['rows']['path'], files['ops']['path'], str(config['slab'])]
    event = subprocess.run(command, env=detached_environment(threads), timeout=timeout, check=False,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding='ascii')
    if event.returncode:
        raise RuntimeError(f'prime {p}: engine exited {event.returncode}\n{event.stdout}\n{event.stderr}')
    match = RECEIPT.match(event.stdout.splitlines()[-1])
    if not match:
        raise ValueError('missing determinant receipt')
    prime, n, f, a = map(int, match.groups())
    if prime != p or n != config['n'] or not 0 <= f <= n or not 0 <= a < p:
        raise ValueError('malformed determinant engine output')
    return a


def worker(args):
    if not 3 <= args.lo < args.hi <= LIMIT or args.limit < 1:
        raise ValueError('expected nonempty half-open interval [lo,hi) and positive job limit')
    root, config, config_id = load(args.workdir)
    used = 0
    p_is_prime = primes()
    for p in range(args.hi - 1, args.lo - 1, -1):
        if not p_is_prime[p]:
            continue
        path = root / 'records' / f'{p:07d}.json'
        if path.exists():
            read_receipt(path,config_id,p)
            continue
        a = minor_mod(config,p,args.threads,args.timeout)
        write_once(path, encode(record(config_id,p,a)))
        print(f'CHECKPOINT p={p} det_mod_p={a}', flush=True)
        used += 1
        if used == args.limit:
            break


def known_order(args, config):
    if args.row_order is None:
        return 1
    if 'rows' not in config['files']:
        raise ValueError('row-order quotient requires a literal row subset')
    cert, global_ops, verifier = [Path(p).resolve(strict=True) for p in args.row_order]
    f = config['files']
    command = [str(verifier), '--verify', f['matrix']['path'], f['rows']['path'], f['ops']['path'],
               str(global_ops), str(cert)]
    inputs = [cert, global_ops, verifier]
    digests = [sha(p) for p in inputs]
    replay = subprocess.run(command, check=True, timeout=args.timeout,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding='ascii')
    if not replay.stdout.startswith('EXACT_ORIGINAL_ROW_ORDER '):
        raise ValueError('missing exact row-order replay receipt')
    with cert.open() as fd:
        magic, m, n, row, count = fd.readline().split()
        denominator = int(fd.readline().strip(), 16)
    if digests != [sha(p) for p in inputs]:
        raise ValueError('row-order inputs changed during replay')
    if (magic != 'K28ROWORDER2' or int(m) != config['m'] or int(n) != config['n'] or
            not 0 <= int(row) < int(m) or not 0 <= int(count) <= int(n) or denominator < 1):
        raise ValueError('malformed verified row-order certificate')
    print(f'EXACT_ROW_ORDER_DIVISOR bits={denominator.bit_length()} cert_sha256={digests[0]}', flush=True)
    return denominator


def collect(args, audit):
    root, config, config_id = load(args.workdir)
    divisor = known_order(args, config)
    H = int(config['bound_hex'], 16) // divisor
    if H == 0:
        raise ValueError('bound smaller than verified positive determinant divisor')
    modulus = 1
    x = 0
    p_is_prime = primes()
    seen = 0
    # An immutable per-file atomic snapshot: files created later simply don't
    # contribute to this invocation. A committed receipt is never overwritten.
    files = sorted((root / 'records').iterdir(), reverse=True)
    for path in files:
        match = RECORD.fullmatch(path.name)
        if not match:
            continue
        p = int(match.group(1))
        if not 0 <= p < LIMIT or not p_is_prime[p]:
            raise ValueError(f'invalid checkpoint prime {p}')
        a = read_receipt(path,config_id,p)
        if divisor % p == 0:
            continue
        if audit and minor_mod(config,p,args.threads,args.timeout) != a:
            raise ValueError(f'cached residue fails independent engine replay at p={p}')
        if divisor != 1:
            a = a * pow(divisor,-1,p) % p
        y = (a - x) * pow(modulus,-1,p) % p
        x += modulus*y
        modulus *= p
        seen += 1
        if modulus > 2 * H:
            break
    qualifier = 'AUDITED' if audit else 'CACHE_ONLY'
    if modulus <= 2 * H:
        print(f'CRT_INCOMPLETE {qualifier} residues={seen} modulus_bits={modulus.bit_length()} bound_bits={H.bit_length()}')
        return
    if 2*x > modulus:
        x -= modulus
    if abs(x) > H:
        raise ValueError('reconstruction outside independent exact bound')
    value = 'determinant_hex' if divisor == 1 else 'divided_determinant_hex'
    print(f'CRT_RECONSTRUCTION {qualifier} residues={seen} modulus_bits={modulus.bit_length()} bound_bits={H.bit_length()} {value}={x:x}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest='mode', required=True)
    init = cmds.add_parser('init')
    init.add_argument('workdir'); init.add_argument('matrix'); init.add_argument('bound'); init.add_argument('engine')
    init.add_argument('--rows'); init.add_argument('--ops')
    init.add_argument('--identity-file', action='append', default=[], help='source or shared library to bind as a SHA-256 identity')
    init.add_argument('--panel', type=int, default=128); init.add_argument('--slab', type=int, default=112)
    work = cmds.add_parser('work'); work.add_argument('workdir'); work.add_argument('lo',type=int); work.add_argument('hi',type=int)
    work.add_argument('--limit',type=int,required=True)
    audit = cmds.add_parser('audit'); audit.add_argument('workdir')
    get = cmds.add_parser('collect'); get.add_argument('workdir')
    for command in (work,audit,get):
        command.add_argument('--timeout',type=int,default=90); command.add_argument('--threads',type=int,default=1)
    for command in (audit,get):
        command.add_argument('--row-order',nargs=3,metavar=('CERT','GLOBAL_OPS','VERIFIER'))
    args = parser.parse_args()
    if args.mode == 'init': initialize(args)
    elif args.mode == 'work': worker(args)
    else: collect(args, args.mode == 'audit')


if __name__ == '__main__':
    main()
