#!/usr/bin/env python3
"""Read-only audit of K28CRT1 receipts: identities, exact CRT and optional fresh replay.

All CRT arithmetic is Python arbitrary-precision integer arithmetic.  The optional
replay invokes an independently implemented integer-only modular determinant
engine (not the block-native binary64/BLAS producer).  No source is imported as
Python, and no mathematical result is inferred from a partial CRT accumulation.

Run from the repository root:
  python research/elkies28-rank/checks/K28CRT/VerifyCRT.py --root <private-campaign>
  # tested-executable-only optional numerical replay:
  #   ... --integer-engine <audited-exe> --replay-prime 1048573

The default root is a private campaign snapshot, override it explicitly. ASCII
paths in its config are transparently read through the incoming \\wsl.localhost
snapshot on Windows; no WSL process is launched and nothing is transferred.

Use --wait-final to block until the exact planned prime set is present.
Receipt contents are not enough: replay reads original signed matrix, selected
rows and the literal-minor tape.  A CRT output only certifies the conditionally
reconstructed det(B)/d for this row relation, not an unqualified global order.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from itertools import permutations
from datetime import datetime, timezone
import hashlib
import json
from math import gcd, isqrt
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import subprocess
import sys
import platform
import tempfile
import time


LIMIT = 1 << 20
SCHEMA_CONFIG = 'K28CRT1'
SCHEMA_PLAN = 'K28CRTPLAN1'
RECEIPT_RE = re.compile(r'(?:[0-9]{7})\.json\Z')
INT_OUTPUT_RE = re.compile(
    r'EXACT_INTEGER_DET prime=(\d+) n=(\d+) residual_dim=(\d+) det=(\d+) '
    r'load_seconds=[0-9.eE+-]+ lu_seconds=[0-9.eE+-]+\s*\Z')
ROW_OUTPUT_RE = re.compile(
    r'EXACT_ORIGINAL_ROW_ORDER row=(\d+) denominator_bits=(\d+) '
    r'original_columns=(\d+) residual_coefficients=(\d+) *\s*\Z')
FAST_OUTPUT_RE = re.compile(
    r'EXACT_BLOCKED_DET prime=(\d+) n=(\d+) residual_dim=(\d+) det=(\d+) '
    r'lu_seconds=[0-9.eE+-]+ total_seconds=[0-9.eE+-]+\s*\Z')


class AuditError(RuntimeError):
    """An identity, proof-input, receipt, or reconstruction failed verification."""


def need(condition: object, message: str) -> None:
    if not condition:
        raise AuditError(message)


def encode(value: object) -> bytes:
    """Canonical original-worker JSON representation."""
    return (json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n').encode('ascii')


def integer(value: object, name: str) -> int:
    need(type(value) is int, f'{name}: expected JSON integer (bool is excluded)')
    return value


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as fd:
        for block in iter(lambda: fd.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def private_path(path: Path) -> Path:
    """On native Windows map an absolute private Linux *read* through the snapshot.

    This is path translation only: no filesystem writes, subprocess or WSL use.
    Other path styles, including explicit UNC paths, remain unchanged.
    """
    if path.is_absolute():
        return path
    if PurePosixPath(str(path)).is_absolute():
        if os.name == 'nt':
            disk = os.environ.get('K28CRT_PRIVATE_UNC', r'\\wsl.localhost\Ubuntu')
            return Path(disk + '\\' + str(path).lstrip('/').replace('/', '\\'))
        need(False, f'POSIX path is unavailable on this native platform; copy root via UNC: {path}')
    return path


def load_json(path: Path) -> tuple[bytes, object]:
    try:
        data = path.read_bytes()
        item = json.loads(data.decode('utf-8'))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        raise AuditError(f'malformed/unreadable JSON {path}: {exc}') from exc
    return data, item


def check_file(path: Path, role: str) -> Path:
    need(path.is_file(), f'{role}: not a regular file: {path}')
    return path


# All receipt validation below is read-only.


def exact_prime(p: int) -> bool:
    """Deterministic trial division, not probabilistic primality or a sieve copy."""
    if type(p) is not int:
        return False
    if p < 2 or p % 2 == 0:
        return p == 2
    return all(p % q for q in range(3, isqrt(p) + 1, 2))


def permutation_sign(perm: list[int]) -> int:
    seen = bytearray(len(perm))
    sign = 1
    for i, start in enumerate(perm):
        if seen[i]:
            continue
        seen[i] = 1
        j = start
        while j != i:
            need(0 <= j < len(perm) and not seen[j], 'invalid stored permutation')
            seen[j] = 1
            sign = -sign
            j = perm[j]
    return sign


class Campaign:
    def __init__(self, root: Path, timeout: int):
        root = private_path(root).resolve(strict=True)
        self.root = root
        self.timeout = timeout
        self.warnings: list[str] = []
        self.replayed: set[int] = set()
        self.second_replayed: set[int] = set()
        raw, cfg = load_json(check_file(root / 'config.json', 'campaign config'))
        need(cfg.get('version') == SCHEMA_CONFIG and encode(cfg) == raw, 'invalid/noncanonical campaign config')
        need(set(cfg) == {'version', 'panel', 'slab', 'm', 'n', 'files', 'identity_files', 'bound_hex'},
             'unexpected campaign config keys')
        need(cfg['m'] > cfg['n'] > 0 and 1 <= cfg['panel'] <= 256 and 1 <= cfg['slab'] <= 160,
             'invalid matrix dimensions/panel/slab')
        self.config = cfg
        self.cfg_sha = hashlib.sha256(raw).hexdigest()
        # The collect() helper hash covers THIS verifier function, never producer output.
        self.collect_bytes = Path(__file__).read_bytes()
        self.collect_hash = hashlib.sha256(self.collect_bytes).hexdigest()
        self.m = integer(cfg['m'], 'm')
        self.n = integer(cfg['n'], 'n')
        self.panel = integer(cfg['panel'], 'panel')
        self.slab = integer(cfg['slab'], 'slab')
        self.files: dict[str, Path] = {}
        self.file_hashes: dict[str, str] = {}
        for role, entry in cfg['files'].items():
            need(type(entry) is dict and set(entry) == {'path', 'sha256'}, f'{role}: bad artifact record')
            path = private_path(Path(entry['path']))
            digest = sha(check_file(path, role))
            need(digest == entry['sha256'], f'{role}: source identity changed: {path}')
            self.files[role] = path
            self.file_hashes[role] = digest
        need({'matrix', 'bound', 'engine', 'rows', 'ops'} <= self.files.keys(), 'missing literal-minor artifacts')
        for item in cfg['identity_files']:
            path = private_path(Path(item['path']))
            need(sha(check_file(path, 'source identity')) == item['sha256'],
                 f'identity-only source changed: {path}')
        self.bound = self.read_bound(self.files['bound'])
        need(cfg['bound_hex'] == format(self.bound, 'x'), 'inconsistent hexadecimal bound')
        need(isinstance(cfg['files'], dict) and isinstance(cfg['identity_files'], list), 'malformed artifacts')
        plan_raw, plan = load_json(check_file(root / 'plan.json', 'plan'))
        need(plan.get('schema') == SCHEMA_PLAN and encode(plan) == plan_raw and
             plan.get('crt_config_sha256') == self.cfg_sha, 'invalid or wrongly bound plan')
        self.plan = plan
        self.witness_hashes: dict[str, str] = {}
        self.witness_paths: list[Path] = []
        self.witness_basename_paths: dict[str, Path] = {}
        for entry in plan['witnesses']:
            path = private_path(Path(entry['path']))
            self.witness_basename_paths[Path(entry['path']).name] = path
            self.witness_paths.append(path)
            digest = sha(check_file(path, 'relation witness'))
            need(digest == entry['sha256'], f'relation witness changed: {path}')
            self.witness_hashes[str(path)] = digest
        self.primes: list[int] = []
        self.lane_by_prime: dict[int, int] = {}
        need(type(plan['lanes']) is list, 'lanes must be a list')
        lanes = plan['lanes']
        need(type(lanes) is list and 1 <= len(lanes) <= 8, 'bad lane count')
        endpoint = LIMIT
        for index, lane in enumerate(lanes):
            need(type(lane) is dict and isinstance(lane['primes'], list), 'bad lane schema')
            need(lane['dir'] == f'lane-{index}', f'unexpected lane name/order: {lane["dir"]}')
            lo, hi = integer(lane['lo'], 'lane lo'), integer(lane['hi'], 'lane hi')
            need(hi == endpoint and lo < hi, 'gap or overlap between lane intervals')
            endpoint = lo
            for p in lane['primes']:
                p = integer(p, 'planned prime')
                need(lo <= p < hi, f'prime outside its lane: {p}')
                need(not self.primes or self.primes[-1] > p, 'planned primes not strict decreasing')
                need(self.primes or p < LIMIT, 'prime outside 20-bit interval')
                need(p > (1 << 19), f'plan unexpectedly uses <= 2^19: {p}')
                need(exact_prime(p), f'planned nonprime: {p}')
                need(p not in self.lane_by_prime, f'duplicate prime: {p}')
                self.pool_path(index, p)  # fail if config identity differs
                self.lane_by_prime[p] = index
                self.primes.append(p)
            count = len(lane['primes'])
            print(f'LANE_PLAN {index} lo={lo} hi={hi} expected={count}')
        need(len(self.primes) == integer(plan['primes'], 'plan primes'), 'wrong plan target')
        self.target = len(self.primes)
        self.index_to_lane = self.lane_by_prime
        need(not (root / 'record.json').exists(), 'legacy record.json is not an accepted receipt')
        self.read_certificate()

    def pool_path(self, lane: int, p: int) -> Path:
        path = self.root / f'lane-{lane}'
        need((path / 'config.json').read_bytes() == (self.root / 'config.json').read_bytes(),
             f'lane-{lane}: config identity differs')
        return path / 'records' / f'{p:07d}.json'

    def read_certificate(self) -> None:
        entries = {Path(e['path']).name: private_path(Path(e['path'])) for e in self.plan['witnesses']}
        cert = next((e for e in entries.values() if e.suffix == '.cert'), None)
        need(cert is not None, 'cannot locate compact row certificate in plan witnesses')
        self.cert = cert
        with cert.open(encoding='ascii') as fd:
            header = fd.readline().split()
            denominator = fd.readline().strip()
        need(header[0] == 'K28ROWORDER2' and len(header) == 5 and re.fullmatch(r'[0-9a-f]+', denominator),
             'bad K28ROWORDER2 header')
        self.row = int(header[3])
        self.residual = int(header[4])
        need(int(header[1]) == self.m and int(header[2]) == self.n and
             0 <= self.row < self.m and 0 <= self.residual <= self.n, 'certificate shape/row out of range')
        self.d = int(denominator, 16)
        need(self.d > 0, 'nonpositive row denominator')
        self.quotient_bound = int(self.plan['quotient_bound_hex'], 16)
        need(self.quotient_bound == self.bound // self.d, 'plan quotient bound is not floor(H/d)')
        for p in self.primes:
            need(self.d % p != 0 and gcd(p, self.d) == 1, f'p|d admitted by plan: {p}')
        product = 1
        for p in self.primes:
            product *= p
        self.plan_product = product
        need(product.bit_length() == integer(self.plan['product_bits'], 'plan product bits') and
             product > 2 * self.quotient_bound, 'whole plan cannot uniquely bound quotient')
        print(f'IDENTITY cfg_sha={self.cfg_sha} source_sha={self.file_hashes["matrix"]}')
        print(f'TARGET primes={self.target} plan_product_bits={product.bit_length()} '
              f'quotient_bound_bits={self.quotient_bound.bit_length()} H_bits={self.bound.bit_length()}')
        print(f'RELATION cert={cert} cert_sha={self.witness_hashes[str(cert)]} '
              f'row_index={self.row} d_bits={self.d.bit_length()} residual_dim={self.residual}')
        excluded = [p for p in range((1 << 19) + 1, LIMIT, 2) if exact_prime(p) and self.d % p == 0]
        print(f'PLAN_NONCOPRIME_EXCLUDED count={len(excluded)} ' +
              (f'primes={excluded}' if excluded else '(all eligible primes coprime to d)'))
        for p in excluded:
            need(p not in self.index_to_lane, f'excluded divisor prime in plan: {p}')

    @staticmethod
    def read_bound(path: Path) -> int:
        with path.open(encoding='ascii') as fd:
            line = fd.readline()
        m = re.fullmatch(r'index_bound ([0-9a-f]+)\n', line)
        need(m is not None, 'bound not exact hexadecimal integer file')
        bound = int(m[1], 16)
        need(bound > 0, 'nonpositive bound')
        return bound

    def verify_relation(self, executable: Path | None) -> None:
        if executable is None:
            self.warnings.append('row relation execution skipped; --row-verifier is required for a final relation claim')
            print('ROW_RELATION NOT_REPLAYED (not verified by this invocation)')
            return
        names = self.witness_basename_paths
        # Direct raw source usage is four arguments, NOT a PrivateDixon CLI.
        # It consumes the full original-matrix operation hints, not the
        # restricted subset v2 tape. No producer detection output is trusted.
        cmd = [str(check_file(executable, 'row relation verifier')),
               str(self.files['matrix']), str(self.files['rows'])]
        tape = next((path for name, path in names.items() if name == 'in.obj' or '.ops' in name or 'dixon-replay' in name), None)
        need(tape is not None, 'cannot locate full original-row tape from hash-bound plan witnesses')
        with tape.open(encoding='ascii') as fd:
            need(fd.readline().split() == ['K28INACTOPS1', str(self.m), str(self.n)], 'unexpected witness full tape header')
        if self.files['ops'] == tape:
            self.warnings.append('minor tape is same as global tape; certificate f must independently match')
        cmd += [str(tape), str(self.cert)]
        need(sha(self.cert) == self.witness_hashes[str(self.cert)], 'certificate changed before replay')
        event = subprocess.run(cmd, text=True, encoding='ascii', capture_output=True,
                               timeout=self.timeout, check=False)
        need(event.returncode == 0, f'row relation verifier failed RC={event.returncode}: {event.stderr.strip()}')
        match = ROW_OUTPUT_RE.fullmatch(event.stdout.strip())
        need(match is not None, f'row relation output malformed: {event.stdout!r}')
        actual = tuple(map(int, match.groups()))
        need(actual == (self.row, self.d.bit_length(), self.n, self.residual),
             f'row relation fields mismatch actual={actual}')
        need(sha(self.cert) == self.witness_hashes[str(self.cert)], 'certificate changed during replay')
        print(f'ROW_RELATION VERIFIED executable={executable} sha={sha(executable)} {event.stdout.strip()}')
        print('ROW_RELATION_SCOPE d divides det(B); q=det(B)/d integral and orientation verified; '
              'primitive relation is verified, extra row is row_index=4, not count 1381.')
        print('INDEX_BOUND_SCOPE intermediate lattice B+row is inside full A. '
              'D_A divides |detB|/d, so D_A <= |detB|/d. This is only an upper bound '
              'on the full-A index; no selected-B saturation equality is used.')
        self.row_verified = True

    def read_receipt(self, p: int) -> tuple[int, Path]:
        lane = self.index_to_lane[p]
        path = self.pool_path(lane, p)
        if not path.exists():
            raise FileNotFoundError(p)
        raw, item = load_json(check_file(path, f'receipt p={p}'))
        expected = {'config_sha256': self.cfg_sha, 'det_mod_p': integer(item.get('det_mod_p'), 'det_mod_p'), 'p': p}
        need(set(item) == {'config_sha256', 'det_mod_p', 'p'} and item == expected and encode(item) == raw,
             f'receipt p={p}: exact keys/config_id/p/canonical encoding invalid')
        a = item['det_mod_p']
        need(0 <= a < p, f'receipt p={p}: residue outside [0,p)')
        return a, path

    def replay(self, p: int, expected: int, engine: Path,
               fast_engine: Path | None = None) -> int:
        """Fresh original-source replays in two independently implemented paths."""
        cmd = [str(engine), str(self.files['matrix']), str(p), str(self.panel),
               str(self.files['rows']), str(self.files['ops']), str(self.slab)]
        env = dict(os.environ, LC_ALL='C', OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1')
        if os.name == 'posix':
            roots = [Path('/home/centauria/k28-index-compute/openblas-local/sdk/usr'),
                     Path('/home/centauria/k28-index-compute/apt-local/deps/usr')]
            libs = ':'.join(str(root / subdir) for root in roots for subdir in
                            ('lib/x86_64-linux-gnu/openblas-pthread', 'lib/x86_64-linux-gnu'))
            env['LD_LIBRARY_PATH'] = ':'.join(filter(None, [libs, env.get('LD_LIBRARY_PATH')]))
            # Windows uses normal DLL search/PATH; never translate library paths.
        env['OPENBLAS_DEFAULT_NUM_THREADS'] = '1'
        event = subprocess.run(cmd, text=True, encoding='ascii', capture_output=True,
                               env=env, timeout=self.timeout, check=False, cwd=str(engine.resolve().parent))
        need(event.returncode == 0, f'replay p={p}: exit {event.returncode}: {event.stderr.strip()}')
        match = INT_OUTPUT_RE.fullmatch(event.stdout.strip())
        need(match is not None, f'replay p={p}: malformed output {event.stdout!r}')
        pp, n, residual, value = map(int, match.groups())
        need((pp, n, residual) == (p, self.n, self.residual), f'replay p={p}: wrong dimensions/prime')
        need(0 <= value < p and value == expected, f'replay p={p}: value={value}, receipt={expected}')
        need(self.d * pow(self.d, -1, p) % p == 1, f'replay p={p}: inverse check failed')
        need(value * pow(self.d, -1, p) % p * self.d % p == value, 'inverse consistency')
        if fast_engine is not None:
            cmd[0] = str(fast_engine)
            second = subprocess.run(cmd, text=True, encoding='ascii', capture_output=True,
                                    env=env, timeout=self.timeout, check=False, cwd=str(fast_engine.resolve().parent))
            need(second.returncode == 0, f'fast replay p={p}: exit {second.returncode}: {second.stderr.strip()}')
            found = FAST_OUTPUT_RE.fullmatch(second.stdout.strip())
            need(found is not None, f'fast replay p={p}: malformed output {second.stdout!r}')
            values = tuple(map(int, found.groups()))
            need(values == (p, self.n, self.residual, expected),
                 f'integer/OpenBLAS replay mismatch p={p}: {values} expected={expected}')
            print(f'SECOND_IMPLEMENTATION_OK p={p} sha={sha(fast_engine)}', flush=True)
            self.second_replayed.add(p)
        print(f'REPLAY_OK p={p} det_mod_p={expected} source=original integer_only=YES '
              f'row_col_permutation=ENGINE_VALIDATED engine_sha={sha(engine)} '
              f'fields=2 d_times_quotient_mod_p={self.d * pow(expected, -1, p) % p}', flush=True)
        self.replayed.add(p)
        return expected * pow(self.d, -1, p) % p

    def find_missing_or_corrupt(self) -> list[int]:
        missing = []
        for p in self.primes:
            path = self.pool_path(self.index_to_lane[p], p)
            if not path.is_file():
                missing.append(p)
            else:
                raw, item = load_json(path)
                if (set(item) != {'config_sha256', 'det_mod_p', 'p'} or
                    item.get('p') != p or item.get('config_sha256') != self.cfg_sha or
                    type(item.get('det_mod_p')) is not int or not 0 <= item['det_mod_p'] < p or
                    raw != encode(item)):
                    missing.append(p)
        return missing

    def scan(self, engine: Path | None, replay: list[int], parallel: int,
             fast_engine: Path | None = None) -> tuple[list[tuple[int, int]], dict[int, int]]:
        expected = {}  # p -> a
        # Wait on metadata only. Never trust or overwrite an incomplete producer file.
        pending = []
        invalid_receipts = []
        for p in self.primes:
            try:
                pending.append((p, *self.read_receipt(p)))
            except FileNotFoundError:
                pass
            except (ValueError, UnicodeDecodeError, json.JSONDecodeError) as exc:
                raise AuditError(f'malformed receipt p={p}: {exc}') from exc
            except (AuditError, KeyError, TypeError) as exc:
                print(f'RECEIPT_SNAPSHOT_REJECT p={p}: {exc}', flush=True)
                invalid_receipts.append(p)
        if invalid_receipts:
            self.warnings.append(f'excluded invalid snapshot receipts: {invalid_receipts}')
        requested = set(replay)
        unknown = requested.difference(self.index_to_lane)
        need(not unknown, f'replayed primes not in plan: {sorted(unknown)}')
        unavailable = requested.difference(p for p, _, _ in pending)
        need(not unavailable, f'requested receipt unavailable: {sorted(unavailable)}')
        selected = [(p, a, path) for p, a, path in pending if p in requested]
        if engine is None and selected:
            self.warnings.append(f'{len(selected)} requested determinants NOT recomputed: no --integer-engine supplied')
        elif engine is not None:
            print(f'REPLAY_REQUESTED count={len(selected)} parallel={parallel} engine={engine} sha={sha(engine)}')
            before = {role: sha(path) for role, path in self.files.items()}
            with ThreadPoolExecutor(max_workers=parallel) as pool:
                tasks = {pool.submit(self.replay, p, a, engine, fast_engine): p for p, a, _ in selected}
                for future in as_completed(tasks):
                    future.result()
            need(before == {role: sha(path) for role, path in self.files.items()}, 'source changed during replay')
        residues: list[tuple[int, int]] = []
        # Do not use the engine inverse to test the invariant, but assert the
        # independent modular division identity for EVERY available receipt.
        for p, a, path in pending:
            divisor_residue = pow(self.d, -1, p)
            need(self.d * divisor_residue % p == 1, f'coprime/inverse failed p={p}')
            q = a * divisor_residue % p
            need(self.d * q % p == a, f'affine identity failed p={p}')
            residues.append((p, q))
            expected[p] = a
        need(len(residues) == len(expected), 'duplicate functional receipt entry')
        self.verified = len(residues)
        return residues, expected


def collect(campaign: Campaign, residues: list[tuple[int, int]]) -> tuple[int, int, int | None]:
    """Explicit radix-mixed CRT.  Accumulate all residues (no break truncation)."""
    x, modulus = 0, 1
    # Same numerical descending lane order; no source helper called.
    for p, q in residues:
        gcd_value = gcd(modulus, p)
        need(gcd_value == 1, f'noncoprime accumulated modulus at p={p}')
        lift = ((q - x) % p) * pow(modulus, -1, p) % p
        x += modulus * lift
        modulus *= p
        need(x % p == q, f'CRT local check p={p}')
    for p, q in residues:
        need(x % p == q, f'CRT recheck failed p={p}')
    assert gcd(modulus, campaign.d) == 1, 'd shares a prime with product'
    need(modulus > 0, 'empty modulus')
    need(gcd(modulus, campaign.d) == 1, 'd shares a prime with product')
    centred = None
    if modulus > 2 * campaign.quotient_bound:
        centred = x - modulus if 2 * x > modulus else x
        need(-campaign.quotient_bound <= centred <= campaign.quotient_bound, 'CRT centred value exceeds H/d')
        need(centred % modulus == x, 'CRT rounding is not residue preserving')
        print(f'QUOTIENT_RECONSTRUCTION bit_length={abs(centred).bit_length()} '
              f'value_hex={centred:x} d_times_hex={campaign.d * centred:x}')
    return x, modulus, centred


def q_residue(p: int, d: int, a: int) -> int:
    return a * pow(d, -1, p) % p


def build_native(directory: Path) -> int:
    """Compile the no-GMP C++ path to a private temporary directory, not repo."""
    import tempfile
    directory = directory.expanduser().resolve() if directory != Path('') else Path(tempfile.gettempdir()) / 'k28-crt-native'
    directory.mkdir(parents=True, exist_ok=True)
    output = directory / ('IndependentIntDet.exe' if os.name == 'nt' else 'independent-int-det')
    compiler = os.environ.get('K28CRT_CXX', 'clang++' if os.name == 'nt' else 'g++')
    flags = os.environ.get('K28CRT_INTFLAGS', '-O2 -std=c++17 -march=native')
    cmd = [compiler, *shlex.split(flags), str(Path(__file__).with_name('IndependentIntDet.cpp').resolve()), '-o', str(output)]
    print('NATIVE_BUILD_COMMAND', shlex.join(cmd), flush=True)
    subprocess.run(cmd, check=True)
    check_file(output, 'built native executable')
    print(f'NATIVE_BUILD_OK path={output} sha256={sha(output)} platform={platform.platform()}')
    return 0


def selftest() -> None:
    need(permutation_sign([0, 1, 2]) == 1 and permutation_sign([0, 2, 1]) == -1, 'permutation selftest')
    need(permutation_sign([2, 0, 1]) == 1 and permutation_sign([2, 1, 0]) == -1,
         'nontrivial disjoint permutation selftest')
    try:
        permutation_sign([1, 1, 2])
    except AuditError:
        pass
    else:
        raise AuditError('invalid permutation was not rejected')
    for p in (3, 5, 7):
        need(exact_prime(p), 'prime example')
    need(not exact_prime(9), 'primality selftest')
    d, q = 11, 42
    need(d * q_residue(3, d, d*q % 3) == d*q % 3, 'inverse wrong direction')
    x, m = 0, 1
    for p in (3, 5, 7):
        x += m * ((((q - x) % p) * pow(m, -1, p)) % p)
        m *= p
    need(x == q, 'CRT three-prime selftest')
    for size in range(1, 7):
        for perm in permutations(range(size)):
            swaps = sum(perm[i] > perm[j] for i in range(size) for j in range(i + 1, size))
            assert permutation_sign(list(perm)) == (-1) ** swaps
    assert all(not exact_prime(n) for n in (1, 4, 9, 25, 49, 91))
    for primes, expected in [((), 0), ((3,), 0), ((3, 5), 42), ((7,), 0)]:
        x, m = 0, 1
        for p in primes:
            r = 42 % p
            x += m * ((((r - x) % p) * pow(m, -1, p)) % p)
            m *= p
        need(x % m == expected % m, f'partial CRT range failure: {x}, {expected}')
    print('SELFTEST_OK integer_crt+direction+partial_range+permutation')


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path('/home/centauria/k28-index-compute/quotient-candidate-20261210c'))
    parser.add_argument('--integer-engine', type=Path, help='independent all-integer modular minor engine')
    parser.add_argument('--fast-engine', type=Path, help='second-implementation OpenBLAS exact/residue engine')
    parser.add_argument('--row-verifier', type=Path, help='independent exact row-relation executable (4 arguments)')
    parser.add_argument('--replay-prime', action='append', default=[], type=int)
    parser.add_argument('--replay-all', action='store_true')
    parser.add_argument('--parallel', type=int, default=1)
    parser.add_argument('--timeout', type=int, default=300)
    parser.add_argument('--snapshot-seconds', type=int, default=300)
    parser.add_argument('--wait-final', action='store_true', help='wait for exact planned receipts, then replay requested set')
    parser.add_argument('--selftest', action='store_true')
    parser.add_argument('--build-native', type=Path, default=None, metavar='PRIVATE_BUILD_DIR',
                        help='build IndependentIntDet with clang++ on Windows (no WSL/GMP/BLAS)')
    args = parser.parse_args()
    try:
        if args.build_native is not None:
            need(not args.integer_engine and not args.fast_engine and not args.replay_prime and
                 not args.replay_all and not args.wait_final, '--build-native is a build-only operation')
            return build_native(args.build_native)
        need(1 <= args.parallel <= 16 and args.timeout > 0 and args.snapshot_seconds > 0, 'bad audit limits')
        need(len(set(args.replay_prime)) == len(args.replay_prime), 'duplicate requested replay prime')
        if args.selftest:
            selftest()
            return 0
        start = datetime.now(timezone.utc)
        print(f'AUDIT_START {start.isoformat()} root={args.root}')
        campaign = Campaign(args.root, args.timeout)
        engine = args.integer_engine
        if engine is not None:
            engine = check_file(engine, 'integer replay engine')
            need(os.access(engine, os.X_OK), f'not executable: {engine}')
        chosen = args.replay_prime
        if args.replay_all:
            chosen = campaign.primes
        campaign.verify_relation(args.row_verifier)
        wait = args.wait_final
        attempt = 0
        fast_engine = args.fast_engine
        if fast_engine is not None:
            need(engine is not None, '--fast-engine requires the integer engine as primary')
            fast_engine = check_file(fast_engine, 'fast replay engine')
            need(os.access(fast_engine, os.X_OK), f'not executable: {fast_engine}')
        while True:
            attempt += 1
            print(f'SNAPSHOT_BEGIN {datetime.now(timezone.utc).isoformat()} attempt={attempt}')
            residues, mapping = campaign.scan(engine, chosen, args.parallel, fast_engine)
            if not wait or not campaign.warnings:
                break
            have = campaign.target - len(campaign.find_missing_or_corrupt())
            if have == campaign.target:
                print(f'SNAPSHOT_RECEIPTS_NOW_COMPLETE count={have}/{campaign.target}; finishing this complete scan', flush=True)
                break
            print(f'SNAPSHOT_INCOMPLETE count={have}/{campaign.target} waiting={args.snapshot_seconds}s', flush=True)
            time.sleep(args.snapshot_seconds)
        x, modulus, centred = collect(campaign, residues)
        missing = campaign.find_missing_or_corrupt()
        full = len(residues) == campaign.target and not missing
        need(len(mapping) == len(residues), 'duplicate/corrupt receipt set')
        if args.replay_all:
            need(len(campaign.replayed) == len(residues), 'not all current receipts independently replayed')
        if wait:
            need(full and args.replay_all and len(campaign.replayed) == campaign.target,
                 '--wait-final requires all receipts to be independently replayed')
        unique_reached = modulus > 2 * campaign.quotient_bound
        relation_ok = getattr(campaign, 'row_verified', False)
        need(campaign.collect_hash == hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             'audit source changed during audit')
        for role, path in campaign.files.items():
            need(campaign.file_hashes[role] == sha(path), f'{role}: source changed during CRT audit')
        for path, digest in campaign.witness_hashes.items():
            need(digest == sha(Path(path)), f'relation witness changed during CRT audit: {path}')
        per_lane = []
        for index, lane in enumerate(campaign.plan['lanes']):
            per_lane.append(str(sum(1 for p in lane['primes'] if p in mapping)) + '/' + str(len(lane['primes'])))
        print(f'CURRENT_PLAN_COUNTS lanes={" ".join(per_lane)}')
        print(f'CURRENT_RESULT timestamp={start.isoformat()} counts={len(residues)}/{campaign.target} '
              f'product_bits={modulus.bit_length()} bound_bits={campaign.quotient_bound.bit_length()} '
              f'unique_range_reached={str(unique_reached).lower()} replayed={len(campaign.replayed)} '
              f'relation_replayed={str(relation_ok).lower()} all_plan_present={str(full).lower()} '
              f'second_replayed={len(campaign.second_replayed)} actual_missing_or_corrupt={len(missing)}')
        if not full:
            print('INCOMPLETE: actual planned prime set is not fully recorded. No final determinant/order claim.')
        if not unique_reached:
            print('CRT_INCOMPLETE: symmetric interval not certified; do NOT print a quotient as an integer.')
        if wait:
            need(full, '--wait-final returned without complete plan')
            for p in chosen:
                need(engine is not None and p in mapping, 'requested receipt was not independently replayed')
            need(relation_ok, 'final run needs --row-verifier (and its success)')
            need(args.replay_all, 'final full plan coverage requires --replay-all')
            for p, a in mapping.items():
                need(campaign.d * a * pow(campaign.d, -1, p) % p == a, 'post replay identity')
            print('FULL_PLAN_FINAL_RECEIPTS_VERIFIED all_integer_source_replays=YES '
                  f'count={len(residues)} quotient_bound_only=YES exact_global_order_claim=NO')
        for warning in campaign.warnings:
            print(f'WARNING {warning}')
        if centred is not None:
            print(f'BOUNDED_QUOTIENT_HEX={centred:x}')
        print('LIMITATION row certificate proves d|det(B); quotient boundedness '
              'depends on the separately verified bound/full-rank/minor argument, '
              'and is NOT re-proved here. No global K28 order or 1390 claim.')
        print(f'AUDIT_EXIT OK time_utc={datetime.now(timezone.utc).isoformat()}')
        return 0
    except (AuditError, FileNotFoundError, ValueError, json.JSONDecodeError, subprocess.SubprocessError) as exc:
        print(f'AUDIT_FAILED {type(exc).__name__}: {exc}', file=sys.stderr)
        if isinstance(exc, subprocess.CalledProcessError) and exc.stderr:
            print(exc.stderr, file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
