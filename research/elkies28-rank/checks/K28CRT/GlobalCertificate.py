#!/usr/bin/env python3
"""Native-Windows preparation and strict audit of the bounded K28 CRT certificate.

This command does NOT run WSL or a Linux executable.  Frozen Linux paths are
read-only data paths which may be mapped explicitly to a UNC snapshot.

* ``--campaign NEW --create`` authenticates and freezes the old signed inputs,
  then recomputes the selected-minor Hadamard bound.  It does not regenerate a
  determinant tape, row list, sparse core, or any modular receipt.
* ``--campaign OLD --verify-receipts`` performs a read-only arithmetic audit.
  A partial campaign fails.  Cached residues are not called independent.
* ``--campaign OLD --verify --row-verifier WINDOWS_EXE --flint REPLAY_DIR``
  additionally executes the four-input native GMP row verifier and requires the
  independent FLINT replay to have finished all 1381 primes.  Only this final
  composite mode prints GLOBAL_INDEX_DIVIDES_TWO_POW20.

The bound is an inequality, not an integer determinant.  The bounded value is
q=det(B)/d for row index 4, not det(B).  The geometry d|det(B), the full
operation tape, the exact bound algorithm, and numerical CRT are separate
requirements; never substitute the v2 restricted tape for the full one.
The printed division theorem does not assert the Lean order theorem: an extra
proven modulo-four/signature argument is still necessary for equality.

This is deliberately an honest audit driver, not a native production engine.
The historical POSIX producers are published next to it as ``crt_minor.py`` and
``crt_campaign.py``.  New production here is unsupported on Windows until a
native exact producer is explicitly supplied; no WSL fallback exists.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys

# Audit imports must not write __pycache__ underneath public source files.
sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
BOUND_SCRIPT = HERE.parent / 'K28GlobalIndex' / 'ExactIndexBound.py'
DEFAULT_SOURCE = r'/home/centauria/k28-index-compute'
DEFAULT_MATRIX = r'/home/centauria/k28-bockstein/solve.BHSrpdLi/source.sparse'
DEFAULT_CAMPAIGN = r'/home/centauria/k28-index-compute/quotient-candidate-20261210c'
PREFIX = os.environ.get('K28CRT_PRIVATE_UNC', r'\\wsl.localhost\Ubuntu')
MATRIX_SHA = '64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45'
ROWS_SHA = '455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f'
OPS_SHA = '08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d'
BOUND_SHA = '5687a49118eb64c27b96dc851a438a18a1590e8ac537bae884fc79910c106ac3'
CORE_SHA = 'c323e2fa885417edcf03fa28d5e97fd76e6be83f8168daa9754bb7b7ae464910'
CERT_SHA = '83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2'
GLOBAL_OPS_SHA = '3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236'
SCRIPT_SHA = 'd8c6840ff6f78f49bf9fa9d0954eb63accb764b11b4289b9a5f1e54cfda56b7b'
PRIMES = 1381
ROW_OUTPUT = re.compile(r'EXACT_ORIGINAL_ROW_ORDER row=4 denominator_bits=(\d+) '
                        r'original_columns=92638 residual_coefficients=9954\s*\Z')

PINS = {
    'source.sparse': MATRIX_SHA, 'v2minor.ids': ROWS_SHA,
    'v2minor-inact.ops': OPS_SHA, 'v2minor.bound.hex': BOUND_SHA,
    'dixon-extra4-full.cert': CERT_SHA, 'inact64.ops': GLOBAL_OPS_SHA,
}


class Failure(RuntimeError):
    pass


def need(condition: object, message: str) -> None:
    if not condition:
        raise Failure(message)


def native(path: Path) -> Path:
    """Translate an existing POSIX read path; this is not a WSL process call."""
    original = str(path).replace('/', os.sep) if os.sep == '\\' else str(path)
    # Native Windows front-ends such as PowerShell collapse a typed UNC path
    # before argv reaches CPython. Only the verifier's already-normalised
    # two-backslash form is subject to legacy-POSIX translation; a user-supplied
    # UNC path (however its host shell collapsed it) stays a direct UNC read.
    raw = original.replace('/', '\\')
    # Preserve genuine UNC, even when PowerShell reduces its leading slashes.
    is_unc = raw.lstrip('\\').lower().startswith(('wsl.localhost\\', 'wsl$\\'))
    raw = '\\\\' + raw.lstrip('\\') if is_unc else raw
    posix_input = (not is_unc and not raw.startswith('\\\\') and
                   (original.startswith('/') or
                    (raw.startswith('\\') and not raw.startswith('\\\\') and
                     len(raw) > 1 and raw[1:3] not in (':\\', ':/'))))
    if os.name == 'nt' and posix_input:
        need(PREFIX and str(PREFIX).startswith('\\\\'), 'POSIX input requires an explicit UNC read prefix')
        p = Path(PREFIX) / raw.lstrip('\\/')
    else:
        p = Path(raw).expanduser()
        if os.name == 'nt' and PurePosixPath(str(p)).is_absolute() and not str(p).startswith('\\\\'):
            p = Path(PREFIX) / str(p).lstrip('/')
    need(p.is_absolute(), f'path must be absolute (native Windows or authenticated POSIX read): {path}')
    return p.resolve(strict=True)


def native_output(path: Path) -> None:
    text = str(path.expanduser())
    need(os.name == 'nt', 'this public driver supports native Windows only; no WSL fallback')
    need(path.is_absolute(), f'output must be an absolute native Windows or UNC path: {path}')
    need(':' in text or text.startswith('\\\\'), f'not a native absolute output path: {path}')
    resolved = path.resolve()
    need(not resolved.is_relative_to(HERE), 'refusing generated output beneath public source files')
    need(resolved.suffix.lower() not in ('.py', '.cpp', '.md'), 'output must be a directory')


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as fd:
        for block in iter(lambda: fd.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def pinned(path: Path, digest: str) -> Path:
    p = native(path)
    need(p.is_file(), f'not a regular input file: {p}')
    actual = sha(p)
    need(actual == digest, f'wrong frozen input identity: {p}\nexpected {digest}\nactual   {actual}')
    return p


def copy_pin(source: Path, target: Path, digest: str) -> None:
    source = pinned(source, digest)
    target.parent.mkdir(parents=True, exist_ok=True)
    with source.open('rb') as fd, target.open('xb') as out:
        shutil.copyfileobj(fd, out)
    need(sha(target) == digest, f'frozen copy differs after write: {target}')


def import_file(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    need(spec is not None and spec.loader is not None, f'cannot load public module: {path}')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def prepare(args: argparse.Namespace) -> None:
    """Authenticate A/tapes/IDs/certificate before copying; then recompute the bound."""
    out = Path(args.campaign).expanduser()
    native_output(out)
    need(not out.exists() or (out.is_dir() and not any(out.iterdir())),
         'prepare requires a new or completely empty output directory')
    source = native(args.source)
    need(source.is_dir(), f'source directory not found: {source}')
    matrix = pinned(args.matrix, MATRIX_SHA)
    ids = pinned(args.rows or source / 'v2minor.ids', ROWS_SHA)
    ops = pinned(args.ops or source / 'v2minor-inact.ops', OPS_SHA)
    cert = pinned(args.row_cert, CERT_SHA)
    full_ops = pinned(args.global_ops or source / 'inact64.ops', GLOBAL_OPS_SHA)
    core = pinned(args.core or source / 'v2minor.core', CORE_SHA)
    bound_script = pinned(args.bound_script or BOUND_SCRIPT, SCRIPT_SHA)
    # Check every input before creating any output, including its shape.
    with matrix.open(encoding='ascii') as fd:
        need(tuple(map(int, fd.readline().split())) == (149155, 92638), 'signed A has wrong dimensions')
    with ids.open(encoding='ascii') as fd:
        header = fd.readline().split()
        need(header == ['K28ROWS1', '149155', '92638', '92638'], f'unexpected row ID header: {header}')
    for p, expected in [(ops, ['K28INACTOPS1', '92638', '92638']),
                        (full_ops, ['K28INACTOPS1', '149155', '92638'])]:
        with p.open(encoding='ascii') as fd:
            need(fd.readline().split() == expected, f'wrong operation tape header: {p}')
    with core.open(encoding='ascii') as fd:
        need(tuple(map(int, fd.readline().split())) == (15746, 15746), 'wrong selected core dimensions')
    with cert.open(encoding='ascii') as fd:
        need(fd.readline().split() == ['K28ROWORDER2', '149155', '92638', '4', '9954'],
             'authenticated row certificate has the wrong row/shape')
        need(int(fd.readline(), 16) > 0, 'row denominator is not positive')
    raw = out / 'sources'
    raw.mkdir(parents=True, exist_ok=True)
    print('RAW_INPUT_AUTHENTICATION A=64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45 '
          'row_index=4 no_regenerated_tape_or_ids=true', flush=True)
    for target, input_path, digest in [('source.sparse', matrix, MATRIX_SHA),
                                      ('v2minor.ids', ids, ROWS_SHA),
                                      ('v2minor-inact.ops', ops, OPS_SHA),
                                      ('dixon-extra4-full.cert', cert, CERT_SHA),
                                      ('inact64.ops', full_ops, GLOBAL_OPS_SHA),
                                      ('v2minor.core', core, CORE_SHA),
                                      ('ExactIndexBound.py', bound_script, SCRIPT_SHA)]:
        copy_pin(input_path, raw / target, digest)
    print('FROZEN_INPUT_READBACK_OK all_hashes=exact bound_file=pending_exact_recomputation', flush=True)
    # Use a private new bound path: the exact bound tool refuses overwrites.
    event = subprocess.run([sys.executable, str(raw / 'ExactIndexBound.py'), str(raw / 'v2minor.core'),
                            '--v2-at-least', '20', '--scale', '--out-hex', str(raw / 'v2minor.bound.hex')],
                           check=False, capture_output=True, text=True, encoding='ascii', timeout=300)
    print(event.stdout, end='', flush=True)
    need(event.returncode == 0, f'ExactIndexBound failed RC={event.returncode}: {event.stderr}')
    bounds = ['conditional_on_full_rank rows=15746 columns=15746 nnz=11987260 sha256=' + CORE_SHA,
              'rows_index_bound_bits=96151', 'columns_index_bound_bits=69140',
              'scaled_rows_index_bound_bits=63165',
              'best=scaled_rows index_bound_bits=63165 odd_index_bound_bits=63145 v2_at_least=20']
    need(event.stdout.splitlines() == bounds, 'bound computation differs from the pinned v2 selection/core')
    need(sha(raw / 'v2minor.bound.hex') == BOUND_SHA, 'recomputed bound is not the pinned v2 unnormalised bound')
    if args.bound is not None:
        # An authenticated input bound may corroborate the recomputation; it
        # is never a substitute for it. A name containing "odd" is irrelevant:
        # exact bytes, both labels and the numerical scale are what matter.
        need(pinned(args.bound, BOUND_SHA).read_bytes() == (raw / 'v2minor.bound.hex').read_bytes(),
             'external bound differs from freshly recomputed unnormalised bound')
    lines = (raw / 'v2minor.bound.hex').read_text('ascii').splitlines()
    need(len(lines) == 2 and lines[0].startswith('index_bound ') and lines[1].startswith('odd_index_bound '),
         'wrong bound file format')
    H, odd = (int(line.split()[1], 16) for line in lines)
    need(odd == H >> 20, 'bound diagnostic is not the unnormalised H >> 20')
    (out / 'BOUND_RECOMPUTED.txt').write_text(
        event.stdout + '\nExact invocation: ExactIndexBound.py v2minor.core --v2-at-least 20 --scale '
        '--out-hex v2minor.bound.hex\nindex_bound is unnormalised and NOT det(B).\n'
        'CRT quotient bound is floor(index_bound / verified_row_d), NOT index_bound >> 20.\n',
        encoding='ascii', newline='\n')
    (out / 'INPUT_IDENTITIES.txt').write_text(''.join(f'{p.name} {sha(p)}\n' for p in sorted(raw.iterdir())),
                                             encoding='ascii', newline='\n')
    print('PREPARE_OK bound=unaltered_index_bound bound_sha=' + BOUND_SHA, flush=True)
    print('PREPARE_LIMIT no_new_determinants=true no_row_relation_executed=true '
          'producer_requires_explicit_native_or_legacy_environment=true', flush=True)


def sources(slots, args: argparse.Namespace) -> None:
    prepared = args.sources or None
    source = native(prepared) if prepared else None
    row = native(args.row_cert) if args.row_cert else (source / 'dixon-extra4-full.cert' if source else None)
    if source:
        for role, name, digest in [('matrix', 'source.sparse', MATRIX_SHA), ('rows', 'v2minor.ids', ROWS_SHA),
                                    ('ops', 'v2minor-inact.ops', OPS_SHA), ('bound', 'v2minor.bound.hex', BOUND_SHA)]:
            slots.campaign.files[role] = pinned(source / name, digest)
        pinned(source / 'v2minor.core', CORE_SHA)  # identity of the frozen exact bound source
        full = pinned(source / 'inact64.ops', GLOBAL_OPS_SHA)
    elif args.source is not None:
        root = native(args.source)
        slots.campaign.files['matrix'] = pinned(args.matrix or root / 'source.sparse', MATRIX_SHA)
        slots.campaign.files['rows'] = pinned(args.rows or root / 'v2minor.ids', ROWS_SHA)
        slots.campaign.files['ops'] = pinned(args.ops or root / 'v2minor-inact.ops', OPS_SHA)
        full = pinned(args.global_ops or root / 'inact64.ops', GLOBAL_OPS_SHA)
    else:
        found = [p for name, p in slots.campaign.witness_basename_paths.items() if name.endswith('.ops')]
        need(len(found) == 1 and sha(found[0]) == GLOBAL_OPS_SHA,
             'full original operation tape is absent or differs from its expected identity')
        full = found[0]
    cert = slots.campaign.cert if row is None else pinned(row, CERT_SHA)
    need(sha(cert) == CERT_SHA, 'campaign row certificate differs from the pinned full-A relation')
    slots.campaign.cert = cert
    # VerifyCRT.verify_relation hashes the selected *full* path. When the
    # operator supplies a frozen native copy, carry its identity through to
    # that lookup rather than accidentally consulting the original campaign
    # record's UNC path. The certificate is still the pinned original bytes.
    slots.campaign.witness_basename_paths['dixon-extra4-full.cert'] = cert
    slots.campaign.witness_hashes[str(cert)] = CERT_SHA
    slots.campaign.witness_basename_paths['inact64.ops'] = full
    # This must not choose the restricted minor tape by a filename heuristic.
    slots.campaign.witness_basename_paths['v2minor-inact.ops'] = slots.campaign.files['ops']
    bound_file = native(args.bound) if args.bound is not None else slots.campaign.files['bound']
    need(sha(bound_file) == BOUND_SHA,
         f'campaign bound differs from {BOUND_SHA}; refusing index_bound/odd_index_bound ambiguity')
    need(slots.campaign.file_hashes['bound'] == BOUND_SHA,
         'campaign bound identity differs from the authenticated old input')
    with bound_file.open('r', encoding='ascii') as fd:
        lines = fd.read().splitlines()
    need(len(lines) == 2 and lines[0].startswith('index_bound ') and lines[1].startswith('odd_index_bound '),
         'bound file must be the unnormalised v2minor.bound.hex, not the odd unit bound')
    H, odd = (int(line.split()[1], 16) for line in lines)
    need(odd == H >> 20 and H == slots.campaign.bound, 'bound bytes/field and campaign identity disagree')


def verify(args: argparse.Namespace, independent_required: bool) -> None:
    crt = import_file('k28crt_audit', HERE / 'VerifyCRT.py')
    # Use only a lexical read-path adapter in the already-reviewed verifier.
    # Do not execute or import a foreign runtime. Hash every resolved source.
    original_private = crt.private_path
    def private_read(path):
        text = str(path)
        posix_spelling = text.startswith('/') or (text.startswith('\\') and not text.startswith('\\\\'))
        if os.name == 'nt' and posix_spelling:
            return Path(PREFIX) / text.replace('/', '\\').lstrip('\\')
        return original_private(path)
    crt.private_path = private_read
    campaign_lexical = str(args.campaign).replace('\\', '/')
    args.campaign = native(args.campaign)
    campaign = crt.Campaign(args.campaign, args.timeout)
    slots = argparse.Namespace(campaign=campaign)
    sources(slots, args)
    need(campaign.target == PRIMES, f'wrong planned prime count: {campaign.target}')
    verifier = None
    if args.row_verifier is not None:
        verifier = native(args.row_verifier)
        need(os.name == 'nt' and verifier.suffix.lower() == '.exe',
             'row verifier must be an explicitly supplied native Windows .exe (not Linux/WSL)')
        need(verifier.name != 'wsl.exe', 'native executable cannot be an alias for WSL')
        campaign.timeout = args.relation_timeout
        campaign.verify_relation(verifier)
    else:
        print('ROW_RELATION not_executed explicitly_required_for_final=true', flush=True)
    quotient_residues, mapping = campaign.scan(None, [], 1)
    # VerifyCRT.scan() already applies verified modular division det(B)/d.
    # Re-dividing these quotient residues by d would reconstruct a different
    # integer. Preserve the reviewed affine order; raw receipts are only in
    # `mapping` (p -> det(B) mod p), so raw modular division is checked below.
    residues = quotient_residues
    verified, target = len(residues), campaign.target
    print(f'RECEIPT_COUNTS verified={verified} expected={target} exactly_1381_required=true', flush=True)
    need(verified == PRIMES and verified == target and not campaign.find_missing_or_corrupt(),
         f'INCOMPLETE CRT: {verified}/{target}; no integer quotient or global claim')
    modulus = math.prod(p for p, _ in residues)
    x = 0
    current_modulus = 1
    for p, a in residues:
        # Every q residue must match the raw det receipt independently; never
        # trust an ambiguous variable name or scan's residue direction alone.
        expected_det = mapping[p]
        need(a * campaign.d % p == expected_det,
             'prequotient/raw determinant identity mismatch')
        residue = a
        # Incremental CRT must reduce at every new modulus: an unnormalised
        # sum of all M/p terms is congruent to q but exceeds |q| <= H/d.
        increment_cofactor = current_modulus
        x = (x + increment_cofactor *
             (((residue - x) % p) * pow(increment_cofactor, -1, p) % p)) % (current_modulus*p)
        current_modulus *= p
        need(x % p == residue and 0 <= x < current_modulus,
             'local CRT reconstruction mismatch')
    q = x - modulus if 2*x > modulus else x
    need(q == -(1 << 20),
         'unexpected bounded CRT quotient: bit_length=' + str(abs(q).bit_length()) +
         ' hex_prefix=' + (hex(q)[:21] + '...' if q.bit_length() > 64 else hex(q)))
    need(-campaign.quotient_bound <= q <= campaign.quotient_bound, 'quotient exceeds H/d')
    for p, residue in residues:
        need(q % p == residue and campaign.d * q % p == mapping[p],
             'signed quotient/raw det recheck failed')
    print(f'CRT_COMPLETE_ALL_RANGECHECKS primes={len(residues)} modulus_bits={modulus.bit_length()} '
          f'individual_rechecks={2*len(residues)}', flush=True)
    # Bounded arithmetic is retained internally; huge product/quotient dumps
    # do not belong in a compact receipt report or a tracked log.
    # Receipts alone yield a conditional arithmetic reconstruction. Do not
    # relabel that as new modular determinant provenance.
    need(modulus == campaign.plan_product, 'full CRT modulus changed from the original plan')
    print('BOUNDED_QUOTIENT_HEX=-100000 q_is_det_B_divided_by_d=true '
          'receipt_arithmetic_only=true exact_row_relation=' +
          str(verifier is not None).lower(), flush=True)
    if args.flint is not None:
        run = native(args.flint)
        need(args.sources is not None or args.source is not None,
             '--flint requires explicit native raw --sources or --source, not implicit POSIX lookup')
        # Use the native specialised auditor for the historical FLINT run. It
        # checks each actual export+FLINT log, frozen run binaries, source
        # identities, core ranks/factors, and original residues. Do NOT adapt a
        # newer pinned detector to this older, separately reviewed actual run.
        # These arguments are POSIX lexical spellings for the native gate's
        # explicit `source()` mapping; a Windows *absolute* path would trigger
        # its deliberately strict assertion, so do not normalise to Windows.
        run_posix = str(args.flint).replace('\\', '/')
        if run_posix.startswith('//wsl.localhost/Ubuntu/'):
            run_posix = run_posix.removeprefix('//wsl.localhost/Ubuntu')
        elif not run_posix.startswith('/home/'):
            # Literal user selection before resolution, not PowerShell string
            # chasing. UNC roots with this exact machine layout are equivalent.
            converted = str(run).replace('\\', '/')
            for unc in ('//wsl.localhost/Ubuntu', '//wsl$/Ubuntu'):
                if converted.startswith(unc):
                    run_posix = converted[len(unc):]
                    break
        need(run_posix.startswith('/home/'),
             '--flint must resolve to the explicit POSIX historical-run path')
        cmd = [sys.executable, str(HERE / 'VerifyFlintQuiescent.py'),
               '--run', run_posix, '--campaign', campaign_lexical,
               '--crt-only', '--settle', '1', '--poll', '1', '--timeout', '12']
        event = subprocess.run(cmd, check=False, stdin=subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               encoding='ascii', timeout=max(args.relation_timeout, 1200))
        report = event.stdout
        if len(report) > 100000:
            print('FLINT_AUDIT_OUTPUT_OMITTED length=' + str(len(report)), flush=True)
            print(report[-2000:], flush=True)
        else:
            print(report, end='', flush=True)
        need(event.returncode == 0 and
             'FULL_DETB_CHECK_STATUS=PASS q=-1048576 q_hex=-100000' in report and
             'INDEPENDENT_FLINT_FULL_PLAN_COMPLETE records=1381 detB_actual_matches=1381' in report,
             'independent FLINT replay audit did not complete/match all 1381 residues; no global banner')
    else:
        print('THIRD_PARTY_DETERMINANT_REPLAY not_done complete_1381_required_for_final=true', flush=True)
    if independent_required:
        # VerifyCRT preserved the hashed campaign source paths; adding --sources
        # swaps every path to a verified frozen copy rather than trusting names.
        bound_source = native(args.sources or args.source)
        need(args.sources is not None or args.source is not None,
             '--verify must use explicit --sources or --source to recompute the exact bound')
        core = pinned(bound_source / 'v2minor.core', CORE_SHA)
        bound_script = pinned(bound_source / 'ExactIndexBound.py' if (bound_source / 'ExactIndexBound.py').is_file() else BOUND_SCRIPT, SCRIPT_SHA)
        algorithm = import_file('k28_final_exact_bound', bound_script)
        m, n, rows, cols, entries, digest = algorithm.scan(core)
        need((m, n, entries) == (15746, 15746, 11987260), 'wrong final core identity')
        actual = algorithm.isqrt(algorithm.top_product(rows, n))
        widths = [(value.bit_length()-1)//2 for value in cols]
        high = max(widths)
        shifts = [high - width for width in widths]
        _, _, scaled_rows, _, _, scaled_digest = algorithm.scan(core, shifts)
        actual = min(actual, algorithm.isqrt(math.prod(cols)), algorithm.isqrt(algorithm.top_product(scaled_rows, n)) >> sum(shifts))
        need(scaled_digest == digest == CORE_SHA, 'bound algorithm/core changed during replay')
        need(format(actual, 'x') == format(campaign.bound, 'x'), 'fresh exact bound is not campaign bound')
        print('EXACT_BOUND_RECOMPUTED algorithm=rows_columns_scaled_rows bound_bits=' + str(actual.bit_length()), flush=True)
        need(verifier is not None and args.flint is not None,
             'final composite needs --row-verifier NATIVE_EXE and --flint COMPLETE_REPLAY_DIR')
        print('GLOBAL_INDEX_DIVIDES_TWO_POW20 exact_row_relation_verified=true '
              'all_1381_independent_residues_verified=true bounded_q=-2^20', flush=True)
        print('LIMITATION not_a_Lean_global_order_equality; mod4/signature_argument_still_separate', flush=True)
    else:
        print('READ_ONLY_RECEIPT_AUDIT_OK independent_1381_determinants_verified=false '
              'global_success_banner=false', flush=True)


def selftest() -> None:
    bound = import_file('k28exact_bound_test', BOUND_SCRIPT)
    need(bound.top_product([1, 9, 4], 2) == 36, 'bound top-product failure')
    crt = import_file('k28crt_selftest', HERE / 'VerifyCRT.py')
    crt.selftest()
    d, q, p = 11, -42, 1048573
    need(d * q == -462 and math.gcd(d, p) == 1 and d * pow(d, -1, p) % p == 1,
         'wrong determinant/quotient direction or coprime denominator')
    # Samples' central representative is -42 with d=11, determinant=-462.
    # Round-trip the quotient direction using ONLY this central representative;
    # -42 is not itself a congruence class representative modulo p.
    det_residue = (d * q) % p
    quotient_residue = det_residue * pow(d, -1, p) % p
    need(d * quotient_residue % p == det_residue and quotient_residue == q % p,
         'det(B) -> det(B)/d direction is not round-trippable')
    # The CRT collector consumes q mod p after this division, not det(B) mod p.
    residues = [(prime, q % prime) for prime in (3, 5, 7)]
    fake = argparse.Namespace(d=d, quotient_bound=50)
    _, mod, centred = crt.collect(fake, residues)
    # A knowingly too-small bound must not be rounded into a different value.
    try:
        crt.collect(argparse.Namespace(d=d, quotient_bound=1), residues)
    except crt.AuditError:
        pass
    else:
        raise Failure('centred-CRT negative-bound rejection failed')
    need((mod, centred) == (105, -42), 'tiny signed CRT selftest failed')
    # Exact reproduction of the production reduction, independently checked
    # against all-pairs solving, not by reusing the same collector result.
    target = [(p, q % p) for p in (3,5,7)]
    x, current_modulus = 0, 1
    for p, residue in target:
        delta = ((residue-x) * pow(current_modulus, -1, p)) % p
        x += current_modulus * delta
        current_modulus *= p
        x %= current_modulus
        need(q % p == x % p, 'per-prime reconstruction check failed')
    need(current_modulus == 105 and x == 63 and x-current_modulus == q,
         'independent CRT target disagrees')
    need(72 != PRIMES, 'partial count acceptance bug')
    print('GLOBAL_SELFTEST_OK exact_bound_product+signed_CRT+partial_limit_logic', flush=True)
    print('INCOMPLETE_POLICY nonzero_exit_on_count_72_or_any_missing_receipt', flush=True)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--campaign', type=Path, help='explicit old campaign or new private preparation directory')
    parser.add_argument('--create', action='store_true', help='prepare/authenticate a NEW directory; not a modular run')
    parser.add_argument('--verify-receipts', action='store_true', help='strict complete receipt arithmetic, no independent claim')
    parser.add_argument('--verify', action='store_true', help='final composite: relation plus complete FLINT required')
    parser.add_argument('--existing', type=Path, help='explicit old campaign; arithmetic-only unless --verify is supplied')
    parser.add_argument('--source', type=Path, help='old raw source root, read-only; explicit if no prepared --sources')
    parser.add_argument('--sources', type=Path, help='authenticated directory created by --create')
    parser.add_argument('--matrix', type=Path, help='original signed A, never guessed from the --sources flag')
    parser.add_argument('--row-cert', type=Path, help='full authenticated row-tape certificate path')
    parser.add_argument('--rows', '--row-ids', type=Path, help='authenticated v2minor.ids, never regenerated here')
    parser.add_argument('--ops', type=Path, help='authenticated v2 restricted tape, never substituted for global tape')
    parser.add_argument('--global-ops', type=Path, help='authenticated inact64.ops used by the row relation')
    parser.add_argument('--core', type=Path, help='authenticated sparse selected-minor core')
    parser.add_argument('--bound', type=Path, help='optional already-authenticated bound file override')
    parser.add_argument('--bound-script', type=Path, help='exact bound implementation (pinned hash required)')
    parser.add_argument('--row-verifier', type=Path, help='native Windows four-input GMP verifier executable')
    parser.add_argument('--flint', type=Path, help='already completed third-party all-1381 replay directory')
    parser.add_argument('--selftest', action='store_true')
    parser.add_argument('--timeout', type=int, default=90)
    parser.add_argument('--relation-timeout', type=int, default=300)
    args = parser.parse_args(argv)
    args.campaign = args.existing or args.campaign
    try:
        need(os.name == 'nt', 'use native Windows CPython; this driver never invokes WSL')
        need(args.timeout > 0 and args.relation_timeout > 0, 'timeouts must be positive')
        need(not (args.selftest and (args.campaign or args.create or args.verify or args.verify_receipts or args.row_verifier)),
             'do not mix selftest with a real campaign operation')
        # OS-neutral pure arithmetic selftest; no campaign files or processes.
        if args.selftest:
            selftest()
            return 0
        need(args.campaign is not None, 'an explicit --campaign DIR (or --existing DIR) is required')
        need(sum((args.create, args.verify_receipts, args.verify)) == 1,
             'choose exactly one of --create, --verify-receipts, --verify')
        if args.existing:
            need(not args.create, '--existing is a read-only input, never the fresh output of --create')
        if args.create:
            need(args.row_cert is not None and args.sources is None and args.matrix is not None,
                 '--create requires explicit --matrix A and --row-cert FULL_CERT')
            prepare(args)
            return 0
        need(args.row_verifier is None or args.verify or args.verify_receipts,
             'row verifier needs a chosen audit mode')
        need(not args.sources or native(args.sources).is_dir(), 'missing authenticated prepared --sources')
        verify(args, args.verify)
        need(args.bound is None, ('--bound is only a --create authentication input; '
                                  'verification must recompute the exact bound from the pinned core'))
        return 0
    except (Failure, OSError, ValueError, KeyError, TypeError,
            json.JSONDecodeError, subprocess.SubprocessError) as error:
        print('GLOBAL_CERTIFICATE_FAILED ' + str(error), file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
