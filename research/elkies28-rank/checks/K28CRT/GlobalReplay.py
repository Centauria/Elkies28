#!/usr/bin/env python3
"""Native-Windows global CRT replay; explicitly no WSL process or fallback.

Forwards to GlobalCertificate.py, optionally builds NativeRowVerifier with the
public native GMP builder, and otherwise only creates prepared source bundles.
No production campaign is launched. Extra options use ``-- --flint ABS_PATH``.
"""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--selftest', action='store_true')
    ap.add_argument('action', choices=('create', 'receipts', 'verify', 'production-plan'), nargs='?')
    ap.add_argument('--out', type=Path)
    ap.add_argument('--existing', type=Path)
    ap.add_argument('--source', type=Path)
    ap.add_argument('--sources', type=Path)
    ap.add_argument('--matrix', type=Path)
    ap.add_argument('--row-cert', type=Path)
    ap.add_argument('--row-verifier', type=Path)
    ap.add_argument('--gmp-dll', type=Path)
    ap.add_argument('--build-row-verifier', type=Path)
    args, extra = ap.parse_known_args(argv)
    try:
        if args.selftest:
            if args.action or extra or args.build_row_verifier:
                raise RuntimeError('selftest is exclusively arithmetic; no campaign is mixed into it')
            # Same process/imports used by the native entry.  The tiny arithmetic
            # selftest is host OS neutral; only host-native campaign operations
            # are restricted below.  This does not launch a Linux production job.
            sys.dont_write_bytecode = True
            import importlib.util
            spec = importlib.util.spec_from_file_location('k28_global_selftest', HERE / 'GlobalCertificate.py')
            if spec is None or spec.loader is None:
                raise RuntimeError('cannot locate the arithmetic selftest')
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            module.selftest()
            return 0
        if os.name != 'nt':
            raise RuntimeError('campaign operations are native Windows only; shell selftest starts no WSL job')
        if args.action is None:
            ap.error('choose an action, or --selftest')
        row = args.row_verifier
        if args.build_row_verifier:
            if row:
                raise RuntimeError('do not provide both build-row-verifier and row-verifier')
            if args.gmp_dll:
                if not args.gmp_dll.is_file():
                    raise RuntimeError('GMP DLL is absent: ' + str(args.gmp_dll))
                os.environ['PATH'] = str(args.gmp_dll.resolve().parent) + os.pathsep + os.environ.get('PATH', '')
            cmd = [sys.executable, str(HERE / 'BuildNativeGmp.py'), '--build-dir', str(args.build_row_verifier)]
            if args.gmp_dll:
                cmd += ['--dll', str(args.gmp_dll)]
            subprocess.run(cmd, check=True)
            row = (args.build_row_verifier / 'native-row-verify.exe').resolve(strict=True)
        if args.action == 'production-plan':
            print('LEGACY_POSIX_PRODUCTION_RECIPE_NO_EXECUTION')
            print('# This is a dry-run recipe for source review. No Windows/WSL job was launched.')
            print('# Verify raw authentication/bound using GlobalReplay.py create first.')
            print('# choose EXACT_BLOCKED_DET (A PRIME 128 v2minor.ids v2minor-inact.ops 112)')
            print('# crt_minor.py init WORKDIR A v2minor.bound.hex ENGINE --rows ROWS --ops OPS --panel 128 --slab 112')
            print('# the historical crt_campaign.py --verify expects a PrivateDixon wrapper, NOT native-row-verify.exe')
            print('# crt_campaign.py plan WORKDIR --row-order CERT GLOBAL_OPS LEGACY_WRAPPER --lanes 8')
            print('# crt_campaign.py run WORKDIR --limit N')
            print('# independently audit after the operator explicitly completes a campaign.')
            print('NO_PRIME_RUN_STARTED')
            return 0
        target = args.out if args.action == 'create' else args.existing
        if target is None or (args.out is not None and args.action != 'create'):
            raise RuntimeError('create requires --out; audit/replay requires --existing')
        cmd = [sys.executable, str(HERE / 'GlobalCertificate.py'), '--campaign', str(target),
               {'create': '--create', 'receipts': '--verify-receipts', 'verify': '--verify'}[args.action]]
        for value, key in ((args.source, '--source'), (args.sources, '--sources'),
                           (args.matrix, '--matrix'), (args.row_cert, '--row-cert'),
                           (row, '--row-verifier')):
            if value is not None:
                cmd += [key, str(value)]
        cmd += extra
        completed = subprocess.run(cmd, check=False, stdin=subprocess.DEVNULL)
        return completed.returncode
    except (RuntimeError, OSError, subprocess.SubprocessError) as error:
        print('GLOBAL_REPLAY_FAILED ' + str(error), file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
