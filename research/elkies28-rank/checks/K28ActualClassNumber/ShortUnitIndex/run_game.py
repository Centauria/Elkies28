"""Optional end-to-end driver: FULL fresh base then searches then exact replay.

By default, --short-output freshly runs the entire base; alternatively, an
explicitly supplied --public full base is replayed against fresh new searches.
No stored log, manifest, or previous private q answer is substituted. On a POSIX
caller set K28_PYTHON312 to the actual CPython 3.12 and K28_GP to native PARI
2.18.1, or pass --gp; Windows normally invokes this script with .venv Python.
Only q searches have time ceilings; the external base replay gets full time.
"""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys

from common import HERE, require_interpreter, replay_base_full


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--short-output", type=Path,
                        help="NEW directory for freshly running full ShortUnitCertificate; the default full chain")
    parser.add_argument("--run", type=Path, required=True,
                        help="required NEW private bounded-search directory")
    parser.add_argument("--output", type=Path, required=True,
                        help="required NEW private verifier report directory")
    parser.add_argument("--gp", type=Path, help="native PARI/GP 2.18.1 (or K28_GP)")
    inputs.add_argument("--public", type=Path,
                        help="explicit prior full base, skipping fresh base but retaining fresh new characters")
    args = parser.parse_args()
    require_interpreter()
    if args.short_output is not None:
        replay_base_full(args.short_output, args.gp)
    flags = (["--short-output", args.short_output] if args.short_output is not None else
             ["--public", args.public])
    if args.short_output is not None:
        print("FRESH_BASE_REPLAY_PASSED; starting standard bounded q search", flush=True)
    else:
        print("EXPLICIT_PUBLIC_BASE; fresh new bounded q search (not a fresh full-unit valuation verification)", flush=True)
    command = [sys.executable, "-B", str(HERE / "SelectAndRun.py"),
               *map(str, flags), "--output", str(args.run)]
    environment = __import__("os").environ.copy()
    environment.pop("PYTHONOPTIMIZE", None)
    environment.pop("PYTHONPATH", None)
    rc = subprocess.run(command, check=False, env=environment).returncode
    if rc != 0:
        print("PRODUCER_CHARACTERS_NOT_ACCEPTED; retained partial receipt remains private and is not final evidence", file=sys.stderr)
        verify_command = [sys.executable, "-B", str(HERE / "VerifyBoundedSaturation.py"),
                          "--run", str(args.run), *flags, "--output", str(args.output)]
        subprocess.run(verify_command, check=False, env=environment)
        parser.exit(rc, f"producer return code {rc}; no bounded-saturation conclusion\n")
    verify_command = [sys.executable, "-B", str(HERE / "VerifyBoundedSaturation.py"),
                      "--run", str(args.run), *flags, "--output", str(args.output)]
    return subprocess.run(verify_command, check=False, env=environment).returncode


if __name__ == "__main__":
    raise SystemExit(main())
