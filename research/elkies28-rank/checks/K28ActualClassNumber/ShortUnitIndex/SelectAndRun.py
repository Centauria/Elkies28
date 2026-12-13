"""Select split primes and run finite-field character SEARCHES, not a unit theorem.

The audited private SelectAndRun.py is copied and adapted to the public source
location. It never manufactures a full ShortUnitCertificate replay. Pass an
already freshly obtained and separately reviewed base with --short-output, or
an explicitly caller-supplied replay with its document name using --public.
A --public run never infers that earlier documents are true, or that I=1.
Run VerifyBoundedSaturation.py independently on the resulting private run.
"""
from __future__ import annotations

from argparse import ArgumentParser
from datetime import datetime, timezone
import math
from pathlib import Path
import re
import subprocess
import sys
import time

from common import (ARCHIVE, ROOT, SHORT, ENGINE, EXPANDED_SHA, EXPECTED_OLD, OLD_PRIMES,
                    PAIR_SHA, require_interpreter, prerequisites,
                    resolve_base, sha, public_relative, input_bytes, source_digest,
                    store_json)

sys.path.insert(0, str(ENGINE.parent))
import residue_saturation as rs


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def prime(n: int) -> bool:
    return 2 <= n and all(n % d for d in range(2, math.isqrt(n) + 1))


def find_q(p: int, after: int = 0):
    """Search by exact 32-bit trial division and exact polynomial split roots."""
    if not 3 < p <= 151 or not prime(p):
        raise ValueError("each SEARCH prime must be an odd prime >3 (the public base handles <=29)")
    step = math.lcm(12, p)
    q_min = 1_000_000_001
    q = ((q_min - 1) // step + 1) * step + 1
    trials = []
    while q <= after:
        q += step
    while q <= min((2**32) - 1, 2_000_000_000):
        assert q % (12 * p) == 1
        if not rs.is_prime_proven_32(q):
            trials.append({"q": q, "result": "composite_by_exact_trial_division"})
            q += step
            continue
        roots = rs.split_distinct_roots(q)
        if roots is None:
            trials.append({"q": q, "result": "prime_but_not_totally_split",
                           "primality": "exact_trial_division"})
            q += step
            continue
        assert len(roots) == 3
        assert all((r**3 + rs.A*r + rs.C) % q == 0 for r in roots)
        rebuilt = [1]
        for r in roots:
            rebuilt = rs.mulmod(rebuilt, [(-r) % q, 1], q)
        assert rebuilt == [x % q for x in rs.H_INT]
        return q, roots, trials
    raise RuntimeError(f"q search limit reached for p={p}; no finite-field success or saturation failure is inferred")


def check_base(base: Path, expanded: Path) -> list[Path]:
    """Guard only base witness bytes and markers; verify checks all characters afresh."""
    if sha(expanded) != EXPANDED_SHA:
        raise RuntimeError(f"expanded short weights do not match canonical source: {expanded}")
    input_entries = input_bytes()
    for name, raw in input_entries.items():
        candidate = base / "input-data" / name
        if not candidate.is_file() or candidate.read_bytes() != raw:
            raise RuntimeError(f"base input is not the sealed three-file input: {candidate}")
    receipts = []
    for index, (q, primes) in zip((6,7,8), zip((1000001137,1003242241,1003806481), EXPECTED_OLD, strict=True), strict=True):
        receipt = base / f"{index:02d}-residues-{q}.txt"
        if not receipt.is_file():
            raise RuntimeError(f"missing base receipt, not a projective-character failure: {receipt}")
        text = receipt.read_text(encoding="ascii")
        match = re.search(r"saturation_primes=([0-9,]+)", text)
        if match is None or tuple(map(int, match.group(1).split(","))) != primes:
            raise RuntimeError(f"base receipt does not test the intended primes: {receipt}")
        pair = receipt.with_suffix("") / "pair.txt"
        if not pair.is_file() or sha(pair) != PAIR_SHA:
            raise RuntimeError(f"base pair does not match the sealed pair: {pair}")
        receipts.append(receipt)
    for name in ("raw-unit-input.txt", "04-finite-places.txt", "05-dyadic.txt"):
        if not (base / name).is_file():
            raise RuntimeError(f"separately obtained full base replay lacks {base/name}")
    return receipts


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--short-output", type=Path,
        help="already freshly produced and reviewed full ShortUnitCertificate output (required by default)")
    inputs.add_argument("--public", type=Path,
        help="explicit use of a previously obtained full base replay under that caller-supplied path")
    parser.add_argument("--expanded", type=Path,
        help="canonical expanded.hex explicitly supplied from that same fresh base")
    parser.add_argument("--output", type=Path, required=True,
        help="NEW PRIVATE output directory; no --public means no reuse of old short-unit output")
    parser.add_argument("--min-prime", type=int, default=31)
    parser.add_argument("--max-prime", type=int, default=151,
        help="largest new prime to SEARCH; default 151 is only a bounded character cutoff")
    parser.add_argument("--total-seconds", type=float, default=600)
    parser.add_argument("--per-q-seconds", type=float, default=90)
    parser.add_argument("--max-q-attempts-per-prime", type=int, default=3)
    args = parser.parse_args()
    require_interpreter()
    if getattr(args, "public", None) is not None and args.expanded is not None:
        parser.error("with --public, name the matching full base directory; do not use a differently cached --expanded")
    if args.min_prime < 31 or args.max_prime < args.min_prime:
        parser.error("prime SEARCH interval must be within new odd prime indices starting at 31")
    # Exact HR and subgroup LU give a class-multiplier/index ratio bound.
    # This is specifically NOT an upper index ceiling, so larger primes remain.
    base_argument = args.short_output if args.short_output is not None else args.public
    base, expanded = resolve_base(base_argument, args.expanded if args.short_output is not None else None)
    base_receipts = check_base(base, expanded)
    targets = [p for p in range(args.min_prime, args.max_prime + 1) if prime(p)]
    if not targets or any(p in OLD_PRIMES for p in targets):
        parser.error("SEARCH primes must be new primes not already in the base")
    if any(p > 151 for p in targets):
        raise ValueError("151 is only the fixed search cutoff of this bounded component; larger primes remain unaddressed")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    (out / "receipts").mkdir()
    plan = {
        "kind": "K28_SHORT_UNIT_PROJECTIVE_CHARACTER_SEARCH_v1_NOT_A_BOUNDED_PROOF",
        "START_UTC": utc(), "python": sys.version,
        "source_sha256": source_digest(),
        "base": {name: sha(base / name) for name in ("raw-unit-input.txt", "04-finite-places.txt", "05-dyadic.txt")},
        "base_expanded_sha256": EXPANDED_SHA,
        "base_receipts": [f"base-residues-{q}.txt" for q in (1000001137,1003242241,1003806481)],
        "base_source": public_relative(base) if base.is_relative_to(ROOT) and ".scratch" not in base.parts else
                       "caller-supplied private complete base replay; bytes retained only through required checks",
        "input_archive": ARCHIVE.name, "prerequisites": prerequisites(args.max_prime),
        "scope": {"characters_are_checked_independently_by_verifier": True,
                  "character_cutoff_151_still_requires_complete_coverage": True,
                  "this_is_not_an_index_upper_bound": True,
                  "warning": "only genuine short units with external valuation checker and p saturation; not fundamental until global unit lattice is proved"},
        "limits": {"wall_seconds": args.total_seconds, "per_q_seconds": args.per_q_seconds,
                   "q_attempts_per_prime": args.max_q_attempts_per_prime,
                   "q_min": 1_000_000_001, "q_max": 2_000_000_000},
        "results": [], "acceptance": "no I=1, regulator or class-number conclusion from q search alone",
    }
    # base receipts are loaded by verifier relative to --short-output/--public again;
    # no producer log is presented as evidence that earlier external checks are true.
    plan["base_receipt_names"] = [p.name for p in base_receipts]
    store_json(out / "plan.json", plan)
    started = time.monotonic()
    print(f"START_UTC {plan['START_UTC']} SEARCH_PRIMES={targets} NO_BOUND_CLAIM=True", flush=True)
    for p in targets:
        before, completed = 0, False
        for attempt in range(args.max_q_attempts_per_prime):
            remaining = args.total_seconds - (time.monotonic() - started)
            if remaining <= 0:
                raise TimeoutError("search wall budget exhausted; no completed prime coverage is claimed")
            q, roots, trials = find_q(p, after=before)
            before = q
            outcome = {"p": p, "q": q, "roots": roots, "q_search_trials": trials,
                       "attempt": attempt + 1, "started_utc": utc(), "status": "no_receipt_yet"}
            stem = f"p{p:08d}-q{q}-attempt{attempt+1}"
            relative_receipt = Path("receipts") / (stem + ".txt")
            receipt = out / relative_receipt
            child_dir = receipt.with_suffix("")
            command = [sys.executable, "-B", str(SHORT / "residue_extension.py"), str(q), str(p),
                       "--source", str(expanded), "--raw", str(base / "input-data/RelationInput.txt"),
                       "--output", str(child_dir)]
            t0 = time.monotonic()
            process = None
            error_path = receipt.with_suffix(".stderr.txt")
            try:
                with receipt.open("x", encoding="ascii", newline="\n") as stdout, error_path.open("x", encoding="ascii", newline="\n") as stderr:
                    environment = dict(__import__("os").environ)
                    environment.pop("PYTHONOPTIMIZE", None)
                    environment.pop("PYTHONPATH", None)
                    process = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=stdout,
                        stderr=stderr, cwd=out, env=environment)
                    rc = process.wait(timeout=min(args.per_q_seconds, remaining))
                outcome["pid"] = process.pid
                outcome["returncode"] = rc
            except subprocess.TimeoutExpired:
                process.kill(); process.wait()
                outcome["status"] = "timeout_NOT_a_saturation_failure"
            except Exception as error:
                if process is not None and process.poll() is None:
                    process.kill(); process.wait()
                outcome["status"] = "launcher_error_NOT_a_saturation_failure"
                outcome["error"] = repr(error)
            outcome["elapsed_seconds"] = time.monotonic() - t0
            outcome["receipt"] = relative_receipt.as_posix()
            outcome["stderr"] = error_path.relative_to(out).as_posix()
            if receipt.exists():
                outcome["receipt_sha256"] = sha(receipt)
                text = receipt.read_text(encoding="ascii")
                terminal = f"EXPECTED_END_MARKER RESIDUE_SATURATION_COMPLETE q={q} saturation_primes={p} "
                pair = child_dir / "pair.txt"
                if (outcome.get("returncode") == 0 and text.rstrip().splitlines()[-1].startswith(terminal)
                        and pair.is_file() and sha(pair) == PAIR_SHA
                        and "NOT_YET full_saturation full_regulator unit_index classNumber ordinary_generation" in text):
                    outcome["status"] = "COMPLETE_CHARACTER_RUNNING_PENDING_INDEPENDENT_REPLAY"
                    completed = True
                else:
                    outcome["status"] = "NO_COMPLETE_CHARACTER_NOT_AN_EXCLUSION"
                    skip = re.findall(r"^Q_SKIPPED_ALL_RAW_FACTORS_MUST_BE_NONZERO q=(\d+)$", text, flags=re.MULTILINE)
                    if outcome.get("returncode") == 2 and skip == [str(q)] and "Q_PRIME_TRIAL_DIVISION_PROVEN" in text:
                        outcome["status"] = "UNUSABLE_Q_NOT_A_SATURATION_FAILURE"
            else:
                outcome["status"] = "NO_RECEIPT_NOT_AN_EXCLUSION"
            plan["results"].append(outcome)
            store_json(out / "plan.json", plan)
            print(f"ATTEMPT p={p} q={q} rc={outcome.get('returncode')} status={outcome['status']} seconds={outcome['elapsed_seconds']:.3f}", flush=True)
            if completed:
                break
        if not completed:
            raise RuntimeError(f"p={p} produced no complete character; coverage false, not a mathematical failure")
    plan["source_unchanged"] = source_digest() == plan["source_sha256"]
    plan["END_UTC"] = utc()
    store_json(out / "plan.json", plan)
    print(f"SOURCE_UNCHANGED {plan['source_unchanged']}", flush=True)
    print("PRODUCER_CHARACTER_SEARCHES_RETURNED pending independent replay", flush=True)
    print("NOT full saturation, exact index, fundamental units, true regulator, class number or hrows; 151 is only a search cutoff", flush=True)
    print(f"OUTPUT {out}", flush=True)
    if not plan["source_unchanged"]:
        raise RuntimeError("public sources changed during q searches; do not combine this run")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
