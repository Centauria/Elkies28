"""Compile a generated Lean build plan with bounded per-process memory and jobs.

Defaults to the two-leaf smoke plan. Replaying all modules of a full character
requires the explicit --allow-full flag. Source generation is a separate step.
"""

from argparse import ArgumentParser
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import file_digest
from pathlib import Path
from time import perf_counter
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
DEFAULT_PLAN = HERE / "generated-tree-110-smoke002" / "build_plan.json"
DEFAULT_DEPS = Path("D:/Spaces/Lean/F2_rank_LB/materials/Elkies28LinearCertMaterials/OUTPUT/DEPS")
CORES = ["K28NormCertCore", "K28NormCertTree"]
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


def read_plan(path):
    spec = json.loads(path.read_text(encoding="utf-8"))
    seen = set(CORES)
    for entry in spec["modules"]:
        name = entry["module"]
        if not MODULE.fullmatch(name) or name in seen or entry["source"] != name + ".lean":
            raise ValueError(f"Invalid/duplicate module: {entry}")
        if not set(entry["dependencies"]) <= seen:
            raise ValueError(f"Non-topological build plan at {name}")
        seen.add(name)
    return spec


def sha256(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def compiler(args, build, log_dir):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, (
        build,
        HERE.parent / "local-replay" / "norm-parity",
        HERE.parent / "local-replay" / "independence-20261206-092908" / "build",
    )))
    command = ["lake", "--dir", str(args.deps), "env", "lean",
               f"--memory={args.memory_mib}", f"--threads={args.lean_threads}"]

    def compile_module(module, source):
        # Only an atomically written, matched receipt licenses resuming. An
        # orphaned OLEAn/log after power loss is always rebuilt, never trusted.
        olean = build / f"{module}.olean"
        logfile = log_dir / f"{module}.log"
        # Keep a single, uniquely owned log. The matched receipt, not a rename
        # of the text log, atomically certifies completion. This also avoids
        # replacing an existing Windows log that an antivirus or viewer locked.
        receipt = build / f"{module}.verified.json"
        expected = {"module": module, "source_sha256": sha256(source),
                    "lean": os.environ.get("K28_CERT_LEAN", "4.36.0")}
        if olean.is_file() and receipt.is_file():
            try:
                record = json.loads(receipt.read_text(encoding="utf-8"))
                valid = (all(record.get(k) == v for k, v in expected.items())
                         and record.get("olean_sha256") == sha256(olean)
                         and record.get("log_sha256") == sha256(logfile)
                         and record.get("exit_status") == 0)
            except (OSError, ValueError):
                valid = False
            if valid:
                print(f"{module}: reused matched successful compilation", flush=True)
                return True
        start = perf_counter()
        partial_olean = build / f"{module}.partial.olean"
        partial_olean.unlink(missing_ok=True)
        invocation = command + [f"--root={source.parent}", "-o", str(partial_olean), str(source)]
        with logfile.open("wb", buffering=0) as log:
            log.write((subprocess.list2cmdline(invocation) + "\n").encode("utf-8"))
            result = subprocess.run(invocation, env=env, stdout=log, stderr=subprocess.STDOUT, check=False)
            ok = result.returncode == 0 and partial_olean.is_file() and partial_olean.stat().st_size > 0
            if ok:
                # A declaration-level error normally gives a nonzero exit. Keep
                # any unexpected sorryAx explicit in the receipt and log.
                log_text = logfile.read_text(encoding="utf-8", errors="replace")
                ok = "sorryAx" not in log_text and "error:" not in log_text
            # Publish the artifact only after the process returned. A crash
            # before the receipt is written leaves the olean ineligible for resume.
            if partial_olean.is_file():
                os.replace(partial_olean, olean)
            ok = ok and olean.is_file()
            if ok:
                artifact = olean.stat().st_size
                record = dict(expected, exit_status=0,
                              olean_sha256=sha256(olean), log_sha256=sha256(logfile),
                              seconds=round(perf_counter() - start, 3), olean_bytes=artifact)
                temporary_receipt = build / f"{module}.verified.json.tmp"
                temporary_receipt.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
                os.replace(temporary_receipt, receipt)
            else:
                artifact = olean.stat().st_size
                receipt.unlink(missing_ok=True)
        status = f"{module}: exit={result.returncode} seconds={perf_counter() - start:.3f} olean_bytes={artifact}"
        print(f"{status} log={logfile}", flush=True)
        return ok

    return compile_module


def compile_plan(entries, source_dir, compile_module, jobs):
    done = set(CORES)
    queue = list(entries)
    running = {}
    failed = False
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        while queue or running:
            if not failed:
                for entry in queue[:]:
                    if len(running) == jobs:
                        break
                    if set(entry["dependencies"]) <= done:
                        future = executor.submit(compile_module, entry["module"], source_dir / entry["source"])
                        running[future] = entry["module"]
                        queue.remove(entry)
            if not running:
                if failed:
                    return False
                raise ValueError("Unresolvable Lean module dependency")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                module = running.pop(future)
                if future.result():
                    done.add(module)
                else:
                    failed = True
    return not failed


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, default=DEFAULT_PLAN)
    parser.add_argument("--deps", type=Path, default=DEFAULT_DEPS)
    parser.add_argument("--jobs", type=int, default=1, help="Concurrent Lean processes (default 1)")
    parser.add_argument("--memory-mib", type=int, default=8192, help="Lean's own per-process memory limit")
    parser.add_argument("--lean-threads", type=int, default=1)
    parser.add_argument("--max-modules", type=int, help="Stop after the first N candidate modules")
    parser.add_argument("--allow-full", action="store_true")
    parser.add_argument("--build-dir", type=Path)
    parser.add_argument("--reuse-cores", action="store_true",
                        help="Place cores in the same resumable build; they still need matched receipts")
    args = parser.parse_args()
    if args.jobs < 1 or args.memory_mib < 1 or args.lean_threads < 1 or (args.max_modules is not None and args.max_modules < 1):
        parser.error("Concurrency, memory, threads and max-modules must be positive")
    plan = args.plan.resolve()
    spec = read_plan(plan)
    entries = spec["modules"][:args.max_modules]
    if spec["summary"]["chunks"] == 158 and len(entries) == len(spec["modules"]) and not args.allow_full:
        parser.error("Full replay requires --allow-full; use --max-modules 1 to sample a full-plan shard")
    if not args.reuse_cores:
        # The default deliberately shares no cores with another full graph.
        build = (args.build_dir or plan.parent / "build-resumable").resolve()
    else:
        build = (args.build_dir or plan.parent / "build").resolve()
    log_dir = build / "logs"
    log_dir.mkdir(parents=True, exist_ok=True)
    compile_module = compiler(args, build, log_dir)
    start = perf_counter()
    for core in CORES:
        if not compile_module(core, HERE / f"{core}.lean"):
            return 1
    passed = compile_plan(entries, plan.parent, compile_module, args.jobs)
    print(f"replay {'passed' if passed else 'failed'}; modules={len(entries)} seconds={perf_counter() - start:.3f}", flush=True)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
