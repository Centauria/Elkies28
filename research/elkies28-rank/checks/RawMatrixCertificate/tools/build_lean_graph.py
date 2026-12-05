"""Clean, bounded Lean builds from the Elkies28LinearCertMaterials package root.

Plan a proof and its imports without running Lean or writing build/log files:
    uv run --offline --no-project --python 3.12.14 python -I OUTPUT/SCRIPTS/build_lean_graph.py --source OUTPUT/SOURCE_COMPLETE --plan FinalExportAudit

For a build, drop --plan and supply fresh, separate --build and --logs paths
with existing parents. All project artifacts go under a single build root:
Lean resolves *first components* of imports, not individual files across roots.
Keep the source tree fixed throughout the run. To extend a successful build in
the same root, use --extend-from pointing to that run's run.jsonl and choose a
superset of its dependency closure. This verifies every inherited source and
artifact before any new Lean process starts. The original root starts empty.
Use one unquoted ASCII module name per import line in the Lean header; the graph does not elaborate commands
or read Lake configuration. For a proof audit, explicitly target the audit
module and inspect its metered #print axioms output (a successful build is not
an axiom audit).
"""

import argparse
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass
from datetime import UTC, datetime
from graphlib import TopologicalSorter
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from threading import Event


PACKAGE = Path(__file__).resolve().parents[2]
DEPS = PACKAGE / "OUTPUT/DEPS"
METER = PACKAGE / "OUTPUT/SCRIPTS/meter.py"
# OUTPUT/SCRIPTS/build_lean.ps1 and OUTPUT/REPRO/13_dependency_lock.log.
TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
LEAN_SHA = "f567cc855e5f8006f65076bc813711d581edbae54f1d1d138462e7114351b532"
MATHLIB_COMMIT = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LOCK_SHA = "092dd8b788bf0f0b3bf750c9d2ecfbf0acfc821d536ff72ce07185a094870a3c"
DEPENDENCY_ASSET_SHAS = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "3fbd08e416017efdbe3565f75c828448d67ad5fdda8cff90dde5fbe35ee3e53f",
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean":
        "363d54c52d97d4862ef130b874519053f6f5da4095f1b825bf6d9cd8063ebee5",
}
NAME_PATTERN = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
NAME = re.compile(NAME_PATTERN)
IMPORT = re.compile(rf"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?({NAME_PATTERN})")
IMPORT_START = re.compile(r"(?:(?:public|meta)\s+)*import(?:\s|$)")
COMMENT_START = re.compile(r"--|/-")
BLOCK_DELIMITER = re.compile(r"/-|-/")


@dataclass(frozen=True)
class Module:
    source: Path
    sha256: str
    size: int
    local: tuple[str, ...]
    external: tuple[str, ...]


def module_path(root, name, suffix):
    return root.joinpath(*name.split(".")).with_suffix(suffix)


def import_lines(data, source):
    """Read one unquoted dotted module name per header import line."""
    depth = 0
    with io.TextIOWrapper(io.BytesIO(data), encoding="utf-8-sig") as lines:
        for number, line in enumerate(lines, 1):
            parts = []
            offset = 0
            doc = False
            while offset < len(line):
                marker = (BLOCK_DELIMITER if depth else COMMENT_START).search(line, offset)
                if depth:
                    if marker is None:
                        break
                    depth += 1 if marker[0] == "/-" else -1
                else:
                    if marker is None:
                        parts.append(line[offset:])
                        break
                    parts.append(line[offset:marker.start()])
                    if marker[0] == "--":
                        break
                    if line.startswith(("/--", "/-!"), marker.start()):
                        doc = True  # A Lean doc comment is a command, not whitespace.
                        break
                    depth = 1
                offset = marker.end()
            text = " ".join(parts).strip()
            if match := IMPORT.fullmatch(text):
                yield match[1], number
            elif IMPORT_START.match(text):
                raise ValueError(f"{source}:{number}: expected one plain dotted module name per import line")
            elif text not in ("", "module", "prelude"):
                break
            if doc:
                break


def closure(root, targets):
    modules = {}
    pending = deque(dict.fromkeys(targets))
    while pending:
        name = pending.popleft()
        if name in modules:
            continue
        expected = module_path(root, name, ".lean")
        if not expected.is_file():
            raise ValueError(f"no source for target {name}: {expected}")
        source = expected.resolve(strict=True)
        if not source.is_relative_to(root) or source.parts != expected.parts:
            raise ValueError(f"module source must match its path and case under --source: {expected} -> {source}")
        data = source.read_bytes()
        local, external = {}, {}
        for imported, number in import_lines(data, source):
            path = module_path(root, imported, ".lean")
            prefix = imported.split(".", 1)[0]
            if path.is_file():
                local[imported] = None
            elif (root / prefix).is_dir() or (root / f"{prefix}.lean").is_file():
                raise ValueError(f"{source}:{number}: missing local import {imported}: {path}")
            else:
                external[imported] = None
        modules[name] = Module(source, hashlib.sha256(data).hexdigest(), len(data), tuple(local), tuple(external))
        pending.extend(dep for dep in local if dep not in modules)
    graph = {name: mod.local for name, mod in modules.items()}
    return modules, graph, tuple(TopologicalSorter(graph).static_order())


def emit(log, event, **fields):
    print(json.dumps({"utc": datetime.now(UTC).isoformat(), "event": event, **fields}), file=log, flush=True)


def command(argv, log, env):
    emit(log, "setup_command", argv=argv)
    try:
        result = subprocess.run(argv, cwd=PACKAGE, env=env, capture_output=True,
                                encoding="utf-8", errors="replace", timeout=60)
    except (OSError, subprocess.SubprocessError) as error:
        emit(log, "setup_result", argv=argv, exit_status=None, error=str(error))
        raise
    emit(log, "setup_result", argv=argv, exit_status=result.returncode,
         stdout=result.stdout, stderr=result.stderr)
    if result.returncode:
        raise RuntimeError(f"{argv!r} exited {result.returncode}: {result.stderr.strip()}")
    return result.stdout.strip()


def file_sha(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def expect_sha(path, expected, log, *, contents=None):
    actual = file_sha(path) if contents is None else hashlib.sha256(contents).hexdigest()
    emit(log, "sha256", path=str(path), expected=expected, actual=actual, matches=actual == expected)
    if actual != expected:
        raise ValueError(f"SHA-256 mismatch for {path}: expected {expected}, got {actual}")


def pinned_environment(log):
    env = {key: value for key, value in os.environ.items()
           if key.upper() not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"}
           and not key.upper().startswith("GIT_")}
    lock_file = DEPS / "lake-manifest.json"
    contents = lock_file.read_bytes()
    expect_sha(lock_file, LOCK_SHA, log, contents=contents)
    lock = json.loads(contents)
    for relative, expected in DEPENDENCY_ASSET_SHAS.items():
        expect_sha(DEPS / relative, expected, log)

    git, elan = shutil.which("git.exe"), shutil.which("elan.exe")
    if not git or not elan:
        raise RuntimeError("git.exe and elan.exe must be on PATH")
    libraries = []
    for package in lock["packages"]:
        name, expected = package["name"], package["rev"]
        checkout = (DEPS / lock["packagesDir"] / name).resolve(strict=True)
        git_base = [git, "--no-optional-locks", "-C", str(checkout)]
        repo, head = command([*git_base, "rev-parse", "--show-toplevel", "HEAD"], log, env).splitlines()
        if Path(repo).resolve() != checkout or head != expected or (name == "mathlib" and head != MATHLIB_COMMIT):
            raise ValueError(f"invalid pinned checkout for {name}: {repo!r}, HEAD {head!r} != {expected}")
        if command([*git_base, "status", "--porcelain=v1", "--untracked-files=no"], log, env):
            raise ValueError(f"tracked dependency files are dirty: {checkout}")
        lib = checkout / ".lake/build/lib/lean"
        if lib.is_dir():
            libraries.append(lib.resolve())
        emit(log, "dependency", name=name, head=head, library=str(lib) if lib.is_dir() else None)

    # No --install; this queries an already-installed, explicitly selected toolchain.
    prefix = command([elan, "run", TOOLCHAIN, "lean", "--print-prefix"], log, env).splitlines()
    if len(prefix) != 1 or not Path(prefix[0]).is_absolute():
        raise ValueError(f"expected one absolute Lean toolchain prefix, got {prefix!r}")
    sysroot = Path(prefix[0]).resolve(strict=True)
    lean = (sysroot / "bin/lean.exe").resolve(strict=True)
    expect_sha(lean, LEAN_SHA, log)
    version = command([str(lean), "--version"], log, env)
    if not version.startswith("Lean (version 4.36.0,") or f", commit {LEAN_COMMIT}," not in version:
        raise ValueError(f"unexpected Lean identity: {version}")
    builtin = (sysroot / "lib/lean").resolve(strict=True)
    emit(log, "toolchain", name=TOOLCHAIN, executable=str(lean), version=version, builtin=str(builtin))
    return lean, libraries, builtin, env


def check_import_roots(modules, roots):
    # Match Lean's root selection: do not try the next root if A exists but A.B does not.
    owners = {}

    def owner(name):
        prefix = name.split(".", 1)[0]
        if prefix not in owners:
            owners[prefix] = next((root for root in roots if (root / prefix).is_dir()
                                   or (root / f"{prefix}.olean").is_file()), None)
        return owners[prefix]

    for name, module in modules.items():
        if root := owner(name):
            raise ValueError(f"project module {name} shadows a precompiled import prefix in {root}")
        for imported in module.external:
            root = owner(imported)
            if root is None or not module_path(root, imported, ".olean").is_file():
                raise ValueError(f"{module.source}: no precompiled external import {imported} (prefix root: {root})")


def run_module(module, output, argv, env, stop):
    result = {"meter_exit_status": None}
    try:
        if stop.is_set():
            return {**result, "status": "not_started"}
        if file_sha(module.source) != module.sha256:
            raise ValueError(f"source changed since planning: {module.source}")
        output.parent.mkdir(parents=True, exist_ok=True)
        if stop.is_set():
            return {**result, "status": "not_started"}
        process = subprocess.run(argv, cwd=PACKAGE, env=env, capture_output=True,
                                 encoding="utf-8", errors="replace")
        result.update(meter_exit_status=process.returncode, stdout=process.stdout, stderr=process.stderr)
        if process.returncode:
            raise RuntimeError(f"meter exited {process.returncode}")
        if not output.is_file():
            raise RuntimeError(f"Lean did not produce {output}")
        if file_sha(module.source) != module.sha256:
            raise ValueError(f"source changed during compilation: {module.source}")
        return {**result, "status": "ok", "output_sha256": file_sha(output)}
    except (OSError, ValueError, RuntimeError) as error:
        stop.set()
        return {**result, "status": "failed", "error": str(error)}


def inherit_artifacts(receipt, source, build, modules, log, allow_partial=False):
    receipt = receipt.resolve(strict=True)
    with receipt.open(encoding="utf-8") as f:
        records = [json.loads(line) for line in f]
    if (not records or records[0].get("event") != "start" or
        records[-1].get("event") != "finish" or
        (records[-1].get("exit_status") != 0 and not allow_partial)):
        raise ValueError(f"not a completed build receipt accepted for extension: {receipt}")
    start = records[0]
    if (start.get("receipt_version") != 1 or start.get("source") != str(source) or
        start.get("build") != str(build) or start.get("mode") not in {"clean", "extend"}):
        raise ValueError(f"wrong receipt version, source, or build root: {receipt}")
    summaries = [rec for rec in records if rec.get("event") == "module_summary"]
    if (len(summaries) != 1 or summaries[0]["not_started"] or
        summaries[0]["succeeded"] + len(summaries[0]["failed"]) != summaries[0]["total"] or
        (summaries[0]["failed"] and not allow_partial)):
        raise ValueError(f"missing complete module summary in {receipt}")
    inherited = {}
    for rec in records:
        if rec.get("event") != "module_result":
            continue
        name = rec["module"]
        if name in inherited or name not in modules:
            raise ValueError(f"invalid prior module result for {name}")
        if rec["status"] not in {"ok", "reused"}:
            if allow_partial and rec["status"] == "failed":
                continue
            raise ValueError(f"unsuccessful prior module result for {name}")
        output = module_path(build, name, ".olean")
        module = modules[name]
        if (rec.get("source_sha256") != module.sha256 or rec.get("output") != str(output) or
            output.resolve(strict=True) != output or file_sha(output) != rec["output_sha256"]):
            raise ValueError(f"source or artifact changed since the previous build: {name}")
        inherited[name] = rec["output_sha256"]
    if not inherited or len(inherited) != summaries[0]["succeeded"]:
        raise ValueError(f"incomplete successful artifact list in {receipt}")
    if any(dep not in inherited for name in inherited for dep in modules[name].local):
        raise ValueError(f"inherited artifacts not closed under imports: {receipt}")
    expected = {module_path(build, name, ".olean") for name in inherited}
    if {path for path in build.rglob("*.olean") if path.is_file()} != expected:
        raise ValueError(f"unexpected project artifacts in {build}")
    emit(log, "extend_receipt", path=str(receipt), sha256=file_sha(receipt), inherited=len(inherited),
         partial=allow_partial, rejected_failures=summaries[0]["failed"])
    return inherited


def schedule(args, source, build, logs, lean, env, modules, graph, order, log, inherited):
    ranks = {name: i for i, name in enumerate(order, 1)}
    remaining = {name: tuple(dep for dep in deps if dep not in inherited)
                 for name, deps in graph.items() if name not in inherited}
    topo = TopologicalSorter(remaining)
    topo.prepare()
    ready = deque(topo.get_ready())
    active = {}
    failed = []
    succeeded = len(inherited)
    for name in order:
        if name in inherited:
            emit(log, "module_result", module=name, status="reused",
                 source_sha256=modules[name].sha256, output=str(module_path(build, name, ".olean")),
                 output_sha256=inherited[name])
    stop = Event()
    interrupted = False

    def collect(futures):
        nonlocal succeeded
        for future in sorted(futures, key=lambda item: ranks[active[item][0]]):
            name, meter_log = active.pop(future)
            result = future.result()
            emit(log, "module_result", module=name, meter_log=str(meter_log),
                 source_sha256=modules[name].sha256,
                 output=str(module_path(build, name, ".olean")), **result)
            if result["status"] == "ok":
                succeeded += 1
                topo.done(name)
            elif result["status"] == "failed":
                failed.append(name)
                print(f"{name}: {result['error']}; see {logs}", file=sys.stderr)
        ready.extend(topo.get_ready())

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        try:
            while active or (ready and not stop.is_set()):
                while ready and len(active) < args.jobs and not stop.is_set():
                    name = ready.popleft()
                    module = modules[name]
                    output = module_path(build, name, ".olean")
                    meter_log = logs / f"{ranks[name]:04d}-{name}.log"
                    lean_argv = [str(lean), "-j1", "--tstack=400000", "-R", str(source),
                                 "-M", str(args.memory_mib), "-o", str(output), str(module.source)]
                    argv = [sys.executable, "-I", "-u", str(METER), "--cwd", str(PACKAGE),
                            "--log", str(meter_log), "--timeout", str(args.timeout), "--", *lean_argv]
                    emit(log, "module_scheduled", module=name, source_sha256=module.sha256,
                         output=str(output), meter_log=str(meter_log), argv=argv, lean_argv=lean_argv)
                    active[pool.submit(run_module, module, output, argv, env, stop)] = (name, meter_log)
                if active:
                    collect(wait(active, return_when=FIRST_COMPLETED).done)
        except KeyboardInterrupt:
            stop.set()
            interrupted = True
            print("Interrupted; collecting running modules.", file=sys.stderr)
            collect(wait(active).done)
    emit(log, "module_summary", total=len(modules), succeeded=succeeded, failed=failed,
         not_started=len(modules) - succeeded - len(failed))
    return 130 if interrupted else int(succeeded != len(modules))


def new_path(path):
    absolute = path.absolute()
    try:
        absolute.lstat()
    except FileNotFoundError:
        pass
    else:
        raise ValueError(f"directory must not already exist: {path}")
    parent = absolute.parent.resolve(strict=True)
    if not parent.is_dir():
        raise ValueError(f"directory parent does not exist: {path}")
    path = parent / absolute.name
    if path.is_relative_to(DEPS.resolve()):
        raise ValueError(f"must not write under the pinned dependency tree: {path}")
    return path


def build_graph(args, source, build, logs):
    logs.mkdir()  # No exist_ok: a concurrent run must not claim the same directory.
    status = 1
    with (logs / "run.jsonl").open("x", encoding="utf-8") as log:
        emit(log, "start", cwd=str(PACKAGE), argv=sys.orig_argv, source=str(source),
             build=str(build), logs=str(logs), targets=args.targets, jobs=args.jobs,
             memory_mib=args.memory_mib, timeout_seconds=args.timeout, receipt_version=1,
             mode="extend" if args.extend_from else "clean", allow_partial_extend=args.allow_partial_extend)
        try:
            modules, graph, order = closure(source, args.targets)
            with (logs / "plan.json").open("x", encoding="utf-8") as plan:
                json.dump([
                    {"module": name, "source": str(modules[name].source), "sha256": modules[name].sha256,
                     "bytes": modules[name].size, "local_imports": modules[name].local,
                     "external_imports": modules[name].external} for name in order
                ], plan, indent=2)
                plan.write("\n")
            lean, libraries, builtin, env = pinned_environment(log)
            check_import_roots(modules, [*libraries, builtin])
            paths = [str(root) for root in [build, *libraries]]
            if any(os.pathsep in root for root in paths):
                raise ValueError(f"Lean search-path roots cannot contain {os.pathsep!r}")
            env["LEAN_PATH"] = os.pathsep.join(paths)
            emit(log, "search_path", LEAN_PATH=env["LEAN_PATH"])
            if args.extend_from:
                inherited = inherit_artifacts(args.extend_from, source, build, modules, log, args.allow_partial_extend)
            else:
                build.mkdir()  # Still exclusive even if the path appeared during setup.
                inherited = {}
            print(f"Build: {len(order)} modules ({len(inherited)} staged), up to {args.jobs} jobs; logs: {logs}", flush=True)
            status = schedule(args, source, build, logs, lean, env, modules, graph, order, log, inherited)
        except KeyboardInterrupt:
            status = 130
            emit(log, "error", error="interrupted")
        except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
            emit(log, "error", error=str(error))
            raise
        finally:
            emit(log, "finish", exit_status=status)
    print(f"exit_status={status}; see {logs / 'run.jsonl'}")
    return status


def positive_int(value):
    result = int(value)
    if result < 1:
        raise argparse.ArgumentTypeError("must be at least 1")
    return result


def nonnegative_int(value):
    result = int(value)
    if result < 0:
        raise argparse.ArgumentTypeError("must be nonnegative")
    return result


def positive_seconds(value):
    result = float(value)
    if not math.isfinite(result) or result <= 0:
        raise argparse.ArgumentTypeError("must be finite and positive")
    return result


def main():
    parser = argparse.ArgumentParser(description="Plan or build a clean Lean module dependency closure.")
    parser.add_argument("--source", type=Path, required=True, help="source root containing dotted import paths")
    parser.add_argument("--build", type=Path, help="new .olean root unless extending (required unless --plan)")
    parser.add_argument("--logs", type=Path, help="new run-log directory (required unless --plan)")
    parser.add_argument("--extend-from", type=Path,
                        help="previous run.jsonl from the same root, with verified source/artifact hashes")
    parser.add_argument("--allow-partial-extend", action="store_true",
                        help="inherit only individually successful, hash-verified modules from a failed run; never inherit failed outputs")
    parser.add_argument("--jobs", type=positive_int, default=1, help="maximum simultaneous Lean processes (default: 1)")
    parser.add_argument("--memory-mib", type=nonnegative_int, default=48000,
                        help="Lean -M per module, not an aggregate RSS cap (default: 48000; 0 disables)")
    parser.add_argument("--timeout", type=positive_seconds, default=7200.0,
                        help="meter timeout per module in seconds (default: 7200)")
    parser.add_argument("--plan", action="store_true", help="print the dependency order; no writes or toolchain commands")
    parser.add_argument("targets", nargs="+", metavar="MODULE", help="dotted target module names")
    args = parser.parse_args()
    if not args.plan and (args.build is None or args.logs is None):
        parser.error("--build and --logs are required unless --plan is given")
    if args.plan and args.extend_from:
        parser.error("--extend-from is for builds, not planning")
    if args.allow_partial_extend and not args.extend_from:
        parser.error("--allow-partial-extend requires --extend-from")
    for name in args.targets:
        if not NAME.fullmatch(name):
            parser.error(f"invalid dotted target module name: {name!r}")
    args.targets = list(dict.fromkeys(args.targets))
    try:
        if Path.cwd().resolve() != PACKAGE:
            raise ValueError(f"run from the package directory: {PACKAGE}")
        source = args.source.resolve(strict=True)
        if not source.is_dir():
            raise ValueError(f"not a source directory: {source}")
        if args.extend_from:
            build = args.build.resolve(strict=True)
            if not build.is_dir() or build.is_relative_to(DEPS.resolve()):
                raise ValueError(f"invalid staged build root: {build}")
        else:
            build = new_path(args.build) if args.build is not None else None
        logs = new_path(args.logs) if args.logs is not None else None
        if build is not None and logs is not None and (build.is_relative_to(logs) or logs.is_relative_to(build)):
            raise ValueError("--build and --logs must be separate directories")
        if args.plan:
            modules, graph, order = closure(source, args.targets)
            edges = sum(map(len, graph.values()))
            leaves = sum(not imports for imports in graph.values())
            print(f"Plan: {len(order)} modules; {edges} local edges; {leaves} initially ready; targets: {', '.join(args.targets)}")
            for i, name in enumerate(order, 1):
                module = modules[name]
                print(f"{i:04d} {name} <- {', '.join(module.local) or '-'}; external: {', '.join(module.external) or '-'}")
            return 0
        if os.name != "nt" or sys.implementation.name != "cpython" or sys.version_info[:3] != (3, 12, 14):
            raise ValueError("builds require Windows and CPython 3.12.14 (use uv run --offline --no-project --python 3.12.14)")
        return build_graph(args, source, build, logs)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as error:
        print(f"build_lean_graph: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
