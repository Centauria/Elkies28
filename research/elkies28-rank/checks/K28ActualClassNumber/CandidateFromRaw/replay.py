"""Produce fresh K28 full/half candidates from literal prepared primary rows.

This is a bounded-start producer, not a replay of an existing candidate table.
It does not accept a candidate-table input.  It requires ordinary unoptimized
CPython 3.12 (standard library only) and an explicit native PARI/GP 2.18.1.

Full production:
  python replay.py --prepared PREPARED --gp NATIVE_GP_2_18_1 \
    --output-dir FRESH_PRIVATE_OUTPUT

Small literal prefix smoke (not a complete candidate set):
  python replay.py --prepared PREPARED --gp NATIVE_GP_2_18_1 \
    --row-limit 4 --output-dir FRESH_PRIVATE_SMOKE_OUTPUT

Only the two new child processes/files in FRESH_PRIVATE_OUTPUT are used; there
is no arithmetic timeout and no other GP job is started.  All outputs, logs and
receipts are private.  A full run emits candidate-tables/aggregate.gp and
candidate-tables/half.gp suitable for the separate RealTwoTorsionIdeals replay.
The generated tables are candidates, not a verified class group/class number.
"""
from __future__ import annotations

import argparse
import ast
import ctypes
from ctypes import wintypes
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "ProduceCandidates.gp"
INPUT_LAYERS = ("rows.gp", "rowcsrs.gp", "roots.gp", "specials.gp")
FULL_MARKER = "CANDIDATE_FROM_LITERAL_PRIMARY_ROWS_COMPLETE"
SMOKE_MARKER = "LITERAL_SUBSET_SCHEMA_SMOKE_COMPLETE"
sys.dont_write_bytecode = True

if sys.version_info[:2] != (3, 12):
    raise RuntimeError("Ordinary standard CPython 3.12 is required")
if sys.flags.optimize:
    raise RuntimeError("PYTHONOPTIMIZE/-O is forbidden; checkpoint " + str(sys.flags.optimize))
os.environ.pop("PYTHONOPTIMIZE", None)


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def now() -> str:
    return datetime.now(timezone.utc).isoformat()


def memory_snapshot(proc: subprocess.Popen) -> dict | None:
    """Read the retained direct-child handle, including after a normal exit."""
    if os.name != "nt":
        return None
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    psapi = ctypes.WinDLL("psapi", use_last_error=True)
    kernel.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
    kernel.OpenProcess.restype = wintypes.HANDLE
    kernel.CloseHandle.argtypes = [wintypes.HANDLE]
    kernel.CloseHandle.restype = wintypes.BOOL
    handle = kernel.OpenProcess(0x0410, False, proc.pid)
    if not handle:
        return None
    values = [("PageFaultCount", wintypes.DWORD)] + [(name, ctypes.c_size_t) for name in (
        "PeakWorkingSetSize", "WorkingSetSize", "QuotaPeakPagedPoolUsage",
        "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage", "QuotaNonPagedPoolUsage",
        "PagefileUsage", "PeakPagefileUsage")]
    memory_type = type("ProcessMemory64", (ctypes.Structure,), {
        "_fields_": [("cb", wintypes.DWORD)] + values,
    })
    try:
        psapi.GetProcessMemoryInfo.argtypes = [
            wintypes.HANDLE, ctypes.POINTER(memory_type), wintypes.DWORD]
        psapi.GetProcessMemoryInfo.restype = wintypes.BOOL
        data = memory_type()
        data.cb = ctypes.sizeof(data)
        if not psapi.GetProcessMemoryInfo(handle, ctypes.byref(data), data.cb):
            return None
        return {
            "peak_working_set_bytes": data.PeakWorkingSetSize,
            "peak_private_pagefile_bytes": data.PeakPagefileUsage,
            "pagefault_count": data.PageFaultCount,
            "source": "GetProcessMemoryInfo(direct_child)",
        }
    finally:
        kernel.CloseHandle(handle)


def native_dir(path: Path) -> str:
    text = str(path.resolve()).replace("\\", "/")
    if any(c in text for c in ('\n', '\r', '"')):
        raise ValueError("newline/quote in native path is unsupported")
    return text + "/"


def parsed_row(text: str, name: str, line_no: int) -> tuple[int, int, int, list[int]]:
    try:
        row = ast.literal_eval(text)
    except Exception as exc:
        raise ValueError(("unparseable fresh GP record", name, line_no)) from exc
    if type(row) is not list or len(row) != 4:
        raise ValueError(("fresh record arity", name, line_no))
    if any(type(v) is not int for v in row[:3]):
        raise ValueError(("fresh branch fields must be integers", name, line_no))
    p, k, col, values = row
    if (p <= 1 or not 1 <= k <= 3 or p * 4 + k % 4 != p * 4 + k
            or col < -1 or col >= 92945 or type(values) is not list
            or len(values) != 20 or any(type(v) is not int for v in values)):
        raise ValueError(("fresh branch/vector schema", name, line_no))
    return p, k, col, values


def validate_fresh_tables(table_dir: Path, full: bool) -> dict:
    """Stream-check only this run's files; never accepts/reads a previous table."""
    aggregate = table_dir / "aggregate.gp"
    half = table_dir / "half.gp"
    if not aggregate.is_file():
        raise RuntimeError("native run omitted the newly generated aggregate.gp")
    if not full and not half.exists():
        with aggregate.open(encoding="ascii") as af:
            rows = [parsed_row(line, aggregate.name, n) for n, line in enumerate(af, 1) if line.strip()]
        if not rows:
            raise RuntimeError("empty smoke candidate output")
        keys = [p * 4 + k for p, k, _col, _values in rows]
        if keys != sorted(set(keys)):
            raise RuntimeError("smoke keys are not canonical/unique")
        return {"literal_subset_smoke_only": True, "branches": len(rows),
                "half_emitted": False, "all_twenty_component_schema_checked": True}
    if not half.is_file():
        raise RuntimeError("accepted half production omitted half.gp")
    previous_key = -1
    count = 0
    zero_full_vectors = 0
    with aggregate.open(encoding="ascii") as af, half.open(encoding="ascii") as hf:
        pairs = itertools.zip_longest(af, hf)
        for line_no, pair in enumerate(pairs, 1):
            aline, hline = pair
            if aline is None or hline is None:
                raise RuntimeError(("fresh full/half line-count mismatch", line_no))
            if not aline.strip() and not hline.strip():
                continue
            a = parsed_row(aline, aggregate.name, line_no)
            h = parsed_row(hline, half.name, line_no)
            if a[:3] != h[:3]:
                raise RuntimeError(("fresh full/half branch mismatch", line_no))
            p, k, _col, av = a
            hv = h[3]
            key = p * 4 + k
            if key <= previous_key:
                raise RuntimeError(("fresh keys not strictly canonical", line_no, key))
            if any(x != 2 * y for x, y in zip(av, hv)):
                raise RuntimeError(("fresh full != 2*half", line_no))
            if not any(av):
                zero_full_vectors += 1
            previous_key = key
            count += 1
    if full and count != 73927:
        raise RuntimeError(("full fresh branch count is not 73927", count))
    if count == 0:
        raise RuntimeError("empty fresh candidate output")
    return {"branches": count, "full_and_half_schema_checked": True,
            "full_equals_twice_half": True, "all_vectors_have_twenty_integers": True,
            "computed_zero_full_vectors": zero_full_vectors, "canonical_p4k_order": True}


def run(args: argparse.Namespace) -> dict:
    prepared = args.prepared.resolve()
    out = args.output_dir.resolve()
    gp = args.gp.resolve()
    if out.exists():
        raise RuntimeError("fresh output directory required; no file is overwritten: " + str(out))
    if HERE == out or HERE in out.parents:
        raise RuntimeError("private output may not be inside the public source directory")
    if not prepared.is_dir():
        raise FileNotFoundError("prepared literal directory does not exist: " + str(prepared))
    for name in INPUT_LAYERS:
        if not (prepared / name).is_file():
            raise FileNotFoundError("missing literal prepared layer: " + str(prepared / name))
    if not gp.is_file():
        raise FileNotFoundError("explicit native PARI/GP 2.18.1 executable not found: " + str(gp))
    if args.row_limit is not None and not 1 <= args.row_limit <= 73924:
        raise ValueError("--row-limit must be between 1 and 73924")
    full = args.row_limit is None or args.row_limit == 73924
    limit = 0 if full else args.row_limit
    if args.progress_every < 1:
        raise ValueError("--progress-every must be positive")

    # This visible checkpoint is also an explicit assertion-optimization status.
    print(f"CHECKPOINT 0 python_optimize_flags={sys.flags.optimize} native_workers=1", flush=True)
    out.mkdir(parents=True)
    table_dir = out / "candidate-tables"
    table_dir.mkdir()
    template = SOURCE.read_bytes()
    text = template.decode("utf-8")
    replacements = {
        "@@PREPARED_DIR@@": native_dir(prepared),
        "@@TABLE_DIR@@": native_dir(table_dir),
        "@@OUTPUT_DIR@@": native_dir(out),
        "@@ROW_LIMIT@@": str(limit),
        "@@PROGRESS_EVERY@@": str(args.progress_every),
    }
    for token, value in replacements.items():
        if text.count(token) != 1:
            raise RuntimeError(("template parameter must occur exactly once", token, text.count(token)))
        text = text.replace(token, value)
    if "@@" in text:
        raise RuntimeError("uninstantiated native template parameter")
    snapshot = out / "input-script.gp"
    snapshot.write_bytes(text.encode("utf-8"))
    if snapshot.read_bytes() != text.encode("utf-8"):
        raise RuntimeError("private native source snapshot differs from its instantiated bytes")
    source_hash = digest(snapshot)
    input_hashes = {name: digest(prepared / name) for name in INPUT_LAYERS}
    started = now()
    begin = time.monotonic()
    command = [str(gp), "-s", "512000000", "--default", "parisizemax=1200000000", str(snapshot)]
    # Deliberately pass no timeout to proc.wait().  This is the sole new GP worker.
    with (out / "stdout.txt").open("wb") as stdout, (out / "stderr.txt").open("wb") as stderr:
        proc = subprocess.Popen(command, stdout=stdout, stderr=stderr, cwd=out,
                                env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONOPTIMIZE=""))
        try:
            returncode = proc.wait()
        except KeyboardInterrupt:
            proc.terminate()
            proc.wait()
            raise
    # Query before releasing proc's operating-system handle.  The metadata is
    # read after completion as well as during the timed sample; a late reader
    # cannot silently turn a missing measurement into a zero-memory receipt.
    peak = memory_snapshot(proc)
    finished = now()
    elapsed = time.monotonic() - begin
    out_bytes = (out / "stdout.txt").read_bytes()
    err_bytes = (out / "stderr.txt").read_bytes()
    # stderr is not filtered: any byte, including a stack warning, rejects this run.
    try:
        stdout = out_bytes.decode("utf-8-sig", errors="strict")
        stderr = err_bytes.decode("utf-8-sig", errors="strict")
    except UnicodeDecodeError as exc:
        raise RuntimeError("native output was not the expected UTF-8/ASCII; inspect raw stdout/stderr") from exc
    marker = FULL_MARKER if full else SMOKE_MARKER
    lines = stdout.splitlines()
    while lines and not lines[-1]:
        lines.pop()
    # This exact native version prints one final "Goodbye!" after quit.
    terminal_lines = lines[:-1] if lines and lines[-1] == "Goodbye!" else lines
    marker_lines = [line for line in lines if line.startswith(marker)]
    required = []
    if full:
        required = [
            "CANDIDATE_NP_BRANCH_COUNTS degree1=",
            "CANDIDATE_LEAF_NAMESPACE_CONSISTENT source_leaves=",
            "CANDIDATE_ZERO_VECTORS_FROM_COMPUTED_CANCELLATION count=",
            "COMPUTED_PHYSICAL_ONLY_ZERO_NP_BRANCHES count=",
        ]
    missing = [prefix for prefix in required if not any(line.startswith(prefix) for line in terminal_lines)]
    marker_ok = len(marker_lines) == 1 and not missing and terminal_lines[-1:] != [marker]
    # Marker must start the exact terminal frame (five full or two smoke lines).
    # Only this GP 2.18.1 build's known trailing Goodbye! is ignored.
    if marker_ok:
        position = terminal_lines.index(marker_lines[0])
        marker_ok = position == len(terminal_lines) - (5 if full else 2)
    accepted = (returncode == 0 and not err_bytes and marker_ok
                and snapshot.is_file() and digest(snapshot) == source_hash)
    receipt = {
        "status": "NATIVE_EXITED_NOT_AUTOMATICALLY_CERTIFIED_GROUP",
        "accepted_native_execution": accepted,
        "full_literal_candidate_production": full,
        "bounded_entry": "explicit literal prepared rows over the actual 149155-row raw namespace; W/raw CSR are bounded actual inputs, not regenerated here",
        "literal_rows_for_complete_mode": 73924 if full else args.row_limit,
        "expected_complete_computed_branches": 73927 if full else None,
        "command": command,
        "command_shell_escaped": subprocess.list2cmdline(command),
        "cwd": str(out),
        "direct_child_memory": peak,
        "memory_is_direct_child_not_host_maximum": True,
        "started_utc": started, "finished_utc": finished, "elapsed_seconds": elapsed,
        "returncode": returncode,
        "stdout": "stdout.txt", "stderr": "stderr.txt",
        "stdout_sha256": digest(out / "stdout.txt"), "stderr_sha256": digest(out / "stderr.txt"),
        "stderr_nonempty_is_failure": True, "stderr_bytes": len(err_bytes),
        "stderr_text": stderr,
        "marker": marker, "marker_found_once": len(marker_lines) == 1,
        "marker_terminal_position_valid": marker_ok, "missing_terminal_lines": missing,
        "source_template_sha256": digest(SOURCE), "snapshot_sha256": source_hash,
        "snapshot_unchanged": digest(snapshot) == source_hash,
        "input_prepared_gp_sha256": input_hashes,
        "preparation_json_used_as_certificate": False,
        "old_candidate_tables_read": False,
        "no_old_T_or_G_to_T_comparison": True,
        "no_BNF_GRH_or_class_number_routine": True,
        "one_native_worker": True, "arithmetic_timeout": None,
        "python": sys.version, "python_optimize_flags": sys.flags.optimize,
        "candidate_not_verified_group": True,
    }
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    if not accepted:
        raise RuntimeError("fresh native candidate computation failed/was not accepted; preserve and inspect " +
                           str(out / "stdout.txt") + " and " + str(out / "stderr.txt") +
                           "; raw output is not promoted to success")
    # Disk tables, not just stdout, must have the complete expected exact schema.
    table_check = validate_fresh_tables(table_dir, full)
    receipt["fresh_table_validation"] = table_check
    receipt["aggregate_sha256"] = digest(table_dir / "aggregate.gp")
    if (table_dir / "half.gp").is_file():
        receipt["half_sha256"] = digest(table_dir / "half.gp")
    receipt["branch_summary_sha256"] = digest(out / "branch-summary.tsv")
    receipt["production_summary_sha256"] = digest(out / "production-summary.tsv")
    receipt["computed_physical_only_zero_NP_sha256"] = digest(out / "computed-zero-NP-branches.tsv")
    receipt["accepted_fresh_candidate_output"] = True
    receipt["existing_RealTwoTorsionIdeals_verifier_replayed_these_tables"] = False
    receipt["not_yet"] = [
        "independent replay of these fresh candidates by RealTwoTorsionIdeals (unless separately run afterward)",
        "generic class-family/character unit-cover connection",
        "actual NumberField.classNumber",
        "ordinary generation and selector-class equality",
        "unit saturation/full regulator and global index in Lean",
    ]
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepared", required=True, type=Path,
                        help="directory containing only the literal rows.gp,rowcsrs.gp,roots.gp,specials.gp inputs")
    parser.add_argument("--gp", required=True, type=Path, help="explicit native PARI/GP 2.18.1 executable")
    parser.add_argument("--output-dir", required=True, type=Path, help="fresh private output directory")
    parser.add_argument("--row-limit", type=int,
                        help="bounded literal-prefix smoke; omit or use 73924 for real full production")
    parser.add_argument("--progress-every", type=int, default=1000,
                        help="literal-row checkpoint interval (default 1000)")
    args = parser.parse_args()
    receipt = run(args)
    print(json.dumps({"accepted_fresh_candidate_output": True,
                      "full_literal_production": receipt["full_literal_candidate_production"],
                      "output_dir": str(args.output_dir.resolve()),
                      "branches": receipt["fresh_table_validation"]["branches"],
                      "aggregate_sha256": receipt["aggregate_sha256"],
                      "half_sha256": receipt.get("half_sha256"),
                      "candidate_not_verified_group": True,
                      "independent_existing_verifier_replayed": False}, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
