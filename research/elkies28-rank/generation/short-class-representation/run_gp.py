#!/usr/bin/env python3
"""Run at most one preserved PARI attempt slot with 1 GiB/300 s hard bounds.

No PATH alias is accepted as PARI.  Use --gp /absolute/path/to/gp.exe (or GP_EXE).
Slot 1 and slot 2 each have a 300-second wall/CPU cap (total <=600 s CPU).
Attempt logs are never overwritten.  Missing GP is not an arithmetic attempt.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
MEMORY_LIMIT = 1 << 30
TIME_LIMIT = 300


def windows_run(exe, slot, stdout_path, stderr_path):
    import ctypes as ct
    from ctypes import wintypes
    kernel32 = ct.WinDLL("kernel32", use_last_error=True)
    SIZE_T = wintypes.WPARAM

    class Basic(ct.Structure):
        _fields_ = [("PerProcessUserTimeLimit", ct.c_int64),
                    ("PerJobUserTimeLimit", ct.c_int64),
                    ("LimitFlags", wintypes.DWORD),
                    ("MinimumWorkingSetSize", SIZE_T),
                    ("MaximumWorkingSetSize", SIZE_T),
                    ("ActiveProcessLimit", wintypes.DWORD),
                    ("Affinity", SIZE_T),
                    ("PriorityClass", wintypes.DWORD),
                    ("SchedulingClass", wintypes.DWORD)]

    class IOCounters(ct.Structure):
        _fields_ = [(n, ct.c_uint64) for n in
                    ("ReadOperationCount", "WriteOperationCount", "OtherOperationCount",
                     "ReadTransferCount", "WriteTransferCount", "OtherTransferCount")]

    class Extended(ct.Structure):
        _fields_ = [("BasicLimitInformation", Basic), ("IoInfo", IOCounters),
                    ("ProcessMemoryLimit", SIZE_T), ("JobMemoryLimit", SIZE_T),
                    ("PeakProcessMemoryUsed", SIZE_T), ("PeakJobMemoryUsed", SIZE_T)]

    info = Extended()
    # PROCESS_MEMORY | PROCESS_TIME | ACTIVE_PROCESS | KILL_ON_JOB_CLOSE
    info.BasicLimitInformation.LimitFlags = 0x100 | 0x2 | 0x8 | 0x2000
    info.BasicLimitInformation.PerProcessUserTimeLimit = TIME_LIMIT * 10_000_000
    info.BasicLimitInformation.ActiveProcessLimit = 1
    info.ProcessMemoryLimit = MEMORY_LIMIT
    kernel32.CreateJobObjectW.restype = wintypes.HANDLE
    job = kernel32.CreateJobObjectW(None, f"short-class-representation-slot{slot}")
    if not job:
        raise ct.WinError(ct.get_last_error())
    proc = None
    started = time.monotonic()
    try:
        if not kernel32.SetInformationJobObject(job, 9, ct.byref(info), ct.sizeof(info)):
            raise ct.WinError(ct.get_last_error())
        with stdout_path.open("wb") as out, stderr_path.open("wb") as err:
            # CPython closes the CreateProcess thread handle, so do not use
            # CREATE_SUSPENDED/Popen with a nonexistent proc._thread.  Assign
            # the live process immediately; ActiveProcessLimit=1 forbids
            # children that could otherwise escape these per-job limits.
            proc = subprocess.Popen([str(exe), "-q", str(HERE / "attempt.gp")],
                                    stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                    creationflags=subprocess.CREATE_NEW_PROCESS_GROUP)
            if not kernel32.AssignProcessToJobObject(job, wintypes.HANDLE(proc._handle)):
                proc.kill()
                proc.wait()
                raise ct.WinError(ct.get_last_error())
            try:
                code = proc.wait(timeout=TIME_LIMIT)
                timed_out = False
            except subprocess.TimeoutExpired:
                proc.kill()
                code = proc.wait()
                timed_out = True
        kernel_user = None
        class Filetime(ct.Structure):
            _fields_ = [("low", wintypes.DWORD), ("high", wintypes.DWORD)]
        creation, exited, kernel, user = (Filetime() for _ in range(4))
        if kernel32.GetProcessTimes(wintypes.HANDLE(proc._handle), ct.byref(creation),
                                    ct.byref(exited), ct.byref(kernel), ct.byref(user)):
            ticks = lambda f: (f.high << 32) | f.low
            kernel_user = (ticks(kernel) + ticks(user)) / 10_000_000
        return code, timed_out, time.monotonic() - started, kernel_user
    finally:
        kernel32.CloseHandle(job)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--gp", type=Path)
    parser.add_argument("--slot", type=int, choices=(1, 2), required=True)
    args = parser.parse_args()
    candidate = args.gp or (Path(os.environ["GP_EXE"]) if os.environ.get("GP_EXE") else None)
    if candidate is None:
        found = shutil.which("gp.exe")
        candidate = Path(found) if found else None
    if candidate is None or not candidate.is_file():
        result = {"status": "NO_PARI_EXECUTABLE_NO_ARITHMETIC_ATTEMPT",
                  "requestedSlot": args.slot, "actualPariAttempts": 0,
                  "actualPariCpuSeconds": 0, "exitCode": 2}
        (HERE / "environment.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(result))
        return 2
    exe = candidate.resolve()
    base = HERE / f"gp-attempt-{args.slot}"
    paths = [base.with_suffix(s) for s in (".stdout.txt", ".stderr.txt", ".json")]
    if any(p.exists() for p in paths):
        print(f"refusing to overwrite preserved attempt slot {args.slot}", file=sys.stderr)
        return 3
    command = [str(exe), "-q", str(HERE / "attempt.gp")]
    started = time.monotonic()
    timed_out = False
    cpu = None
    if os.name == "nt":
        code, timed_out, wall, cpu = windows_run(exe, args.slot, paths[0], paths[1])
    else:
        import resource
        def limits():
            resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
            resource.setrlimit(resource.RLIMIT_CPU, (TIME_LIMIT, TIME_LIMIT))
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        with paths[0].open("wb") as out, paths[1].open("wb") as err:
            try:
                proc = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=out,
                                        stderr=err, preexec_fn=limits)
                try:
                    code = proc.wait(timeout=TIME_LIMIT)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    code = proc.wait()
                    timed_out = True
            except Exception:
                raise
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        cpu = (after.ru_utime - before.ru_utime) + (after.ru_stime - before.ru_stime)
        wall = time.monotonic() - started
    result = {"status": "TIMEOUT" if timed_out else "EXITED",
              "command": command, "slot": args.slot, "actualPariAttempts": 1,
              "exitCode": code, "wallSeconds": wall, "actualPariCpuSeconds": cpu,
              "wallLimitSeconds": TIME_LIMIT, "userCpuLimitSeconds": TIME_LIMIT,
              "memoryLimitBytes": MEMORY_LIMIT, "singleProcess": True,
              "gpParisizeBytes": 268435456, "gpParisizemaxBytes": 805306368,
              "stdout": paths[0].name, "stderr": paths[1].name,
              "note": "No result is a certificate until independently replayed; nonreduction is not nonmembership."}
    paths[2].write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
    return 124 if timed_out else (code if code is not None else 1)


if __name__ == "__main__":
    raise SystemExit(main())
