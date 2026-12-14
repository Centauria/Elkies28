"""Run a Windows command under hard Job Object memory and CPU limits.

Private test utility; standard library only. The command starts suspended, is
assigned to a kill-on-close job before its first instruction, and its complete
process tree shares JobMemoryLimit. No repository output is modified except the
explicit new log file.
"""
from __future__ import annotations
import argparse
import ctypes as C
from ctypes import wintypes as W
import msvcrt
import os
from pathlib import Path
import subprocess
import sys
import time

if os.name != "nt":
    raise SystemExit("Windows only")

kernel32 = C.WinDLL("kernel32", use_last_error=True)
SIZE_T = C.c_size_t
DWORD = W.DWORD
HANDLE = W.HANDLE
BOOL = W.BOOL
LPCWSTR = W.LPCWSTR

class IO_COUNTERS(C.Structure):
    _fields_ = [(x, C.c_ulonglong) for x in
        ("ReadOperationCount", "WriteOperationCount", "OtherOperationCount",
         "ReadTransferCount", "WriteTransferCount", "OtherTransferCount")]

class BASIC_LIMITS(C.Structure):
    _fields_ = [("PerProcessUserTimeLimit", C.c_longlong),
        ("PerJobUserTimeLimit", C.c_longlong), ("LimitFlags", DWORD),
        ("MinimumWorkingSetSize", SIZE_T), ("MaximumWorkingSetSize", SIZE_T),
        ("ActiveProcessLimit", DWORD), ("Affinity", SIZE_T),
        ("PriorityClass", DWORD), ("SchedulingClass", DWORD)]

class EXTENDED_LIMITS(C.Structure):
    _fields_ = [("BasicLimitInformation", BASIC_LIMITS), ("IoInfo", IO_COUNTERS),
        ("ProcessMemoryLimit", SIZE_T), ("JobMemoryLimit", SIZE_T),
        ("PeakProcessMemoryUsed", SIZE_T), ("PeakJobMemoryUsed", SIZE_T)]

class CPU_RATE_CONTROL(C.Structure):
    _fields_ = [("ControlFlags", DWORD), ("CpuRate", DWORD)]

class STARTUPINFO(C.Structure):
    _fields_ = [("cb", DWORD), ("lpReserved", LPCWSTR), ("lpDesktop", LPCWSTR),
        ("lpTitle", LPCWSTR), ("dwX", DWORD), ("dwY", DWORD),
        ("dwXSize", DWORD), ("dwYSize", DWORD), ("dwXCountChars", DWORD),
        ("dwYCountChars", DWORD), ("dwFillAttribute", DWORD), ("dwFlags", DWORD),
        ("wShowWindow", W.WORD), ("cbReserved2", W.WORD),
        ("lpReserved2", C.POINTER(C.c_byte)), ("hStdInput", HANDLE),
        ("hStdOutput", HANDLE), ("hStdError", HANDLE)]

class PROCESS_INFORMATION(C.Structure):
    _fields_ = [("hProcess", HANDLE), ("hThread", HANDLE),
        ("dwProcessId", DWORD), ("dwThreadId", DWORD)]

kernel32.CreateJobObjectW.restype = HANDLE
kernel32.CreateJobObjectW.argtypes = [C.c_void_p, LPCWSTR]
kernel32.SetInformationJobObject.argtypes = [HANDLE, C.c_int, C.c_void_p, DWORD]
kernel32.SetInformationJobObject.restype = BOOL
kernel32.QueryInformationJobObject.argtypes = [HANDLE, C.c_int, C.c_void_p, DWORD, C.POINTER(DWORD)]
kernel32.QueryInformationJobObject.restype = BOOL
kernel32.AssignProcessToJobObject.argtypes = [HANDLE, HANDLE]
kernel32.AssignProcessToJobObject.restype = BOOL
kernel32.CreateProcessW.argtypes = [LPCWSTR, LPCWSTR, C.c_void_p, C.c_void_p,
    BOOL, DWORD, C.c_void_p, LPCWSTR, C.POINTER(STARTUPINFO), C.POINTER(PROCESS_INFORMATION)]
kernel32.CreateProcessW.restype = BOOL
kernel32.ResumeThread.argtypes = [HANDLE]
kernel32.ResumeThread.restype = DWORD
kernel32.WaitForSingleObject.argtypes = [HANDLE, DWORD]
kernel32.WaitForSingleObject.restype = DWORD
kernel32.GetExitCodeProcess.argtypes = [HANDLE, C.POINTER(DWORD)]
kernel32.GetExitCodeProcess.restype = BOOL
kernel32.TerminateJobObject.argtypes = [HANDLE, W.UINT]
kernel32.TerminateJobObject.restype = BOOL
kernel32.TerminateProcess.argtypes = [HANDLE, W.UINT]
kernel32.TerminateProcess.restype = BOOL
kernel32.CloseHandle.argtypes = [HANDLE]
kernel32.CloseHandle.restype = BOOL
kernel32.SetHandleInformation.argtypes = [HANDLE, DWORD, DWORD]
kernel32.SetHandleInformation.restype = BOOL

EXTENDED_CLASS = 9
CPU_RATE_CLASS = 15
LIMIT_PROCESS_MEMORY = 0x100
LIMIT_JOB_MEMORY = 0x200
LIMIT_KILL_ON_JOB_CLOSE = 0x2000
CPU_RATE_ENABLE = 0x1
CPU_RATE_HARD_CAP = 0x4
CREATE_SUSPENDED = 0x4
CREATE_UNICODE_ENVIRONMENT = 0x400
BELOW_NORMAL_PRIORITY_CLASS = 0x4000
STARTF_USESTDHANDLES = 0x100
HANDLE_FLAG_INHERIT = 1
WAIT_OBJECT_0 = 0
WAIT_TIMEOUT = 0x102
INFINITE = 0xffffffff


def check(ok, operation):
    if not ok:
        raise OSError(C.get_last_error(), operation)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--limit-mib", type=int, required=True)
    p.add_argument("--log", type=Path, required=True)
    p.add_argument("--cwd", type=Path, default=Path.cwd())
    p.add_argument("--timeout-seconds", type=int, default=0,
        help="Zero means no wall-clock limit; timeout terminates the whole job")
    p.add_argument("--cpu-rate", type=int, default=20,
        help="Hard cap as percent of total machine CPU, 1..100 (default: 20)")
    p.add_argument("command", nargs=argparse.REMAINDER)
    args = p.parse_args()
    command = args.command
    if command and command[0] == "--":
        command = command[1:]
    if not command or args.limit_mib < 32 or not 1 <= args.cpu_rate <= 100:
        p.error("a command, at least 32 MiB and CPU rate in 1..100 are required")
    log = args.log.resolve()
    log.parent.mkdir(parents=True, exist_ok=True)
    cwd = str(args.cwd.resolve())
    limit = args.limit_mib << 20
    start = time.time()
    job = kernel32.CreateJobObjectW(None, None)
    check(job, "CreateJobObjectW")
    process = thread = None
    result = 125
    try:
        info = EXTENDED_LIMITS()
        info.BasicLimitInformation.LimitFlags = (
            LIMIT_PROCESS_MEMORY | LIMIT_JOB_MEMORY | LIMIT_KILL_ON_JOB_CLOSE)
        info.ProcessMemoryLimit = limit
        info.JobMemoryLimit = limit
        check(kernel32.SetInformationJobObject(job, EXTENDED_CLASS,
            C.byref(info), C.sizeof(info)), "SetInformationJobObject")
        cpu = CPU_RATE_CONTROL(CPU_RATE_ENABLE | CPU_RATE_HARD_CAP,
            args.cpu_rate * 100)
        check(kernel32.SetInformationJobObject(job, CPU_RATE_CLASS,
            C.byref(cpu), C.sizeof(cpu)), "SetInformationJobObject(CPU hard cap)")
        # Open with 'xb': a receipt from an earlier run is never overwritten.
        with log.open("xb") as output, open(os.devnull, "rb") as devnull:
            out_handle = msvcrt.get_osfhandle(output.fileno())
            in_handle = msvcrt.get_osfhandle(devnull.fileno())
            check(kernel32.SetHandleInformation(out_handle, HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT),
                "SetHandleInformation(output)")
            check(kernel32.SetHandleInformation(in_handle, HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT),
                "SetHandleInformation(input)")
            startup = STARTUPINFO()
            startup.cb = C.sizeof(startup)
            startup.dwFlags = STARTF_USESTDHANDLES
            startup.hStdInput = in_handle
            startup.hStdOutput = out_handle
            startup.hStdError = out_handle
            pi = PROCESS_INFORMATION()
            cmdline = subprocess.list2cmdline(command)
            check(kernel32.CreateProcessW(None, C.create_unicode_buffer(cmdline),
                None, None, True, CREATE_SUSPENDED | CREATE_UNICODE_ENVIRONMENT |
                BELOW_NORMAL_PRIORITY_CLASS,
                None, cwd, C.byref(startup), C.byref(pi)), "CreateProcessW: " + cmdline)
            process, thread = pi.hProcess, pi.hThread
            try:
                check(kernel32.AssignProcessToJobObject(job, process),
                    "AssignProcessToJobObject (before ResumeThread)")
                previous = kernel32.ResumeThread(thread)
                if previous == INFINITE:
                    check(False, "ResumeThread")
                wait_ms = INFINITE if args.timeout_seconds <= 0 else args.timeout_seconds * 1000
                status = kernel32.WaitForSingleObject(process, wait_ms)
                if status == WAIT_TIMEOUT:
                    check(kernel32.TerminateJobObject(job, 124), "TerminateJobObject(timeout)")
                    kernel32.WaitForSingleObject(process, 5000)
                    result = 124
                elif status == WAIT_OBJECT_0:
                    code = DWORD()
                    check(kernel32.GetExitCodeProcess(process, C.byref(code)), "GetExitCodeProcess")
                    result = int(code.value)
                    if result >= 0x80000000:
                        result -= 0x100000000
                else:
                    check(False, f"WaitForSingleObject returned {status}")
            except BaseException:
                kernel32.TerminateJobObject(job, 125)
                raise
        final = EXTENDED_LIMITS()
        check(kernel32.QueryInformationJobObject(job, EXTENDED_CLASS,
            C.byref(final), C.sizeof(final), None), "QueryInformationJobObject")
        elapsed = time.time() - start
        receipt = (f"COMMAND={cmdline}\nLIMIT_MIB={args.limit_mib}\n"
            f"CPU_RATE_PERCENT={args.cpu_rate}\nPRIORITY=BELOW_NORMAL\n"
            f"PEAK_JOB_BYTES={final.PeakJobMemoryUsed}\n"
            f"PEAK_PROCESS_BYTES={final.PeakProcessMemoryUsed}\n"
            f"ELAPSED_SECONDS={elapsed:.3f}\nRETURN_CODE={result}\nLOG={log}\n")
        print(receipt, end="", flush=True)
        return result
    finally:
        if thread:
            kernel32.CloseHandle(thread)
        if process:
            kernel32.CloseHandle(process)
        kernel32.CloseHandle(job)

if __name__ == "__main__":
    sys.exit(main())
