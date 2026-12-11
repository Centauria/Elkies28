#!/usr/bin/env python3
"""Candidate producer for the actual, already unit-reduced K28 selected core.

Default fresh mode compiles the public native sources and executes a FLINT
nmod determinant producer on the actual signed core. --verified-receipt is an
explicit, read-only cache continuation: parse its exact scalar format and
recompute modular consequences, without claiming a new native deterministic
computation. --source-inputs really replays the current matrix, integer unit
tape, source labels and full-matrix primitive relation before either mode.

Without --source-inputs, the supplied data files are explicit external
boundaries, not facts reconstructed by this invocation. No mode creates a
Lean card theorem or reconstructs an unconstrained integer determinant.
There are no imports of sibling candidate scripts.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
N = 92638
INTEGER = re.compile(r"-?(?:0|[1-9][0-9]*)\Z")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def existing_file(path: Path, label: str) -> Path:
    result = path.resolve(strict=True)
    require(result.is_file(), f"{label} is not a file: {result}")
    return result


def private_directory(path: Path) -> Path:
    result = path.resolve()
    require(result.is_relative_to(ROOT / ".scratch"),
            f"private output must resolve beneath {ROOT / '.scratch'}")
    require(not result.exists(), f"private output already exists: {result}")
    result.mkdir(parents=True, exist_ok=False)
    return result


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def integer(token: str) -> int:
    require(INTEGER.fullmatch(token) is not None,
            f"not a canonical decimal integer: {token[:100]}")
    return int(token)


def put_json(path: Path, value: object) -> None:
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, indent=2)
        stream.write("\n")


def row_ids(path: Path) -> list[int]:
    tokens = path.read_text(encoding="ascii").split()
    require(tokens[:4] == ["K28ROWS1", "149155", "92638", str(N)],
            f"wrong selected-row header: {path}")
    ids = [integer(x) for x in tokens[4:]]
    require(len(ids) == N and all(x < y for x, y in zip(ids, ids[1:])),
            "selected original A row ids are not an increasing enumeration")
    require(ids[0] >= 0 and ids[-1] < 149155 and 4 not in ids,
            "invalid/excluded original A row id")
    return ids


def primitive_summary(path: Path, ids_path: Path, prime: int) -> dict[str, object]:
    """Strict block parser, with the complete integral Bezout identity."""
    ids = row_ids(ids_path)
    text = path.read_text(encoding="ascii").splitlines()
    require(text[:3] == ["K28PRIMITIVE1", f"selected_rows {N}", "excluded_row 4"],
            "wrong K28PRIMITIVE1 prefix")
    require(text[-2:] == ["IDENTITY u*d + sum_j(v_j*c_j) = 1",
                          "RELATION -d*A[4] + sum_j(c_j*selected_row_j) = 0"],
            "wrong primitive/Bezout terminal assertions")
    d_tokens = text[3].split()
    c_tokens = text[4].split()
    require(len(d_tokens) == 2 and d_tokens[0] == "denominator", "bad denominator line")
    require(len(c_tokens) == 2 and c_tokens[0] == "nonzero_coefficients", "bad coefficient count")
    denominator = integer(d_tokens[1])
    nc = integer(c_tokens[1])
    require(denominator > 0 and nc > 0 and len(text) >= nc + 9, "bad primitive block size")
    coefficients: dict[int, int] = {}
    for line in text[5:5 + nc]:
        fields = line.split()
        require(len(fields) == 4 and fields[0] == "coefficient", "bad coefficient entry")
        index, original, value = map(integer, fields[1:])
        require(0 <= index < N and index not in coefficients and value != 0,
                "duplicate/out-of-range/zero coefficient")
        require(ids[index] == original, "selected B index does not map to original A row")
        coefficients[index] = value
    u_tokens = text[nc + 5].split()
    v_tokens = text[nc + 6].split()
    require(len(u_tokens) == 2 and u_tokens[0] == "bezout_u", "bad bezout_u")
    require(len(v_tokens) == 2 and v_tokens[0] == "nonzero_bezout_coefficients", "bad Bezout count")
    u, nv = integer(u_tokens[1]), integer(v_tokens[1])
    require(nv >= 0 and len(text) == nc + nv + 9, "bad Bezout block size")
    bezout: dict[int, int] = {}
    for line in text[nc + 7:nc + 7 + nv]:
        fields = line.split()
        require(len(fields) == 3 and fields[0] == "bezout_coefficient", "bad Bezout coefficient")
        index, value = map(integer, fields[1:])
        require(0 <= index < N and index not in bezout and value != 0, "invalid Bezout coefficient")
        bezout[index] = value
    sum_term = sum(v * coefficients.get(j, 0) for j, v in bezout.items())
    require(u * denominator + sum_term == 1, "integral Bezout identity fails")
    require(math.gcd(denominator, *coefficients.values()) == 1, "primitive gcd fails")
    require(math.gcd(denominator, prime) == 1, "denominator is noninvertible at this prime")
    return {
        "selected_B_rows": N,
        "d_bits": denominator.bit_length(),
        "nonzero_c": nc,
        "nonzero_bezout_coefficients": nv,
        "integral_bezout_identity_rechecked": True,
        "primitive_gcd_rechecked": True,
        "d_mod_prime": denominator % prime,
        "full_matrix_primitive_relation_replayed_here": False,
        "direction": "c*B = d*A[4]",
        "excluded_original_A_row_zero_based": 4,
    }


def prepare_sources(directory: Path, output: Path, threads: int) -> dict[str, Path]:
    """Regenerate the core and primitive relation from the actual current matrix.

    This is an authenticated-input mode, not reuses of an arbitrary directory called
    `selected`. The existing public verifier, not an independent JSON assertion,
    establishes c*B=d*A[4] over every retained matrix column.
    """
    inputs = directory.resolve(strict=True)
    require(inputs.is_dir(), "--source-inputs must be a directory")
    names = ("v2minor.ids", "v2minor.pivots", "inact64.ops", "dixon-extra4-full.cert")
    rowids, pivots, operations, certificate = [existing_file(inputs / name, name) for name in names]
    data = output / "prepared"
    data.mkdir()
    global_index = HERE.parent
    python = Path(getattr(sys, "_base_executable", sys.executable)).resolve(strict=True)
    matrix, decoded = data / "actual.sparse", data / "decoded.sparse"
    invoke(["lake", "env", "lean", "-j1", "--run", str(global_index / "ExportSigned.lean"),
            str(matrix)], data, "current-matrix-export")
    invoke([str(python), "-B", str(global_index / "source_matrix.py"), "export",
            str(ROOT), str(decoded)], data, "independent-source-export")
    invoke([str(python), "-B", str(global_index / "source_matrix.py"), "compare",
            str(matrix), str(decoded)], data, "current-matrix-comparison")
    selected = data / "selected.sparse"
    invoke([str(python), "-B", str(global_index / "SelectRows.py"), str(matrix), str(selected),
            str(rowids), "--replay"], data, "select-actual-rows")
    clang = shutil.which("clang++")
    require(clang is not None, "source preparation requires clang++")
    reducer = data / "unit-bridge.exe"
    invoke([clang, "-O3", "-std=c++17", str(HERE / "unit_bridge.cpp"), "-o", str(reducer)],
           data, "compile-source-unit-replay")
    core, core_map, core_index = data / "core.sparse", data / "core.map", data / "core.index"
    invoke([str(reducer), str(selected), str(pivots), str(core), str(core_map), str(core_index)],
           data, "replay-actual-unit-tape", native_progress=True)
    primitive = data / "primitive.txt"
    verifier = ROOT / "research/elkies28-rank/checks/K28CRT/GlobalWitness.py"
    invoke([str(python), "-B", str(HERE / "export_primitive.py"), "--verify-module", str(verifier),
            "--matrix", str(matrix), "--rows", str(rowids), "--ops", str(operations),
            "--cert", str(certificate), "--output", str(primitive)], data,
           "replay-full-matrix-primitive-relation")
    return {"core": core, "core_map": core_map, "core_index": core_index,
            "primitive": primitive, "row_ids": rowids}


def label_record(index_path: Path, map_path: Path, core_path: Path,
                 replayed: bool = False) -> dict[str, object]:
    """Check labels/sign; replayed=True only when the sparse-unit tape just ran."""
    lines = index_path.read_text(encoding="ascii").splitlines()
    require(len(lines) == 12 and lines[0].split() == ["K28SELECTEDCORE1", "15746", "15746"],
            "wrong K28SELECTEDCORE1 header/trailing data")
    rows_text, columns_text = lines[1].split(maxsplit=1), lines[2].split(maxsplit=1)
    require(rows_text[0] == "original_selected_row_ids", "missing selected B row labels")
    require(columns_text[0] == "original_retained_column_ids", "missing retained B column labels")
    b_rows = list(map(integer, rows_text[1].split()))
    b_columns = list(map(integer, columns_text[1].split()))
    require(len(b_rows) == len(b_columns) == 15746, "wrong label counts")
    for labels in (b_rows, b_columns):
        require(0 <= labels[0] <= labels[-1] < N, "labels outside selected B coordinates")
        require(all(x < y for x, y in zip(labels, labels[1:])), "labels not strictly increasing")
    fields: dict[str, str] = {}
    for line in lines[3:]:
        words = line.split(maxsplit=1)
        require(len(words) == 2 and words[0] not in fields, f"bad label record: {line[:80]}")
        fields[words[0]] = words[1]
    expected = {
        "pivots": "76892", "row_additions": "1418963",
        "physical_row_permutation": "identity_after_pivot_row_deletion",
        "output_column_order": "ascending_original_column_labels",
        "pivot_unit_sign": "1", "active_label_cofactor_sign": "-1",
        "core_output_row_permutation_sign": "1", "selected_to_core_det_sign": "-1",
        "RELATION": "det_selected = (-1) * det_core",
    }
    require(fields == expected, f"unit/sign metadata mismatch: {fields}")
    tokens = map_path.read_text(encoding="ascii").split()
    require(tokens[:2] == ["15746", "15746"], "core map dimensions")
    values = [integer(token) for token in tokens[2:]]
    require(len(values) == 2 * 15746, "core map must have two one-label-per-line vectors")
    map_rows, map_columns = values[:15746], values[15746:]
    require(map_rows == b_rows and map_columns == b_columns,
            "core physical/local labels differ from signed index labels")
    with core_path.open("r", encoding="ascii", newline="") as stream:
        require(stream.readline().split() == ["15746", "15746"], "core CSR dimensions")
    return {
        **fields,
        "core_dimension": 15746,
        "original_selected_B_row_labels_sha256": digest(index_path),
        "original_selected_B_row_labels_mapped_to_A_via": "row_ids[B_index]",
        "retained_column_axis": "original B columns 0..92637",
        "core_CSR_column_axis": "local dense indices 0..15745",
        "exact_unit_tape_replayed_here": replayed,
        "source_replay_or_serialized_boundary": ("public sparse-unit replay actually executed" if replayed else
                                               "serialized labels/sign and map agreement; no new unit reduction claim"),
    }


RECEIPT_ORDER = [
    "prime", "threads", "flint_threads", "flint_version", "core_dimension",
    "original_matrix_nonzeros", "algorithm", "core_det_mod_prime",
    "independent_lu_det_mod_prime", "relative_sign", "selected_det_mod_prime",
    "rank_mod_prime", "cpu_seconds_builtin", "cpu_seconds_lu", "STATUS",
]


def modular_receipt(path: Path, prime: int, threads: int) -> dict[str, object]:
    """Exact 16-line native format check; timing is not treated as arithmetic."""
    lines = path.read_bytes().decode("ascii").splitlines()
    require(len(lines) == 16 and lines[0] == "K28_SELECTED_MODDET1", "noncanonical receipt length/header")
    fields: dict[str, str] = {}
    for line, expected_key in zip(lines[1:], RECEIPT_ORDER):
        words = line.split()
        require(len(words) == 2 and words[0] == expected_key, f"wrong raw receipt field: {line}")
        fields[expected_key] = words[1]
    require(fields["flint_version"] == "3.6.0", "unexpected FLINT ABI version")
    require(fields["algorithm"] == "nmod_mat_det_plus_classical_lu", "unexpected native algorithm")
    unsigned = {}
    for key in ("prime", "threads", "flint_threads", "core_dimension",
                "original_matrix_nonzeros", "core_det_mod_prime",
                "independent_lu_det_mod_prime", "selected_det_mod_prime", "rank_mod_prime"):
        unsigned[key] = integer(fields[key])
        require(unsigned[key] >= 0, f"negative unsigned field {key}")
    p = unsigned["prime"]
    require(p == prime and all(p % n for n in range(2, math.isqrt(p) + 1)),
            "wrong/nonprime modulus")
    require(unsigned["threads"] == threads and unsigned["flint_threads"] == threads,
            "receipt native thread count differs from requested")
    require(unsigned["core_dimension"] == unsigned["rank_mod_prime"] == 15746, "wrong core rank/dimension")
    require(unsigned["original_matrix_nonzeros"] == 11987260, "wrong core nnz")
    require(integer(fields["relative_sign"]) == -1, "not the signed selected/core relation required here")
    core = unsigned["core_det_mod_prime"]
    lu = unsigned["independent_lu_det_mod_prime"]
    selected = unsigned["selected_det_mod_prime"]
    require(0 < core < p and core == lu and selected == (-core) % p,
            "native determinant/sign agreement does not hold")
    for key in ("cpu_seconds_builtin", "cpu_seconds_lu"):
        require(re.fullmatch(r"[0-9]+[.][0-9]{6}", fields[key]) is not None,
                f"noncanonical native timing field: {key}")
    require(fields["STATUS"] == "exact_modular_nonzero_candidate_only_no_integer_determinant",
            "receipt does not preserve modular-only status")
    return {
        **fields, "prime": p, "core_det_mod_prime": core,
        "independent_lu_det_mod_prime": lu, "selected_det_mod_prime": selected,
        "exact_modular_nonzero": True,
        "native_determinant_recomputed_here": False,
        "raw_receipt_sha256": digest(path),
        "raw_receipt_lines": len(lines),
    }


def bounded_ratio(receipt: dict[str, object], primitive: dict[str, object], bound: int) -> dict[str, object]:
    p = int(receipt["prime"])
    require(bound > 0 and p > 2 * bound, "strict quotient bound needs p > 2H")
    det = int(receipt["selected_det_mod_prime"])
    d = int(primitive["d_mod_prime"])
    residue = det * pow(d, -1, p) % p
    alternatives = [residue, (-residue) % p]
    accepted = [x for x in alternatives if 0 < x < bound]
    require(residue != 0 and len(accepted) == 1, "bounded positive ratio is not uniquely determined")
    return {
        "formula": "det(B)/d == R (mod p); Q=|det(B)|/d is positive integer under external index interpretation",
        "R_mod_p": residue,
        "centered_R": residue if residue <= p // 2 else residue - p,
        "absolute_value_candidates": alternatives,
        "external_strict_Q_bound_H": bound,
        "Q_under_that_external_bound": accepted[0],
        "external_bound_is_a_component_input_not_a_residue_theorem": True,
        "integer_determinant_reconstructed": False,
    }


NATIVE_PROGRESS = re.compile(
    r"(?:audited_replay_complete pivots=[0-9]+ core_rows=[0-9]+ nonzero_rows=[0-9]+ "
    r"core_cols=[0-9]+ nonzero_cols=[0-9]+ nnz=[0-9]+ peak_nnz=[0-9]+ max_abs=[0-9]+ "
    r"row_adds=[0-9]+ merge_work=[0-9]+(?: inactive_cols=[0-9]+ unknown_cols=[0-9]+)?"
    r"(?: next_score=[0-9]+)?\n)+\Z")


def invoke(command: list[str], output: Path, name: str, runtime: Path | None = None,
           threads: int | None = None, native_progress: bool = False) -> None:
    """One genuinely executed native command, retaining stderr and the direct peak."""
    command = [str(part) for part in command]
    environment = os.environ.copy()
    environment.pop("PYTHONOPTIMIZE", None)
    if runtime is not None:
        environment["PATH"] = str(runtime) + os.pathsep + environment.get("PATH", "")
    environment["PYTHONIOENCODING"] = "utf-8"
    if threads is not None:
        environment.update(OPENBLAS_NUM_THREADS=str(threads), OMP_NUM_THREADS=str(threads),
                           FLINT_NUM_THREADS=str(threads))
    print(f"NATIVE_COMMAND {name} {json.dumps(command)}", flush=True)
    started = datetime.datetime.now(datetime.timezone.utc)
    begun = time.perf_counter()
    with (output / f"{name}.stdout.txt").open("x", encoding="utf-8", newline="\n") as out, \
         (output / f"{name}.stderr.txt").open("x", encoding="utf-8", newline="\n") as err:
        process = subprocess.Popen(command, cwd=ROOT, env=environment, stdin=subprocess.DEVNULL,
                                   stdout=out, stderr=err)
        with process:
            returncode = process.wait()
            peak_kib = None
            if os.name == "nt":
                import ctypes
                import ctypes.wintypes as wintypes
                # Use the documented Windows structure, not sampled resource averages.
                class Memory(ctypes.Structure):
                    _fields_ = [("cb", wintypes.DWORD), ("page_fault_count", wintypes.DWORD)] + [
                        (key, ctypes.c_size_t) for key in ("peak_rss", "rss", "quota_peak_paged",
                        "quota_paged", "quota_peak_nonpaged", "quota_nonpaged", "pagefile_usage",
                        "peak_pagefile_usage")]
                memory = Memory()
                memory.cb = ctypes.sizeof(memory)
                fn = ctypes.WinDLL("psapi").GetProcessMemoryInfo
                fn.argtypes = (wintypes.HANDLE, ctypes.POINTER(Memory), wintypes.DWORD)
                fn.restype = wintypes.BOOL
                require(fn(wintypes.HANDLE(int(process._handle)), ctypes.byref(memory), memory.cb) != 0,
                        "GetProcessMemoryInfo failed")
                peak_kib = memory.peak_rss // 1024
    record = {"name": name, "argv": command, "start_utc": started.isoformat(),
              "end_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "elapsed_seconds": time.perf_counter() - begun, "returncode": returncode,
              "direct_child_peak_kib": peak_kib, "stderr_bytes": (output / f"{name}.stderr.txt").stat().st_size}
    put_json(output / f"{name}.command.json", record)
    require(returncode == 0, f"{name} failed with return code {returncode}")
    if native_progress:
        stderr = (output / f"{name}.stderr.txt").read_text(encoding="ascii")
        require(NATIVE_PROGRESS.fullmatch(stderr) is not None,
                f"{name} wrote stderr not exactly matching documented native progress")
    else:
        require(record["stderr_bytes"] == 0, f"{name} wrote stderr; the command is not certified clean")


def compile_native(args: argparse.Namespace, output: Path) -> Path:
    require(os.name == "nt", "the pinned FLINT C ABI/import-library build in this component is native Windows")
    if args.native_exe is not None:
        return existing_file(args.native_exe, "native_exe")
    require(args.flint_include is not None and args.flint_library is not None,
            "fresh compilation needs --flint-include and --flint-library, or an explicitly tested --native-exe")
    include = args.flint_include.resolve(strict=True)
    require(include.is_dir() and (include / "flint.h").is_file(), "FLINT include directory is invalid")
    library = existing_file(args.flint_library, "flint_import_library")
    clang = shutil.which("clang++")
    require(clang is not None, "native clang++ is required")
    executable = output / "flint-mod-det.exe"
    invoke([clang, "-O2", "-std=c++17", "-rtlib=compiler-rt", f"-I{include}",
            str(HERE / "flint_mod_det.cpp"), str(library), "-o", str(executable)],
           output, "compile-flint")
    return executable


def small_controls(args: argparse.Namespace, output: Path, executable: Path, runtime: Path) -> None:
    """Compile the unit/sign replay afresh and check several real small DLL runs."""
    clang = shutil.which("clang++")
    require(clang is not None, "small sign controls require clang++")
    controls = output / "controls"
    controls.mkdir()
    python = Path(getattr(sys, "_base_executable", sys.executable)).resolve(strict=True)
    invoke([str(python), "-B", str(HERE / "selftest_sign.py"), "--compiler", clang,
            "--output-dir", str(controls / "sign")], controls, "integer-sign-controls",
           native_progress=True)
    invoke([str(python), "-B", str(HERE / "selftest_mod_det.py"), "--checker", str(executable),
            "--sign-samples", str(controls / "sign"), "--output-dir", str(controls / "flint"),
            "--prime", "1000000007"], controls, "flint-reference-controls", runtime=runtime)
    print("FRESH_NATIVE_UNIT_AND_FLINT_SMALL_CONTROLS_PASS (public source compiled above)", flush=True)


def describe_data(args: argparse.Namespace) -> dict[str, Path]:
    return {key: existing_file(getattr(args, key), key)
            for key in ("core", "core_map", "core_index", "primitive", "row_ids")}


def live_native(args: argparse.Namespace, data: dict[str, Path], output: Path) -> Path:
    """The only native-launching branch."""
    require(args.runtime is not None, "default fresh-native mode requires --runtime")
    executable = compile_native(args, output)
    runtime = args.runtime.resolve(strict=True)
    require(runtime.is_dir() and (runtime / "libflint.dll").is_file(),
            "runtime must contain the actual FLINT 3.6.0 DLL")
    small_controls(args, output, executable, runtime)
    args.native_exe = executable
    receipt = output / "native-moddet.receipt"
    command = [str(executable), str(data["core"]), str(data["core_map"]),
               str(data["core_index"]), str(args.prime), str(args.threads),
               "-1", str(receipt), "classical"]
    print("FRESH_NATIVE_PRODUCER_START " + json.dumps(command), flush=True)
    invoke(command, output, "native", runtime=runtime, threads=args.threads)
    return receipt


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--private-output", type=Path, required=True,
                        help="new directory below the repository .scratch; never overwrites")
    for name in ("core", "core-map", "core-index", "primitive", "row-ids"):
        parser.add_argument("--" + name, type=Path,
                            help="explicit data; alternatively use --source-inputs to regenerate all five")
    parser.add_argument("--source-inputs", type=Path,
                        help="directory containing v2minor.ids/pivots, operation tape and row-4 certificate")
    parser.add_argument("--native-exe", type=Path, help="previously compiled source executable, if not compiling here")
    parser.add_argument("--runtime", type=Path, help="native FLINT DLL directory, required in fresh-native mode")
    parser.add_argument("--flint-include", type=Path, help="FLINT 3.6.0 Windows include directory")
    parser.add_argument("--flint-library", type=Path, help="import library built from the public .def and actual DLL")
    parser.add_argument("--verified-receipt", type=Path, default=None,
                        help="named cache; verifies its exact scalar format but explicitly does not execute native")
    parser.add_argument("--prime", type=int, default=1000000007)
    parser.add_argument("--threads", type=int, choices=(1, 2), default=2)
    parser.add_argument("--strict-quotient-bound", type=int, required=True,
                        help="external component boundary for Q, not inferred from a residue")
    return parser


def main(argv: list[str] | None = None) -> int:
    # The verifier uses explicit checks, not Python assert statements.
    require(sys.version_info[:2] == (3, 12) and sys.flags.optimize == 0,
            "requires Python 3.12 without -O/PYTHONOPTIMIZE")
    args = build_parser().parse_args(argv)
    output = private_directory(args.private_output)
    require(args.prime == 1000000007 and args.strict_quotient_bound == 2097152,
            "this concrete component pins prime=1000000007 and the separately verified bound 2^21")
    sources_prepared = args.source_inputs is not None
    if sources_prepared:
        require(all(getattr(args, key) is None for key in
                    ("core", "core_map", "core_index", "primitive", "row_ids")),
                "source-inputs regenerates all five inputs; do not mix partial cached data")
        data = prepare_sources(args.source_inputs, output, args.threads)
    else:
        data = describe_data(args)
    for key, value in data.items():
        setattr(args, key, value)
    labels = label_record(data["core_index"], data["core_map"], data["core"], sources_prepared)
    primitive = primitive_summary(data["primitive"], data["row_ids"], args.prime)
    primitive["full_matrix_primitive_relation_replayed_here"] = sources_prepared
    inputs = {key: {"path": str(path), "sha256": digest(path)} for key, path in data.items()}
    output_data: dict[str, Path] = {"output": output}
    put_json(output / "input-hashes.json", {
        "hashes_identify_witness_bytes_not_Lean_proof": True, "inputs": inputs})
    if args.verified_receipt is None:
        receipt_path = live_native(args, data, output)
        output_data["executable"] = existing_file(args.native_exe, "native_exe")
        mode, fresh = "fresh_native_producer", True
        put_json(output / "executable-hashes.json", {"native_executable": {
            "path": str(output_data["executable"]), "sha256": digest(output_data["executable"])},
            "identity_of_external_arithmetic_binary_only": True})
    else:
        require(args.native_exe is None and args.runtime is None and
                args.flint_include is None and args.flint_library is None,
                "cache mode must not mix cached receipt with native launching/building options")
        receipt_path = existing_file(args.verified_receipt, "verified_receipt")
        mode, fresh = "verified_receipt_cache_continuation", False
        print("CACHE_CONTINUATION_NO_NATIVE_EXECUTION", flush=True)
    receipt = modular_receipt(receipt_path, args.prime, args.threads)
    receipt["native_determinant_recomputed_here"] = fresh
    ratio = bounded_ratio(receipt, primitive, args.strict_quotient_bound)
    result = {
        "status": "EXTERNAL_MODULAR_COMPONENT_ONLY_NOT_A_LEAN_GLOBAL_CARD",
        "mode": mode,
        "fresh_native_moddet_executed": fresh,
        "cached_receipt_is_new_computational_proof": False,
        "native_receipt": str(receipt_path),
        "native_receipt_sha256": digest(receipt_path),
        "receipt": receipt,
        "signed_unit_label_boundary": labels,
        "primitive": primitive,
        "bounded_positive_ratio": ratio,
        "unit_tape_replayed_here": sources_prepared,
        "full_matrix_primitive_relation_replayed_here": sources_prepared,
        "current_matrix_export_and_independent_source_comparison": sources_prepared,
        "strict_bound_is_external_K28GlobalIndex_input_not_derived_here": True,
        "integer_determinant_reconstructed": False,
        "Lean_Nat_card_or_class_number_claimed": False,
        "end_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    }
    put_json(output / "result.json", result)
    put_json(output / "output-hashes.json", {
        "identities_of_private_external_outputs_only": True,
        "files": {entry.name: digest(entry) for entry in sorted(output.iterdir()) if entry.is_file()}})
    print(json.dumps({
        "MODE": mode, "FRESH_NATIVE_EXECUTED": fresh,
        "RAW_RECEIPT_SHA256": result["native_receipt_sha256"],
        "DET_CORE": receipt["core_det_mod_prime"],
        "DET_B": receipt["selected_det_mod_prime"], "R": ratio["R_mod_p"],
        "Q_WITH_EXTERNAL_BOUND_ONLY": ratio["Q_under_that_external_bound"],
        "RESULT": str(output / "result.json"),
        "NOT_YET": "integer determinant, Lean global card, class number"}, indent=2))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, OSError) as error:
        print(f"EXACT_MINOR_REPLAY_ERROR {error}", file=sys.stderr, flush=True)
        raise SystemExit(1)
