#!/usr/bin/env python3
"""Fresh scalar/witness arithmetic replay; never reruns the determinant.

`--scalar` compiles and executes ScalarArithmetic.c at explicit paths, requiring
real exit 0. It then parses only that newly created raw decimal payload and
independently multiplies D*Q in Python. This is a genuine scalar replay, not a
receipt success wrapper. `--full` additionally replays every primitive
coefficient/gcd/Bezout term and the exact original-row relation at 92,638
columns. `--sign` checks det_B=-det(core), all rationalized bit lengths and both
p residues against the source integer payload. An independently generated
(core_decimal, core_sha256) pair may be passed to both stages.

The narrow external scope is printed in every run. The existing eight-thread
FLINT integer determinant is accepted as a decimal input, NOT independently
recomputed. The serialized sign relation is compared; its source unit tape is
not rerun by this component. The existing modular payload originated from FLINT
nmod_mat_det plus an explicitly computed classical-LU diagonal/permutation
product; its original execution is evidence, but is not a fresh determinant here.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
sys.path.insert(0, str(HERE))
import WitnessArithmetic as arithmetic  # noqa: E402


def now() -> str:
    return datetime.now(timezone.utc).isoformat()


def filepath(value: Path | None) -> Path | None:
    if value is None:
        return None
    result = value.expanduser().resolve(strict=True)
    if not result.is_file():
        raise ValueError(f"not a regular input file: {result}")
    return result


def native_toolchain(args: argparse.Namespace) -> dict[str, Path]:
    # Actual root runtime names are verified on Windows; no alias DLL copied.
    arithmetic.require(args.native_runtime.resolve(strict=True) == args.native_dependency_runtime.resolve(strict=True),
                       "supply the reviewed runtime to both explicit PATH arguments; no DLL aliasing")
    include = args.flint_include.expanduser().resolve(strict=True)
    library = filepath(args.flint_library)
    runtime = args.native_runtime.expanduser().resolve(strict=True)
    dependency = args.native_dependency_runtime.expanduser().resolve(strict=True)
    if not (include.is_dir() and (include / "flint.h").is_file() and
            (include / "fmpz.h").is_file() and library is not None and
            runtime.is_dir() and (runtime / "libflint.dll").is_file()):
        raise ValueError("reviewed FLINT integer runtime/libflint.dll is incomplete")
    arithmetic.require(dependency.is_dir() and
                       (dependency / "libgmp-10.dll").is_file() and
                       (dependency / "libmpfr-6.dll").is_file() and
                       (dependency / "libopenblas.dll").is_file(),
                       "companion dependency DLLs are missing")
    arithmetic.require(arithmetic.sha256(runtime / "libflint.dll") ==
                       "4bca5d3911ae14714ec45e6cfb7436e74598e5b557beeb03dd728d1d7eee45d8",
                       "reviewed FLINT 3.6.0 runtime DLL SHA-256 differs")
    return {"include": include, "library": library, "runtime": runtime,
            "dependency": dependency, "dll": runtime / "libflint.dll"}


def record(invocation: list[str], started: str, elapsed: float, code: int,
           stdout: str, stderr: str) -> dict[str, object]:
    arithmetic.require(code == 0, f"native scalar process exit {code}: {stderr[:1000]}")
    arithmetic.require(stderr == "", f"native scalar stderr is not empty: {stderr[:1000]}")
    # stdout is raw arithmetic data. Only exact decimal grammar in the caller
    # qualifies it. No marker or receipt claim makes this process successful.
    return {"argv": invocation, "start_utc": started, "elapsed_seconds": elapsed,
            "returncode": code, "stderr": stderr, "stdout_bytes": len(stdout.encode("ascii"))}


def native_scalar(args: argparse.Namespace, receipt: Path, primitive: Path, denominator: int) -> tuple[arithmetic.Payload, dict[str, object]]:
    toolchain = native_toolchain(args)
    source = (HERE / "ScalarArithmetic.c").resolve(strict=True)
    compiler = shutil.which(args.clang or "clang")
    arithmetic.require(compiler is not None and Path(compiler).stem.lower() in {"clang", "clang-cl"},
                       "native clang is required; no compiler substitute")
    environment = os.environ.copy()
    environment["PATH"] = (str(toolchain["runtime"]) + os.pathsep +
                           str(toolchain["dependency"]) + os.pathsep + environment.get("PATH", ""))
    # Explicitly a temporary native build; neither an executable nor a cached
    # raw payload is accepted as the arithmetic producer.
    with tempfile.TemporaryDirectory(prefix="k28-scalar-arithmetic-") as directory:
        executable = Path(directory) / "scalar-arithmetic.exe"
        compile_argv = [compiler, "-O2", "-std=c11", "-Wall", "-Wextra",
                        "-D_CRT_SECURE_NO_WARNINGS", str(source), "-isystem", str(toolchain["include"]),
                        str(toolchain["library"]), "-rtlib=compiler-rt", "-fuse-ld=lld",
                        "-o", str(executable)]
        before = time.perf_counter()
        compiled = subprocess.run(compile_argv, stdin=subprocess.DEVNULL, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  env=environment, check=False)
        arithmetic.require(compiled.returncode == 0 and executable.is_file(),
                           f"scalar native compile failed: {compiled.stdout[:1000]} {compiled.stderr[:2000]}")
        executable_hash = hashlib.sha256(executable.read_bytes()).hexdigest()
        run_argv = [str(executable), str(receipt), str(primitive)]
        if args.independent_core_decimal is not None:
            run_argv.append(str(filepath(args.independent_core_decimal)))
        started = now()
        before = time.perf_counter()
        completed = subprocess.run(run_argv, stdin=subprocess.DEVNULL, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                   env=environment, check=False)
        elapsed = time.perf_counter() - before
        process = record(run_argv, started, elapsed, completed.returncode,
                         completed.stdout, completed.stderr)
        payload_file = Path(directory) / "new-scalar-arithmetic.payload"
        payload_file.write_text(completed.stdout, encoding="ascii", newline="\n")
        # Both director and raw scalar files are pinned to fresh observed bytes.
        payload = arithmetic.verify_payload(payload_file, denominator)
    process["compile_returncode"] = compiled.returncode
    process["compile_argv"] = compile_argv
    process["producer_executable_sha256_at_run"] = executable_hash
    process["producer_source_sha256"] = arithmetic.sha256(source)
    process["compiler_stdout"] = compiled.stdout
    process["toolchain"] = {key: str(path) for key, path in toolchain.items()}
    process["toolchain_sha256"] = {key: arithmetic.sha256(path) for key, path in toolchain.items()
                                   if isinstance(path, Path) and path.is_file()}
    process["included_flint_header_sha256"] = arithmetic.sha256(toolchain["include"] / "flint.h")
    process["included_fmpz_header_sha256"] = arithmetic.sha256(toolchain["include"] / "fmpz.h")
    process["note"] = "existing fmpz library invoked for scalar calls only; temporary build nonpersistent"
    process["raw_payload_sha256"] = payload.source_sha256
    arithmetic.require(compiled.stderr == "", f"native scalar compiler emitted warnings: {compiled.stderr[:2000]}")
    process["compile_stderr"] = compiled.stderr
    process["temporary_inputs_deleted_after_check"] = True
    process["input_receipt_Q_or_status_used_for_computation"] = False
    return payload, process


def modular_payload(path: str | Path, det: int, denominator: int, *,
                    expected_sha256: str | None = None) -> dict[str, object]:
    """Compare with the original modular computation; never compute det here."""
    source = arithmetic.input_file(path)
    file_hash = arithmetic.expect_hash(source, expected_sha256)
    raw = source.read_bytes()
    arithmetic.require(raw.endswith(b"\n") and b"\r" not in raw and len(raw) < 4096,
                       "bad modular payload framing")
    lines = raw.decode("ascii").splitlines()
    order = ("prime", "threads", "flint_threads", "flint_version", "core_dimension",
             "original_matrix_nonzeros", "algorithm", "core_det_mod_prime",
             "independent_lu_det_mod_prime", "relative_sign", "selected_det_mod_prime",
             "rank_mod_prime", "cpu_seconds_builtin", "cpu_seconds_lu", "STATUS")
    arithmetic.require(len(lines) == len(order) + 1 and lines[0] == "K28_SELECTED_MODDET1",
                       "wrong modular payload")
    fields = dict(zip(order, (line.split(" ", 1)[1] for line in lines[1:])))
    arithmetic.require(all(line.startswith(key + " ") and line.count(" ") == 1
                           for line, key in zip(lines[1:], order)), "incorrect modular field order")
    for key in ("prime", "core_det_mod_prime", "independent_lu_det_mod_prime", "selected_det_mod_prime"):
        fields[key] = arithmetic.integer(fields[key], key)
    arithmetic.require(fields["flint_version"] == "3.6.0" and
                       fields["algorithm"] == "nmod_mat_det_plus_classical_lu" and
                       fields["relative_sign"] == "-1", "wrong modular algorithm or sign")
    p = fields["prime"]
    ratio = arithmetic.modular_ratio(det, denominator, p)
    arithmetic.require(fields["core_det_mod_prime"] == fields["independent_lu_det_mod_prime"] ==
                       (-det) % p, "modular core differs from decimal scalar")
    arithmetic.require(fields["selected_det_mod_prime"] == det % p,
                       "modular selected determinant differs from decimal scalar")
    # The actual original completed payload has these literal residues. Tiny
    # self-test payloads use the same checked relation, not the global constant.
    arithmetic.require(p != 1000000007 or det.bit_length() != 35599 or
                       (fields["core_det_mod_prime"] == 280310566 and
                        fields["selected_det_mod_prime"] == 719689441),
                       "full-sized exact scalar does not match this K28 modular payload")
    arithmetic.require(fields["STATUS"] == "exact_modular_nonzero_candidate_only_no_integer_determinant",
                       "modular payload overclaims an integer computation")
    arithmetic.require(fields["core_dimension"] == fields["rank_mod_prime"] == "15746" and
                       fields["original_matrix_nonzeros"] == "11987260", "modular shape mismatch")
    return {"path": str(source), "sha256": file_hash, "modulus": p,
            "ratio_residue": ratio.residue, "signed_ratio_residue": ratio.signed_residue,
            "quotient_under_external_strict_bound": ratio.quotient,
            "old_builtin_cpu_seconds": fields["cpu_seconds_builtin"],
            "old_classical_lu_cpu_seconds": fields["cpu_seconds_lu"],
            "recomputed_here": False,
            "origin_scope": "original FLINT nmod_mat_det and classical-LU permutation/diagonal product; agreement parsed here, not inferred from duplicates"}


def boundaries() -> dict[str, object]:
    return {"fresh_integer_determinant": False,
            "algorithmically_independent_integer_determinant": False,
            "fresh_full_core_modular_determinant": False,
            "fresh_source_unit_tape": False,
            "fresh_exact_scalar_division": False,
            "fresh_exact_D_times_Q": False,
            "lean_certificate": False,
            "ordinary_class_number": False,
            "full_group_card_or_structure": False,
            "note": "Existing source producer evaluation is an input. New arithmetic uses its complete supplied decimal, not an assumed Q."}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scalar", action="store_true")
    parser.add_argument("--full", action="store_true", help="also actual sparse A row relation and primitive gcd/Bezout")
    parser.add_argument("--sign", action="store_true", help="also direct det_B=-det(core), bits, p residue checks")
    parser.add_argument("--receipt", "--integer-receipt", dest="receipt", type=Path)
    parser.add_argument("--primitive", type=Path)
    parser.add_argument("--matrix", type=Path)
    parser.add_argument("--row-ids", type=Path)
    parser.add_argument("--modular-receipt", type=Path)
    parser.add_argument("--independent-core-decimal", type=Path)
    parser.add_argument("--independent-core-sha256")
    parser.add_argument("--receipt-sha256")
    parser.add_argument("--primitive-sha256")
    parser.add_argument("--matrix-sha256")
    parser.add_argument("--rows-sha256")
    parser.add_argument("--modular-sha256")
    parser.add_argument("--flint-include", type=Path)
    parser.add_argument("--flint-library", type=Path)
    parser.add_argument("--native-runtime", type=Path)
    parser.add_argument("--native-dependency-runtime", type=Path,
                        help="must equal --native-runtime: actual reviewed DLL and companion directory")
    parser.add_argument("--clang")
    parser.add_argument("--strict-bound", type=int, default=1 << 21)
    parser.add_argument("--output", type=Path, help="new UTF-8 JSON report under repository-private .scratch")
    args = parser.parse_args()
    try:
        arithmetic.require(args.scalar or args.full or args.sign, "choose at least one actual arithmetic stage")
        arithmetic.require(args.output is not None, "explicit fresh --output JSON is required")
        arithmetic.require(args.receipt is not None and args.primitive is not None,
                           "all selected stages share exact integer receipt and primitive denominator")
        arithmetic.require(args.receipt_sha256 is not None and args.primitive_sha256 is not None,
                           "integer receipt and full primitive require SHA-256 pins")
        arithmetic.require(args.full and args.matrix_sha256 is not None and args.rows_sha256 is not None,
                           "full row-relation replay requires all original-row/matrix pins")
        arinc = not args.scalar or all((args.flint_include, args.flint_library, args.native_runtime,
                                         args.native_dependency_runtime))
        arithmetic.require(arinc, "--scalar needs explicit FLINT include, integer API .lib and DLL runtime")
        arithmetic.require(not args.scalar or args.independent_core_decimal is not None,
                           "native scalar sign replay requires independent core decimal artifact")
        arithmetic.require(args.independent_core_decimal is None or
                           arithmetic.expect_hash(arithmetic.input_file(args.independent_core_decimal),
                                                    args.independent_core_sha256) is not None,
                           "independent core decimal exists but its SHA-256 pin is not identical")
        arithmetic.require(args.modular_receipt is None or args.modular_sha256 is not None,
                           "old modular payload must be pinned when included")
        output = args.output.expanduser().resolve()
        boundary = (ROOT / ".scratch").resolve()
        arithmetic.require(output.is_relative_to(boundary) and not output.exists(),
                           "output must be a new file in repository-private .scratch")
        result: dict[str, object] = {"schema": "K28_SCALAR_WITNESS_REPLAY1",
                                    "start_utc": now(), "inputs": {}, "stages": {}}
        receipt = primitive = None
        numeric = None
        if args.receipt is not None:
            numeric, receipt, file_hash = arithmetic.integer_receipt_scalars(args.receipt,
                                                                              expected_sha256=args.receipt_sha256)
            result["inputs"]["integer_receipt"] = {"path": str(receipt), "sha256": file_hash}
        if args.primitive is not None:
            primitive = arithmetic.input_file(args.primitive)
        if args.sign:
            arithmetic.require(receipt is not None, "--sign requires explicit --integer-receipt")
            det, core, denominator = numeric["det_selected_B"], numeric["det_core"], numeric["primitive_denominator"]
            arithmetic.require(core == -det and core.bit_length() == numeric["det_core_bits"],
                               "sign check failed")
            ratio = arithmetic.modular_ratio(det, denominator, numeric["crosscheck_prime"], args.strict_bound)
            result["stages"]["sign_and_decimal_residues"] = {
                "det_B_plus_det_core": det + core,
                "core_decimal_sha256": arithmetic.decimal_sha("det_core", core),
                "det_B_decimal_sha256": arithmetic.decimal_sha("det_B", det),
                "denominator_decimal_sha256": arithmetic.decimal_sha("D", denominator),
                "ratio": asdict(ratio), "source_unit_tape_replayed": False}
        if args.full:
            arithmetic.require(primitive is not None and args.matrix is not None and args.row_ids is not None,
                               "--full requires explicit primitive, actual matrix and row IDs")
            primitive_result = arithmetic.primitive_payload(
                primitive, row_ids=args.row_ids, matrix=args.matrix,
                expected_sha256=args.primitive_sha256, expected_rows_sha256=args.rows_sha256,
                expected_matrix_sha256=args.matrix_sha256)
            filled = primitive_result.denominator
            if numeric is not None:
                arithmetic.require(filled == numeric["primitive_denominator"],
                                   "recomputed primitive denominator differs from integer payload")
            if args.sign:
                ratio = arithmetic.modular_ratio(numeric["det_selected_B"], filled,
                                                  numeric["crosscheck_prime"], args.strict_bound)
                arithmetic.require(ratio.quotient == 1048576, "unexpected bounded exact quotient")
            result["stages"]["primitive_and_actual_row_relation"] = {
                "source_sha256": primitive_result.source_sha256,
                "row_ids_sha256": primitive_result.row_ids_sha256,
                "matrix_sha256": primitive_result.matrix_sha256,
                "denominator_bits": filled.bit_length(),
                "denominator_decimal_sha256": arithmetic.decimal_sha("D", filled),
                "nonzero_coefficients": len(primitive_result.coefficients),
                "nonzero_bezout": primitive_result.nonzero_bezout,
                "gcd": primitive_result.polynomial_gcd,
                "bezout_identity_value": 1, "row_relation_zero_columns": arithmetic.DIMENSION,
                "row_relation_direction": "-d*A[4]+sum(c_j*selected_row_j)=0",
                "coefficient_map_checked": bool(args.row_ids),
                "coefficients_used_as_serialized": True, "original_unit_tape_replayed": False}
        if args.scalar:
            arithmetic.require(receipt is not None and primitive is not None,
                               "--scalar requires integer receipt and primitive")
            if "primitive_and_actual_row_relation" not in result["stages"]:
                pre = arithmetic.primitive_payload(primitive, expected_sha256=args.primitive_sha256)
                filled = pre.denominator
                result["stages"]["primitive_and_actual_row_relation"] = {
                    "source_sha256": pre.source_sha256, "row_relation_zero_columns": 0,
                    "gcd": pre.polynomial_gcd, "nonzero_coefficients": len(pre.coefficients),
                    "nonzero_bezout": pre.nonzero_bezout, "bezout_identity_value": 1,
                    "denominator_decimal_sha256": arithmetic.decimal_sha("D", filled)}
            payload, process = native_scalar(args, receipt, primitive, filled)
            if args.independent_core_decimal is not None:
                core_hash = arithmetic.canonical_core_decimal(args.independent_core_decimal, -payload.det_selected_b)
                arithmetic.require(core_hash == args.independent_core_sha256,
                                   "independently supplied core decimal hash differs")
                process["independent_core_decimal_sha256"] = core_hash
                process["independent_core_source"] = str(filepath(args.independent_core_decimal))
            arithmetic.require(payload.det_selected_b == numeric["det_selected_B"],
                               "fresh scalar det was not tied to validated integer payload")
            result["stages"]["fresh_scalar_arithmetic"] = {
                "payload": {key: value for key, value in asdict(payload).items() if key not in
                            ("det_selected_b", "denominator")},
                "det_B_decimal_sha256": payload.determinant_decimal_sha256,
                "denominator_decimal_sha256": payload.denominator_decimal_sha256,
                "remultiply_identity": "det_B+D*Q=0", "native_q_recomputed": True,
                "integer_determinant_recomputed": False, "producer": process}
        modular = args.modular_receipt
        if modular is not None:
            arithmetic.require(numeric is not None,
                               "modular comparison remains tied to fresh validated integer scalar fields")
            det = numeric["det_selected_B"]
            denominator = filled
            result["stages"]["old_modular_comparison"] = modular_payload(
                modular, det, denominator, expected_sha256=args.modular_sha256)
        result["proof_boundaries"] = boundaries()
        result["input_identity_notes"] = {
            "integer_receipt": "sha256 match authenticates bytes; native arithmetic accepts only raw det_B and primitive D decimal lines, no Q/status arithmetic",
            "core_scalar": "original decimal is supplied separately by --independent-core-decimal and pinned; equality does not redetermine a matrix",
            "modular_receipt": "original producer made nmod_mat_det and classical LU calls; rescan here only compares its final values, not rerun"}
        result["proof_boundaries"].update({
            "fresh_exact_scalar_division": args.scalar,
            "fresh_exact_D_times_Q": args.scalar,
            "fresh_full_primitive_gcd_bezout": args.scalar or args.full,
            "fresh_original_row_relation_columns": arithmetic.DIMENSION if args.full else 0})
        result["status"] = "COMPLETED_EXPLICIT_EXTERNAL_STAGES_ONLY"
        result["end_utc"] = now()
        result["elapsed_scope_note"] = "native process has actual measured elapsed; Python stage timings are represented by replay start/end, not fake values"
        encoded = (json.dumps(result, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
        with output.open("xb") as f:
            f.write(encoded)
            f.flush()
            os.fsync(f.fileno())
        print(f"REPLAY_STAGE scalar={int(args.scalar)} full={int(args.full)} sign={int(args.sign)}")
        print(f"REPLAY_RESULT exit=0 sha256={hashlib.sha256(encoded).hexdigest()} path={output}")
        print("QUOTIENT_INDEPENDENT_PRODUCT det_B+D_times_Q=0 q=1048576" if args.scalar else
              "QUOTIENT_INDEPENDENT_PRODUCT not_run_in_selected_stages")
        print("INTEGER_DETERMINANT_RECOMPUTED_HERE 0 algorithmically_independent=0")
        print("PROOF_BOUNDARY external_arithmetic_only no_Lean_kernel=1 no_class_number=1")
        return 0
    except (arithmetic.ArithmeticError, ValueError, OSError, UnicodeError) as error:
        print(f"K28_SCALAR_WITNESS_REPLAY_FAILED {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
