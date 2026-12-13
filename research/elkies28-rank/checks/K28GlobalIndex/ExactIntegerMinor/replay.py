#!/usr/bin/env python3
"""Bounded external exact-integer minor replay with two explicit input modes.

`--receipt FILE` (the normal continuation) accepts and independently checks an
existing K28_CORE_INTEGER_DET1 receipt.  It DOES NOT rerun the determinant.
`--compute-core-determinant` is an explicitly separate, potentially expensive
fresh FLINT execution from the full core, not a receipt cache alias.
`--primitive-run [gcd-bezout|row-relation]` optionally invokes only the public
sibling full K28PRIMITIVE1 coefficient replay. The latter choice additionally
takes explicit signed sparse-matrix and selected-row payloads and their pins;
it recomputes all 92,638 original row-relation coordinates.

All inputs are caller-supplied paths, never found through a default experiment
manifest.  Large source data, executables, and any fresh integer receipt remain
in private input locations or an explicitly new repository-private .scratch run.
There are no JSON/log artifacts or generated fixture inputs in this component.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def digest(path: Path) -> str:
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            result.update(block)
    return result.hexdigest()


def public_module(filename: str, namespace: str):
    """Load a sibling public implementation, never an experiment .py file."""
    spec = importlib.util.spec_from_file_location(namespace, HERE / filename)
    require(spec is not None and spec.loader is not None, f"cannot load public module {filename}")
    module = importlib.util.module_from_spec(spec)
    # Dataclasses resolves the module through sys.modules when it is loaded.
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def exact_checker():
    return public_module("QuotientCheck.py", "k28_exact_integer_quotient")


def primitive_replay(args: argparse.Namespace) -> int:
    """The opt-in, separate coefficient/row work; not a determinant replay."""
    require(args.primitive_run is not None, "primitive worker was not explicitly selected")
    require(args.primitive is not None, "--primitive-run needs explicit --primitive")
    require(args.primitive_sha256 is not None, "--primitive-run requires --primitive-sha256")
    full = args.primitive_run == "row-relation"
    require(not full or (args.matrix is not None and args.row_ids is not None),
            "full primitive row replay requires --matrix and --row-ids")
    require(not full or all((args.matrix_sha256, args.row_ids_sha256)),
            "full primitive row replay requires matrix and selected-row SHA-256 pins")
    module = public_module("WitnessArithmetic.py", "k28_exact_primitive_arithmetic")
    witness = module.primitive_payload(
        args.primitive, row_ids=args.row_ids if full else None,
        matrix=args.matrix if full else None,
        expected_sha256=args.primitive_sha256,
        expected_rows_sha256=args.row_ids_sha256 if full else None,
        expected_matrix_sha256=args.matrix_sha256 if full else None)
    print(f"PRIMITIVE_REPLAY coefficients={len(witness.coefficients)} "
          f"bezout_nonzeros={witness.nonzero_bezout} gcd=1 identity=1")
    print(f"PRIMITIVE_REPLAY_SHA256 {witness.source_sha256}")
    print(f"PRIMITIVE_REPLAY_MODE {args.primitive_run}")
    print(f"ORIGINAL_ROW_RELATION_RECOMPUTED {int(witness.row_columns_recomputed)} "
          f"zero_columns={module.DIMENSION if full else 0}")
    print("PRIMITIVE_LIMIT source_unit_tape_replayed=0 integer_determinant_replayed=0")
    return witness.denominator


def existing_file(path: Path | None, label: str) -> Path | None:
    if path is None:
        return None
    result = path.expanduser().resolve(strict=True)
    require(result.is_file(), f"{label} is not a regular file: {result}")
    return result


def new_private_run(path: Path) -> Path:
    result = path.expanduser().resolve()
    boundary = (ROOT / ".scratch").resolve()
    require(result.is_relative_to(boundary),
            f"fresh compute output must resolve beneath repository-private {boundary}")
    public = HERE.resolve()
    require(not result.is_relative_to(public) and result != public,
            "fresh compute output must not be inside the public component")
    require(not result.exists(), f"fresh compute output already exists: {result}")
    result.mkdir(parents=True, exist_ok=False)
    return result


def inspect_c_source() -> tuple[Path, str]:
    source = (HERE / "IntegerDeterminant.c").resolve(strict=True)
    require(source.is_file(), "missing public determinant C source")
    text = source.read_text(encoding="ascii")
    statement = "fmpz_mat_det_modular_given_divisor(det, a, d, 1);"
    require(sum(line.strip() == statement for line in text.splitlines()) == 1,
            "must have exactly one direct exact determinant call with proved=1")
    require('fmpz_set_str(value, text, 10)' in text and 'fmpz_tdiv_qr(q, remainder, abs_b, d);' in text,
            "source missing decimal-denominator or exact division API")
    require('fmpz_mat_init(a, n, n);' in text and 'fmpz_mat_zero(a);' in text,
            "source does not explicitly initialize/zero the full integer matrix")
    require(text.count('main(') == 1 and
            'unit * cofactor * output == -1' in text and 'fmpz_neg(det_b, det);' in text,
            "source metadata sign validation or selected-B negation is absent")
    return source, digest(source)


def run(command: list[Path | str], runtime: Path | None = None) -> subprocess.CompletedProcess[str]:
    environment = os.environ.copy()
    environment["PYTHONDONTWRITEBYTECODE"] = "1"
    environment["PYTHONIOENCODING"] = "utf-8"
    environment.pop("PYTHONOPTIMIZE", None)
    if runtime is not None:
        environment["PATH"] = str(runtime) + os.pathsep + environment.get("PATH", "")
    # No shell, no WSL, no hidden ambient Python script, no untrusted receipt execution.
    completed = subprocess.run([str(part) for part in command], stdin=subprocess.DEVNULL,
                               text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               env=environment, check=False)
    print("PROCESS argv=" + " ".join(repr(str(part)) for part in command))
    print(f"PROCESS_EXIT {completed.returncode}")
    if completed.stdout:
        print(completed.stdout, end="" if completed.stdout.endswith("\n") else "\n")
    if completed.stderr:
        print(completed.stderr, file=sys.stderr, end="" if completed.stderr.endswith("\n") else "\n")
    return completed


def native_compute(args: argparse.Namespace) -> Path:
    """Actually execute the C producer only in this explicitly selected mode."""
    require(os.name == "nt", "the supplied FLINT ABI build path is native Windows")
    require(args.core is not None and args.core_map is not None and args.core_index is not None,
            "fresh computation needs explicit --core, --core-map and --core-index")
    require(args.primitive is not None and args.old_modular_receipt is not None,
            "fresh computation needs --primitive and --old-modular-receipt")
    require(args.threads is not None and 1 <= args.threads <= 8,
            "fresh computation requires an explicit --threads integer in [1,8]")
    core, core_map, core_index = [existing_file(path, name) for path, name in
                                 ((args.core, "core"), (args.core_map, "core_map"),
                                  (args.core_index, "core_index"))]
    primitive = existing_file(args.primitive, "primitive")
    old_modular = existing_file(args.old_modular_receipt, "old modular receipt")
    source, source_hash = inspect_c_source()
    output = new_private_run(args.private_run)
    binary = existing_file(args.native_exe, "native executable")
    produced_receipt = output / "core-determinant.receipt"
    if binary is None:
        require(args.flint_include is not None and args.flint_library is not None,
                "local compilation needs --flint-include and --flint-library")
        include = args.flint_include.expanduser().resolve(strict=True)
        library = existing_file(args.flint_library, "FLINT import library")
        require(include.is_dir() and (include / "flint.h").is_file() and
                (include / "fmpz_mat.h").is_file(), "invalid native FLINT include directory")
        compiler = shutil.which(args.clang or "clang")
        require(compiler is not None and Path(compiler).stem.lower() in {"clang", "clang-cl"},
                "native clang was not found; no substitute compiler is selected")
        binary = output / ("integer-determinant.exe")
        arguments = [compiler, "-O2", "-std=c11", "-Wall", "-Wextra",
                     "-Wno-unused-parameter", "-Wno-deprecated-declarations", "-D_CRT_SECURE_NO_WARNINGS",
                     str(source), "-I", str(include), str(library),
                     "-rtlib=compiler-rt", "-fuse-ld=lld", "-o", str(binary)]
        result = run(arguments)
        require(result.returncode == 0 and binary.is_file(), "public C compilation failed")
        require(args.native_runtime is not None,
                "local native build needs explicit --native-runtime DLL directory")
        runtime = args.native_runtime.expanduser().resolve(strict=True)
        require(runtime.is_dir() and (runtime / "libflint.dll").is_file(),
                "native runtime must include libflint.dll")
    else:
        runtime = (args.native_runtime.expanduser().resolve(strict=True)
                   if args.native_runtime is not None else None)
        require(runtime is None or runtime.is_dir(), "invalid native runtime directory")
        # An override executable is an explicit trust input, not compiled public evidence.
        print(f"NATIVE_EXECUTABLE_OVERRIDE {binary}")
        print(f"NATIVE_EXECUTABLE_SHA256 {digest(binary)}")
    print(f"INTEGER_DETERMINANT_C_SHA256 {source_hash}")
    print(f"NATIVE_INPUT core={core}")
    print(f"NATIVE_INPUT core_map={core_map}")
    print(f"NATIVE_INPUT core_index={core_index}")
    print(f"NATIVE_INPUT primitive={primitive}")
    print(f"NATIVE_INPUT old_modular_receipt={old_modular}")
    print("NATIVE_INPUT_ROLE raw_core_and_primitive_and_labels actual computation=yes")
    completed = run([binary, core, core_map, core_index, primitive, old_modular,
                     produced_receipt, str(args.threads)], runtime)
    require(completed.returncode == 0 and produced_receipt.is_file(),
            "fresh determinant did not return a completed receipt")
    print(f"NATIVE_COMPUTE_EXECUTABLE_SHA256 {digest(binary)}")
    print(f"NATIVE_COMPUTE_RECEIPT_SHA256 {digest(produced_receipt)}")
    print("NATIVE_COMPUTE_COMPLETED 1 scalar_checker_still_required=1")
    return produced_receipt


def report_arguments(args: argparse.Namespace, mode: str) -> None:
    print("REPLAY_VERSION K28_EXACT_INTEGER_REPLAY1")
    print(f"REPLAY_MODE {mode}")
    print(f"COMPONENT_ROOT {HERE}")
    print("PUBLIC_SOURCE_ROLE explicit_input_processor no_private_original_scripts=1")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--receipt", "--integer-receipt", type=Path,
                       help="accepted existing integer receipt; scalar checks only, not a new computation")
    modes.add_argument("--compute-core-determinant", action="store_true",
                       help="explicitly execute potentially expensive full-core FLINT computation")
    parser.add_argument("--receipt-sha256", help="exact expected existing-receipt identity")
    parser.add_argument("--primitive", type=Path,
                        help="primitive text for denominator binding in receipt mode, and native input in compute mode")
    parser.add_argument("--old-modular-receipt", type=Path,
                        help="independently supplied 16-line old modular comparison input")
    parser.add_argument("--strict-quotient-bound", type=int, default=1 << 21,
                        help="explicit external strict quotient bound, default 2097152")
    parser.add_argument("--primitive-run", nargs="?", const="gcd-bezout",
                        choices=("gcd-bezout", "row-relation"),
                        help="opt-in full primitive replay; row-relation also checks all 92638 matrix coordinates")
    parser.add_argument("--primitive-sha256")
    parser.add_argument("--row-ids", type=Path, help="explicit K28ROWS1 selected original-row payload")
    parser.add_argument("--matrix", type=Path, help="explicit original 149155-by-92638 signed sparse matrix")
    parser.add_argument("--row-ids-sha256")
    parser.add_argument("--matrix-sha256")
    parser.add_argument("--private-run", type=Path,
                        help="new output directory under .scratch, required only in fresh compute mode")
    parser.add_argument("--core", type=Path, help="explicit full core CSR; required for fresh computation")
    parser.add_argument("--core-map", type=Path)
    parser.add_argument("--core-index", type=Path)
    parser.add_argument("--threads", type=int, help="explicit native thread budget in [1,8]")
    parser.add_argument("--flint-include", type=Path)
    parser.add_argument("--flint-library", type=Path)
    parser.add_argument("--native-runtime", type=Path)
    parser.add_argument("--native-exe", type=Path,
                        help="explicit alternative producer executable (trust input, not a source rebuild)")
    parser.add_argument("--clang", help="native clang command/path for source compilation")
    args = parser.parse_args()
    try:
        if args.compute_core_determinant:
            require(args.private_run is not None, "fresh computation needs an explicitly new --private-run")
            require(args.receipt_sha256 is None, "--receipt-sha256 applies only to the receipt-input mode")
            print("NOTICE explicitly fresh large computation; not receipt replay", flush=True)
            destination = native_compute(args)
            mode = "fresh_full_core_determinant_executed"
            receipt_recomputed = True
            pin = None
        else:
            require(args.receipt is not None, "an existing receipt is required unless compute is explicitly selected")
            for option in ("core", "core_map", "core_index", "flint_include", "flint_library",
                           "native_runtime", "native_exe", "private_run"):
                require(getattr(args, option) is None,
                        f"--{option.replace('_', '-')} is not valid in existing-receipt mode")
            for option in ("threads", "clang"):
                require(getattr(args, option) is None,
                        f"--{option} only configures native computation")
            destination = existing_file(args.receipt, "input integer receipt")
            mode = "existing_receipt_arithmetic_check_only"
            receipt_recomputed = False
            pin = args.receipt_sha256
        report_arguments(args, mode)
        require(all(getattr(args, name) is None for name in
                    ("matrix", "row_ids", "matrix_sha256", "row_ids_sha256")) or
                args.primitive_run == "row-relation" and args.matrix is not None and
                args.row_ids is not None and args.matrix_sha256 and args.row_ids_sha256,
                "matrix/row payload arguments require complete --primitive-run row-relation")
        require(args.primitive_run is not None or args.primitive_sha256 is None,
                "--primitive-sha256 only belongs to --primitive-run")
        checker = exact_checker()
        result = checker.inspect_receipt(destination, expected_sha256=pin,
                                        primitive=args.primitive,
                                        old_modular_receipt=args.old_modular_receipt,
                                        strict_quotient_bound=args.strict_quotient_bound)
        if args.primitive_run is not None:
            verified_denominator = primitive_replay(args)
            require(result.primitive_denominator == verified_denominator,
                    "full primitive/receipt denominator differs")
        print(f"INPUT_RECEIPT_SHA256 {result.receipt_sha256}")
        print(f"ABS_DET_DIV_PRIMITIVE_DENOMINATOR {result.quotient_absolute}")
        print(f"SIGNED_DET_DIV_PRIMITIVE_DENOMINATOR {result.quotient_signed}")
        print(f"QUOTIENT_REMAINDER 0")
        print(f"QUOTIENT_EXACT_POWER {result.quotient_absolute.bit_length()-1}"
              if result.quotient_absolute == 1 << (result.quotient_absolute.bit_length()-1)
              else "QUOTIENT_IS_NOT_A_POWER_OF_TWO")
        print(f"EXTERNAL_STRICT_BOUND 0<{result.quotient_absolute}<{result.strict_quotient_bound}")
        print(f"FRESH_INTEGER_DETERMINANT_RECOMPUTED_HERE {int(receipt_recomputed)}")
        print("FLINT_EXTERNAL_SOFTWARE not_Lean_kernel_certificate=1")
        print("EXACT_INTEGER_QUOTIENT_REPLAY_OK")
        return 0
    except (OSError, ValueError, UnicodeError) as error:
        print(f"EXACT_INTEGER_MINOR_REPLAY_FAILED {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
