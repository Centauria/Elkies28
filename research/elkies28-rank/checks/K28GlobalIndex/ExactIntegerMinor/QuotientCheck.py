#!/usr/bin/env python3
"""Independent exact decimal-quotient check of a K28 integer receipt.

Public API (standard library only):
    load_receipt(path, expected_sha256=None) -> receipt field dictionary
    decimal_quotient(det_selected_b, primitive_denominator) -> (abs_q, signed_q)
    inspect_receipt(path, expected_sha256=None, primitive=None,
                    old_modular_receipt=None, strict_quotient_bound=2097152)
        -> ExactQuotient

This parses and recomputes relations among the decimal integers IN THE INPUT
RECEIPT.  It does NOT independently execute FLINT's full determinant algorithm,
recreate its sparse core, or construct a Lean certificate.  The optional
primitive and modular files add exact identity/cross-checks only; they are not
replays of their large source proofs.  No output files are created by this API.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import math
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)

VERSION = "K28_EXACT_INTEGER_QUOTIENT_CHECK1"
SCHEMA = "K28_CORE_INTEGER_DET1"
INTEGER = re.compile(r"-?(?:0|[1-9][0-9]*)\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
MAX_RECEIPT_BYTES = 1 << 20
DEFAULT_STRICT_QUOTIENT_BOUND = 1 << 21

FIELD_ORDER = (
    "core_dimension", "core_nonzeros", "flint_version", "threads", "flint_threads",
    "algorithm", "relative_sign", "RELATION", "literal_unit_pivots",
    "literal_row_additions", "selected_B_row_axis", "core_column_axis",
    "primitive_denominator_bits", "det_core_bits", "det_core", "det_selected_B",
    "primitive_denominator", "abs_detB_over_d_exact_null_rem",
    "abs_detB_over_d_remainder", "exact_Q_strict_bound_status", "crosscheck_prime",
    "crosscheck_core_mod_prime", "crosscheck_detB_mod_prime",
    "crosscheck_old_modular_receipt_agrees",
    "crosscheck_old_modular_receipt_is_new_computation", "cpu_seconds_det", "STATUS",
    "NO_LEAN_CLAIM",
)
INT_FIELDS = frozenset({
    "core_dimension", "core_nonzeros", "threads", "flint_threads", "relative_sign",
    "literal_unit_pivots", "literal_row_additions", "primitive_denominator_bits",
    "det_core_bits", "det_core", "det_selected_B", "primitive_denominator",
    "abs_detB_over_d_exact_null_rem", "abs_detB_over_d_remainder", "crosscheck_prime",
    "crosscheck_core_mod_prime", "crosscheck_detB_mod_prime",
})


class InputError(ValueError):
    """Malformed, inconsistent, or unauthorized input."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise InputError(message)


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def expected_digest(value: str | None) -> str | None:
    require(value is None or SHA256.fullmatch(value) is not None,
            "expected SHA-256 must be exactly 64 lowercase hexadecimal digits")
    return value


def input_file(value: str | Path, label: str) -> Path:
    result = Path(value).expanduser().resolve(strict=True)
    require(result.is_file(), f"{label} is not a regular file")
    return result


def integer(text: str, label: str) -> int:
    require(INTEGER.fullmatch(text) is not None, f"noncanonical decimal {label}")
    return int(text)


def capped_bytes(source: Path, label: str) -> bytes:
    with source.open("rb") as stream:
        raw = stream.read(MAX_RECEIPT_BYTES + 1)
    require(len(raw) <= MAX_RECEIPT_BYTES, f"oversized {label}")
    return raw


def load_receipt(path: str | Path, expected_sha256: str | None = None) -> dict[str, str | Path]:
    """Read the exact 29-line receipt schema without modifying or executing it."""
    expected = expected_digest(expected_sha256)
    source = input_file(path, "integer receipt")
    raw = capped_bytes(source, "integer receipt")
    require(raw.endswith(b"\n") and b"\r" not in raw, "receipt must be complete ASCII with LF endings")
    try:
        text = raw.decode("ascii")
    except UnicodeDecodeError as error:
        raise InputError("receipt is non-ASCII") from error
    actual_digest = hashlib.sha256(raw).hexdigest()
    require(expected is None or actual_digest == expected,
            "integer receipt SHA-256 differs from the explicitly expected digest")
    lines = text.splitlines()
    require(len(lines) == 1 + len(FIELD_ORDER), "wrong integer receipt line count")
    require(lines[0] == SCHEMA, "wrong integer receipt schema")
    fields: dict[str, str | Path] = {"path": source, "sha256": actual_digest}
    for line, key in zip(lines[1:], FIELD_ORDER):
        tag, separator, value = line.partition(" ")
        require(separator == " " and tag == key and value and
                (key == "RELATION" or " " not in value) and
                "\t" not in value and value == value.strip(),
                f"noncanonical integer receipt field/order: {key}")
        require(key not in fields, f"duplicate integer receipt field: {key}")
        fields[key] = value
    return fields


def decimal_quotient(det_selected_b: int, primitive_denominator: int) -> tuple[int, int]:
    """Return (|det(B)|/d, sign(det(B))*|det(B)|/d) after exact Euclidean division."""
    require(type(det_selected_b) is int and type(primitive_denominator) is int,
            "decimal_quotient takes exact Python integers")
    require(primitive_denominator > 0, "primitive denominator must be positive")
    require(det_selected_b != 0, "zero determinant is not a positive-integer quotient witness")
    magnitude, remainder = divmod(abs(det_selected_b), primitive_denominator)
    require(remainder == 0, "primitive denominator does not exactly divide |det(B)|")
    require(magnitude > 0, "zero quotient")
    return magnitude, magnitude if det_selected_b > 0 else -magnitude


@dataclass(frozen=True)
class ExactQuotient:
    """External-software scalar arithmetic, explicitly not a determinant replay."""

    receipt: Path
    receipt_sha256: str
    determinant_core: int
    determinant_selected_b: int
    primitive_denominator: int
    quotient_absolute: int
    quotient_signed: int
    strict_quotient_bound: int
    quotient_bound_rechecked: bool = True
    exact_determinant_recomputed: bool = False
    lean_kernel_certificate: bool = False


def bound_value(value: int) -> int:
    require(type(value) is int and value > 0, "strict quotient bound must be a positive integer")
    return value


def primitive_denominator(path: str | Path) -> tuple[int, str]:
    """Bind the receipt's denominator to a full existing primitive text.

    Only its four-line prefix is consumed here; the separate primitive proof is
    intentionally NOT claimed to be replayed by this scalar checker.
    """
    source = input_file(path, "primitive witness")
    with source.open("r", encoding="ascii", newline="") as stream:
        header = stream.readline()
        selected = stream.readline()
        excluded = stream.readline()
        denominator = stream.readline().split(" ")
    require(header == "K28PRIMITIVE1\n" and selected == "selected_rows 92638\n" and
            excluded == "excluded_row 4\n" and len(denominator) == 2 and
            denominator[0] == "denominator" and denominator[1].endswith("\n") and
            "\n" not in denominator[1][:-1] and "\r" not in denominator[1],
            "noncanonical primitive prefix")
    value = integer(denominator[1][:-1], "primitive denominator")
    require(value > 0, "nonpositive primitive denominator")
    return value, digest(source)


def modular_crosscheck(path: str | Path, receipt: dict[str, str | Path]) -> dict[str, object]:
    """Strictly check the 16-line independently computed modular comparison input."""
    source = input_file(path, "old modular receipt")
    raw = capped_bytes(source, "old modular receipt")
    try:
        lines = raw.decode("ascii").splitlines()
    except UnicodeDecodeError as error:
        raise InputError("non-ASCII old modular receipt") from error
    require(raw.endswith(b"\n") and b"\r" not in raw, "old modular receipt must use complete LF lines")
    order = ("prime", "threads", "flint_threads", "flint_version", "core_dimension",
             "original_matrix_nonzeros", "algorithm", "core_det_mod_prime",
             "independent_lu_det_mod_prime", "relative_sign", "selected_det_mod_prime",
             "rank_mod_prime", "cpu_seconds_builtin", "cpu_seconds_lu", "STATUS")
    require(len(lines) == 16 and lines[0] == "K28_SELECTED_MODDET1",
            "wrong old modular receipt line count/header")
    fields: dict[str, str] = {}
    for line, key in zip(lines[1:], order):
        words = line.split(" ")
        require(len(words) == 2 and words[0] == key and words[1] and key not in fields,
                f"noncanonical old modular receipt field/order: {key}")
        fields[key] = words[1]
    p = integer(fields["prime"], "modular prime")
    require(p == integer(receipt["crosscheck_prime"], "receipt prime") and p > 2 and
            p < 1 << 31 and all(p % q for q in range(2, math.isqrt(p) + 1)),
            "old/new prime mismatch or nonprime modulus")
    require(fields["flint_version"] == receipt["flint_version"] == "3.6.0",
            "old/new FLINT versions differ")
    require(fields["algorithm"] == "nmod_mat_det_plus_classical_lu",
            "unexpected modular comparison method")
    require(integer(fields["threads"], "threads") == integer(fields["flint_threads"], "FLINT threads"),
            "old modular thread count mismatch")
    require(integer(fields["core_dimension"], "core dimension") == 15746 and
            integer(fields["rank_mod_prime"], "rank") == 15746 and
            integer(fields["original_matrix_nonzeros"], "core nonzero count") == 11987260,
            "old modular dimensions/nonzero count mismatch")
    core = integer(fields["core_det_mod_prime"], "old core residue")
    lu = integer(fields["independent_lu_det_mod_prime"], "old classical LU residue")
    selected = integer(fields["selected_det_mod_prime"], "old selected residue")
    require(0 < core == lu < p and selected == (-core) % p and
            fields["relative_sign"] == "-1", "old modular determinant/sign mismatch")
    for key in ("cpu_seconds_builtin", "cpu_seconds_lu"):
        require(re.fullmatch(r"[0-9]+[.][0-9]{6}", fields[key]) is not None,
                f"noncanonical modular timing: {key}")
    require(fields["STATUS"] == "exact_modular_nonzero_candidate_only_no_integer_determinant",
            "old receipt improperly claims an integer determinant")
    require(core == integer(receipt["det_core"], "exact core") % p and
            selected == integer(receipt["det_selected_B"], "exact selected determinant") % p and
            core == integer(receipt["crosscheck_core_mod_prime"], "receipt core residue") and
            selected == integer(receipt["crosscheck_detB_mod_prime"], "receipt selected residue"),
            "integer receipt disagrees with the independently supplied modular receipt")
    return {"path": source, "sha256": digest(source), "field_comparison_passed": True,
            "large_modular_determinant_recomputed": False}


def inspect_receipt(path: str | Path, expected_sha256: str | None = None, *,
                    primitive: str | Path | None = None,
                    old_modular_receipt: str | Path | None = None,
                    strict_quotient_bound: int = DEFAULT_STRICT_QUOTIENT_BOUND) -> ExactQuotient:
    """Validate and recompute the explicit scalar relations, without FLINT execution."""
    receipt = load_receipt(path, expected_sha256)
    numeric = {key: integer(receipt[key], key) for key in INT_FIELDS}
    expect = {
        "core_dimension": "15746", "core_nonzeros": "11987260", "flint_version": "3.6.0",
        "algorithm": "fmpz_mat_det_modular_given_divisor_proved_1", "relative_sign": "-1",
        "RELATION": "det_B = (-1) * det_core", "literal_unit_pivots": "76892",
        "literal_row_additions": "1418963", "selected_B_row_axis":
        "original_selected_row_ids_mapped_to_A_by_row_ids", "core_column_axis":
        "local_retained_order_not_original_sparse_offsets", "abs_detB_over_d_remainder": "0",
        "exact_Q_strict_bound_status": "0_lt_Q_lt_2pow21_external_boundary_satisfied",
        "crosscheck_old_modular_receipt_agrees": "yes",
        "crosscheck_old_modular_receipt_is_new_computation": "no",
        "STATUS": "external_exact_integer_candidate_not_kernel_certificate",
        "NO_LEAN_CLAIM": "Nat.card_or_class_number_not_derived_here",
    }
    for key, value in expect.items():
        require(receipt[key] == value, f"unexpected receipt fact/schema label: {key}")
    require(numeric["threads"] == numeric["flint_threads"] and 1 <= numeric["threads"] <= 8,
            "receipt native thread budget is not in [1,8]")
    det_core = numeric["det_core"]
    det_b = numeric["det_selected_B"]
    denominator = numeric["primitive_denominator"]
    require(det_core > 0 and det_b == -det_core and denominator > 0,
            "selected/core sign or denominator direction is wrong")
    require(numeric["det_core_bits"] == det_core.bit_length() and
            numeric["primitive_denominator_bits"] == denominator.bit_length(),
            "receipt bit-length label mismatch")
    require(re.fullmatch(r"[0-9]+[.][0-9]{6}", receipt["cpu_seconds_det"]) is not None,
            "noncanonical receipt CPU timing")
    bound = bound_value(strict_quotient_bound)
    quotient, signed = decimal_quotient(det_b, denominator)
    require(numeric["abs_detB_over_d_exact_null_rem"] == quotient,
            "receipt quotient differs from independently recomputed decimal division")
    require(0 < quotient < bound, "recomputed quotient fails the explicit strict external bound")
    p = numeric["crosscheck_prime"]
    require(p > 2 and p < 1 << 31 and all(p % q for q in range(2, math.isqrt(p) + 1)),
            "crosscheck modulus is not prime or exceeds reviewed parser range")
    require(numeric["crosscheck_core_mod_prime"] == det_core % p and
            numeric["crosscheck_detB_mod_prime"] == det_b % p,
            "integer determinant fails its stored modular crosscheck")
    if primitive is not None:
        input_denominator, _ = primitive_denominator(primitive)
        require(input_denominator == denominator,
                "primitive source denominator differs from integer receipt denominator")
    if old_modular_receipt is not None:
        modular_crosscheck(old_modular_receipt, receipt)
    return ExactQuotient(receipt=receipt["path"], receipt_sha256=receipt["sha256"],
                         determinant_core=det_core, determinant_selected_b=det_b,
                         primitive_denominator=denominator, quotient_absolute=quotient,
                         quotient_signed=signed, strict_quotient_bound=bound)


def cli_check(args: argparse.Namespace) -> int:
    result = inspect_receipt(args.receipt, args.receipt_sha256, primitive=args.primitive,
                             old_modular_receipt=args.old_modular_receipt,
                             strict_quotient_bound=args.strict_quotient_bound)
    q = result.quotient_absolute
    exponent = q.bit_length() - 1
    print(f"{VERSION} receipt_schema={SCHEMA}")
    print(f"INPUT_RECEIPT path={result.receipt}")
    print(f"INPUT_RECEIPT_SHA256 {result.receipt_sha256}")
    print(f"DECIMAL_DIVISION_OK |det(B)|/d={q} remainder=0")
    print(f"SIGNED_QUOTIENT det(B)/d={result.quotient_signed}")
    print(f"ABS_QUOTIENT_POWER_OF_TWO exponent={exponent}" if q == 1 << exponent else
          "ABS_QUOTIENT_POWER_OF_TWO false")
    print(f"STRICT_EXTERNAL_BOUND_OK 0<{q}<{result.strict_quotient_bound}")
    print(f"DET_CORE_BITS {result.determinant_core.bit_length()}")
    print(f"PRIMITIVE_DENOMINATOR_BITS {result.primitive_denominator.bit_length()}")
    if args.primitive is not None:
        print(f"PRIMITIVE_DENOMINATOR_FILE_SHA256 {digest(Path(args.primitive))}")
        print("PRIMITIVE_LIMIT denominator_compared=1 full_vector_relation_replayed=0")
    if args.old_modular_receipt is not None:
        print(f"MODULAR_COMPARISON_FILE_SHA256 {digest(Path(args.old_modular_receipt))}")
        print("MODULAR_COMPARISON_OK large_modular_determinant_recomputed=0")
    print("EXACT_DETERMINANT_RECOMPUTED_HERE 0")
    print("DET_RECOMPUTATION_STATUS accepted_existing_integer_receipt_only")
    print("FLINT_PRODUCER fmpz_mat_det_modular_given_divisor proved=1 external_software=1")
    print("LEAN_KERNEL_CERTIFICATE 0")
    return 0


def parser() -> argparse.ArgumentParser:
    result = argparse.ArgumentParser(description=__doc__)
    result.add_argument("--receipt", type=Path, required=True,
                        help="explicit existing K28_CORE_INTEGER_DET1 receipt; never run a new determinant")
    result.add_argument("--receipt-sha256", help="optional explicit identity pin for this input")
    result.add_argument("--primitive", type=Path,
                        help="optional full primitive text; compare only its denominator prefix")
    result.add_argument("--old-modular-receipt", type=Path,
                        help="optional independent 16-line modular comparison input")
    result.add_argument("--strict-quotient-bound", type=int, default=DEFAULT_STRICT_QUOTIENT_BOUND,
                        help="explicit external strict positive quotient bound (default 2097152)")
    return result


def main() -> int:
    args = parser().parse_args()
    try:
        return cli_check(args)
    except (InputError, OSError, UnicodeError) as error:
        print(f"EXACT_INTEGER_QUOTIENT_CHECK_FAILED {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
