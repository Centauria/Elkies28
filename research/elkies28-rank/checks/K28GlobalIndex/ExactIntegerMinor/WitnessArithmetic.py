#!/usr/bin/env python3
"""Arithmetic on explicit K28 payloads, not on a determinant success notice.

Pure Python, unlimited integers, read-only inputs.  There are three independent
small APIs:
  verify_payload(path, primitive_denominator) -> Payload
  modular_ratio(det_selected_b, denominator, modulus, strict_bound) -> Ratio
  primitive_payload(path, row_ids=None, matrix=None) -> Primitive

An integer payload is exactly four ASCII lines (no receipt tags):
DET_B <canonical signed decimal>
D <canonical positive decimal>
Q <canonical positive decimal>
EXACT_PRODUCT=DET_B_PLUS_Q_TIMES_D_ZERO

The checker multiplies D*Q and tests det_B+D*Q=0 and det_B-D*Q=0.  In normal
operation it instead computes the native C payload directly, so no output text
or receipt parser is used as the arithmetic engine.  It recomputes Euclidean
division only as a secondary diagnostic.  An integer determinant is an INPUT:
neither det(core) nor det(B) is reconstructed from Q here.

A K28PRIMITIVE1 payload is read in full.  All 78,261 coefficients, their
optional original-row mapping, the gcd and every Bezout term are recomputed.
With a matrix it recomputes -d*A[4]+sum(c_j*selected_row_j) at every original
column, from the serialized coefficients.  This is not a replay of the source
unit tape or of an integer determinant.  Memory is O(92,638 big integers).
"""
from __future__ import annotations

from dataclasses import dataclass
import argparse
import hashlib
import math
from pathlib import Path
import re  # compiled ASCII grammar; \Z matches strictly end-of-string
import sys

sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
DECIMAL = re.compile(r"(?:0|-?[1-9][0-9]*)\Z", re.ASCII)
HASH = re.compile(r"[0-9a-f]{64}\Z")
MAX_PAYLOAD_BYTES = 1 << 16
DIMENSION = 92638
ORIGINAL_ROWS = 149155
BASIC_FIELDS = ("core_dimension", "core_nonzeros", "flint_version", "algorithm",
                "relative_sign", "RELATION", "literal_unit_pivots", "literal_row_additions",
                "primitive_denominator_bits", "det_core_bits", "det_core", "det_selected_B",
                "selected_B_row_axis", "core_column_axis",
                "primitive_denominator", "crosscheck_prime", "crosscheck_core_mod_prime",
                "crosscheck_detB_mod_prime")


class ArithmeticError(ValueError):
    """Invalid payload or a failed exact identity."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ArithmeticError(message)


def integer(text: str, name: str) -> int:
    require(DECIMAL.fullmatch(text) is not None, f"noncanonical decimal: {name}")
    return int(text)


def decimal_sha(name: str, value: int) -> str:
    return hashlib.sha256(str(value).encode("ascii")).hexdigest()


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def expect_hash(path: Path, expected: str | None) -> str:
    actual = sha256(path)
    require(expected is None or (HASH.fullmatch(expected) is not None and actual == expected),
            f"unexpected SHA-256 or input mismatch: {path}")
    return actual


def input_file(value: str | Path) -> Path:
    path = Path(value).expanduser().resolve(strict=True)
    require(path.is_file(), f"not a regular file: {path}")
    return path


def product_identity(det_selected_b: int, denominator: int, quotient: int) -> tuple[int, int]:
    """Independent multiplication test; never divides by an asserted quotient."""
    require(type(det_selected_b) is type(denominator) is type(quotient) is int,
            "payload scalars must be exact integers")
    require(det_selected_b < 0 and denominator > 0 and quotient > 0,
            "payload must have det_B<0, positive denominator and positive quotient")
    # Evaluate both sides explicitly, rather than abs_B == D*Q alone: the sign
    # is part of the external witness, not a disposition imposed by this checker.
    return det_selected_b + denominator * quotient, det_selected_b - denominator * quotient


@dataclass(frozen=True)
class Payload:
    det_selected_b: int
    denominator: int
    quotient: int
    determinant_bit_length: int
    denominator_bit_length: int
    determinant_decimal_sha256: str
    denominator_decimal_sha256: str
    determinant_source: str
    source_recomputed: bool
    source_sha256: str = ""


@dataclass(frozen=True)
class Ratio:
    residue: int
    signed_residue: int
    quotient: int
    modulus: int
    strict_bound: int


def payload_values(det_selected_b: int, denominator: int, quotient: int, *,
                   source: str = "native_arithmetic", source_recomputed: bool = True,
                   primitive_denominator: int | None = None, source_sha256: str = "") -> Payload:
    plus, minus = product_identity(det_selected_b, denominator, quotient)
    require(plus == 0 and minus != 0, "D*Q differs from -det(B), or the sign is wrong")
    require(primitive_denominator is None or denominator == primitive_denominator,
            "native payload denominator differs from primitive payload")
    euclidean, remainder = divmod(abs(det_selected_b), denominator)
    require((euclidean, remainder) == (quotient, 0), "secondary Euclidean division disagrees")
    return Payload(det_selected_b, denominator, quotient, abs(det_selected_b).bit_length(),
                   denominator.bit_length(), decimal_sha("det_B", det_selected_b),
                   decimal_sha("D", denominator), source, source_recomputed, source_sha256)


def verify_payload(path: str | Path, primitive_denominator: int | None = None, *,
                   expected_sha256: str | None = None) -> Payload:
    """Read only the four-line raw arithmetic payload, never a receipt."""
    source = input_file(path)
    file_hash = expect_hash(source, expected_sha256)
    raw = source.read_bytes()
    require(len(raw) <= MAX_PAYLOAD_BYTES and raw.endswith(b"\n") and b"\r" not in raw,
            "payload must be bounded complete ASCII/LF text")
    try:
        lines = raw.decode("ascii").splitlines()
    except UnicodeDecodeError as error:
        raise ArithmeticError("non-ASCII payload") from error
    require(len(lines) == 4 and lines[3] == "EXACT_PRODUCT=DET_B_PLUS_Q_TIMES_D_ZERO",
            "wrong arithmetic payload schema")
    values = []
    for line, tag in zip(lines[:3], ("DET_B ", "D ", "Q ")):
        require(line.startswith(tag) and " " not in line[len(tag):], "wrong payload field order")
        values.append(integer(line[len(tag):], tag.strip()))
    return payload_values(*values, primitive_denominator=primitive_denominator,
                          source=str(source), source_sha256=file_hash)


def modular_ratio(det_selected_b: int, denominator: int, modulus: int,
                  strict_bound: int = 1 << 21) -> Ratio:
    require(type(strict_bound) is int and strict_bound > 0, "strict quotient bound must be positive")
    require(modulus > 2 * strict_bound and all(modulus % d for d in range(2, math.isqrt(modulus) + 1)),
            "modulus must be prime and exceed twice the strict quotient bound")
    require(det_selected_b % modulus and denominator % modulus, "zero modular numerator/denominator")
    residue = det_selected_b * pow(denominator, -1, modulus) % modulus
    signed = residue if residue <= modulus // 2 else residue - modulus
    # No positivity/quotient assumption is smuggled into this calculation.
    candidates = [x for x in (residue, (-residue) % modulus) if 0 < x < strict_bound]
    require(len(candidates) == 1, "modular ratio has no unique bounded positive representative")
    return Ratio(residue, signed, candidates[0], modulus, strict_bound)


@dataclass(frozen=True)
class Primitive:
    denominator: int
    coefficients: dict[int, int]
    original_row_ids: dict[int, int]
    polynomial_gcd: int
    nonzero_bezout: int
    source: Path
    source_sha256: str
    row_columns_recomputed: bool
    row_ids_sha256: str | None = None
    matrix_sha256: str | None = None


def _line_fields(line: bytes, expected: int, keyword: str) -> list[str]:
    require(line.endswith(b"\n") and b"\r" not in line, "primitive input requires complete LF lines")
    if expected == 0:  # Literal relation with mathematical spaces is not a field row.
        try:
            text = line.decode("ascii")
        except UnicodeDecodeError as error:
            raise ArithmeticError(f"non-ASCII equation: {keyword}") from error
        require(text == keyword + "\n", f"bad primitive equation: {keyword}")
        return [keyword, text[:-1]]
    try:
        words = line.decode("ascii")[:-1].split(" ")
    except UnicodeDecodeError as error:
        raise ArithmeticError("non-ASCII primitive input") from error
    require(len(words) == expected and words[0] == keyword and all(words),
            f"malformed primitive field: {keyword}")
    return words


def primitive_payload(path: str | Path, *, row_ids: str | Path | None = None,
                      matrix: str | Path | None = None,
                      expected_sha256: str | None = None,
                      expected_rows_sha256: str | None = None,
                      expected_matrix_sha256: str | None = None) -> Primitive:
    """Recompute primitive gcd/Bezout identity from all serialized coefficients."""
    source = input_file(path)
    actual_hash = expect_hash(source, expected_sha256)
    require(source.stat().st_size < (1 << 31), "primitive input exceeds reviewed size limit")
    row_hash = None
    matrix_hash = None
    if row_ids is not None:
        ids_path = input_file(row_ids)
        row_hash = expect_hash(ids_path, expected_rows_sha256)
        with ids_path.open("rb") as rows:
            require(rows.readline() == b"K28ROWS1 149155 92638 92638\n", "wrong K28ROWS1 header")
            row_vector = []
            for raw_id in rows:
                require(raw_id.endswith(b"\n") and b"\r" not in raw_id, "row ID needs exact LF/ASCII")
                try:
                    text_id = raw_id.decode("ascii")[:-1]
                except UnicodeDecodeError as error:
                    raise ArithmeticError("non-ASCII selected original row ID") from error
                row_vector.append(integer(text_id, "row ID"))
        require(len(row_vector) == DIMENSION and all(-1 < a < b < ORIGINAL_ROWS
                for a, b in zip(row_vector, row_vector[1:])), "selected row IDs are not strictly increasing")
    else:
        row_vector = []
    with source.open("rb") as f:
        require(f.readline() == b"K28PRIMITIVE1\n", "wrong primitive schema")
        require(f.readline() == b"selected_rows 92638\n", "wrong selected dimension")
        require(f.readline() == b"excluded_row 4\n", "wrong excluded row")
        d_line = _line_fields(f.readline(), 2, "denominator")
        denominator = integer(d_line[1], "denominator")
        require(denominator > 0, "primitive denominator must be positive")
        count_line = _line_fields(f.readline(), 2, "nonzero_coefficients")
        count = integer(count_line[1], "coefficient count")
        require(count == 78261, "wrong full primitive coefficient count")
        coefficients: dict[int, int] = {}
        original_ids: dict[int, int] = {}
        previous = -1
        for _ in range(count):
            line = _line_fields(f.readline(), 4, "coefficient")
            j, original = integer(line[1], "B row index"), integer(line[2], "original A row index")
            c = integer(line[3], "primitive coefficient")
            require(previous < j < DIMENSION and 0 <= original < ORIGINAL_ROWS and original != 4 and c != 0,
                    "invalid primitive coefficient mapping or zero")
            if row_vector:
                require(original == row_vector[j], "primitive differs from selected original row mapping")
            coefficients[j] = c
            original_ids[j] = original
            previous = j
        u = integer(_line_fields(f.readline(), 2, "bezout_u")[1], "Bezout u")
        v_count = integer(_line_fields(f.readline(), 2, "nonzero_bezout_coefficients")[1],
                          "Bezout coefficient count")
        require(0 <= v_count <= len(coefficients), "invalid Bezout support count")
        bezout_sum = 0
        previous = -1
        for _ in range(v_count):
            line = _line_fields(f.readline(), 3, "bezout_coefficient")
            j, v = integer(line[1], "Bezout index"), integer(line[2], "Bezout value")
            require(previous < j < DIMENSION and v != 0, "invalid Bezout support")
            bezout_sum += v * coefficients[j]
            previous = j
        require(f.readline() == b"IDENTITY u*d + sum_j(v_j*c_j) = 1\n",
                "missing literal primitive identity equation")
        require(f.readline() == b"RELATION -d*A[4] + sum_j(c_j*selected_row_j) = 0\n",
                "missing literal primitive row-relation equation")
        require(f.read() == b"", "trailing primitive payload")
    largest_gcd = math.gcd(denominator, *coefficients.values())
    require(largest_gcd == 1, "primitive coefficients are not coprime")
    require(u * denominator + bezout_sum == 1, "serialized integral Bezout identity fails")
    if matrix is not None:
        require(row_vector, "--matrix also needs explicit --row-ids for original label authentication")
        matrix_hash = expect_hash(input_file(matrix), expected_matrix_sha256)
        verify_row_relation(matrix, denominator, original_ids, coefficients)
    return Primitive(denominator, coefficients, original_ids, largest_gcd, v_count,
                     source, actual_hash, matrix is not None, row_hash, matrix_hash)


def verify_row_relation(matrix: str | Path, denominator: int, original_ids: dict[int, int],
                        coefficients: dict[int, int]) -> None:
    """Directly sum the actual sparse A rows using the serialized coefficients."""
    weighted = {original_ids[j]: c for j, c in coefficients.items()}
    weighted[4] = -denominator
    totals = [0] * DIMENSION
    touched = [False] * DIMENSION
    source = input_file(matrix)
    with source.open("r", encoding="ascii", newline="") as f:
        require(f.readline() == "149155 92638\n", "wrong sparse original A dimensions")
        for row in range(ORIGINAL_ROWS):
            words = f.readline().split(" ")
            require(words and words[-1].endswith("\n") and all(words), "incomplete original A row")
            words[-1] = words[-1][:-1]
            width = integer(words[0], "A row nonzero count")
            require(len(words) == 1 + 2 * width and 0 <= width <= DIMENSION, "wrong sparse row width")
            previous = -1
            weight = weighted.get(row, 0)
            for position in range(width):
                col, value = integer(words[1 + 2 * position], "A column"), integer(words[2 + 2 * position], "A value")
                require(previous < col < DIMENSION and value != 0, "unsorted or zero A entry")
                touched[col] = True
                if weight:
                    totals[col] += weight * value
                previous = col
        require(f.read() == "", "trailing original A data")
    require(all(touched), "source A does not cover every original column")
    require(not any(totals), "actual primitive row relation is nonzero at an original A column")


def integer_receipt_scalars(path: str | Path, *, expected_sha256: str | None = None) -> tuple[dict[str, str], Path, str]:
    """End-boundary parser, not arithmetic: decimal bits/relations only."""
    source = input_file(path)
    file_hash = expect_hash(source, expected_sha256)
    with source.open("rb") as f:
        require(f.readline() == b"K28_CORE_INTEGER_DET1\n", "wrong exact integer receipt header")
        fields = {}
        for raw in f:
            try:
                line = raw.decode("ascii")
            except UnicodeDecodeError as error:
                raise ArithmeticError("non-ASCII integer receipt") from error
            require(line.endswith("\n"), "incomplete integer receipt line")
            if line == "RELATION det_B = (-1) * det_core\n":
                require("RELATION" not in fields, "duplicate integer receipt RELATION")
                fields["RELATION"] = line.removeprefix("RELATION ")[:-1]
                continue
            if line == "exact_Q_strict_bound_status 0_lt_Q_lt_2pow21_external_boundary_satisfied\n" or line.startswith("NO_LEAN_CLAIM "):
                words = line[:-1].split(" ")
                require(len(words) == 2 and all(words) and words[0] not in fields,
                        "receipt annotation grammar/duplicate field")
                fields[words[0]] = " ".join(words[1:])
                continue
            parts = _line_fields(line.encode("ascii"), 2, line.split(" ", 1)[0])
            require(parts[0] not in fields, "duplicate integer receipt field")
            fields[parts[0]] = parts[1]
    expected = {"core_dimension": "15746", "core_nonzeros": "11987260",
                "flint_version": "3.6.0", "algorithm": "fmpz_mat_det_modular_given_divisor_proved_1",
                "relative_sign": "-1", "RELATION": "det_B = (-1) * det_core",
                "literal_unit_pivots": "76892", "literal_row_additions": "1418963",
                "selected_B_row_axis": "original_selected_row_ids_mapped_to_A_by_row_ids",
                "core_column_axis": "local_retained_order_not_original_sparse_offsets"}
    require(all(fields.get(key) == value for key, value in expected.items()),
            "unexpected dimension, sign, algorithm, literal tape, or FLINT schema field: " +
            str([(key, fields.get(key), value) for key, value in expected.items()
                 if fields.get(key) != value]))
    numeric = {key: integer(fields[key], key) for key in BASIC_FIELDS
               if key not in ("flint_version", "algorithm", "RELATION", "selected_B_row_axis",
                              "core_column_axis")}
    core, det, denominator = numeric["det_core"], numeric["det_selected_B"], numeric["primitive_denominator"]
    require(core > 0 and det == -core and denominator > 0, "integer sign/core/denominator mismatch")
    require(core.bit_length() == numeric["det_core_bits"] and
            denominator.bit_length() == numeric["primitive_denominator_bits"],
            "serialized exact integer bit length is wrong")
    modulus = numeric["crosscheck_prime"]
    require(core % modulus == numeric["crosscheck_core_mod_prime"] and
            det % modulus == numeric["crosscheck_detB_mod_prime"],
            "integer receipts decimal residues disagree")
    return numeric, source, file_hash


def canonical_core_decimal(path: str | Path, det: int) -> str:
    """Validate an independently supplied det(core), not synthesize it from Q."""
    source = input_file(path)
    raw = source.read_bytes()
    if raw[-1:] == b"\n" and raw.count(b"\n") == 2:  # canonical key/value excerpt, not receipt status
        parts = raw.decode("ascii").splitlines()
        require(len(parts) == 2 and parts[0].startswith("det_core ") and
                parts[1].startswith("det_core_bits ") and
                len(parts[0].split(" ")) == 2 and len(parts[1].split(" ")) == 2,
                "bad root scalar excerpt framing")
        value = parts[0].split(" ")[1]
        observed = integer(value, "root-supplied det_core")
        reported_bits = integer(parts[1].split(" ")[1], "root scalar det_core_bits")
        require(reported_bits > 0 and observed.bit_length() == reported_bits,
                "root scalar det_core_bits mismatch")
        require(observed == det, "independent root scalar det_core differs from receipt decimal")
        return sha256(source)
    require(raw.endswith(b"\n") and raw.count(b"\n") == 1 and b"\r" not in raw,
            "independent core decimal must be one complete LF line")
    observed = integer(raw.decode("ascii")[:-1], "independent core determinant")
    require(observed == det, "independent root scalar det(core) differs from receipt decimal")
    return sha256(source)


def self_test() -> None:
    divisor = (1 << 80) + 97
    quotient = 1048576
    det = -divisor * quotient
    result = payload_values(det, divisor, quotient)
    assert product_identity(det, divisor, quotient) == (0, -2 * divisor * quotient)
    assert result.quotient == quotient
    assert modular_ratio(det, divisor, 1000000007).quotient == quotient
    # Quick bounded small integer cross-check, completely independent of C.
    for a in range(-30, 31):
        for b in range(1, 30):
            q, r = divmod(abs(a), b)
            if a < 0 and r == 0 and q > 0:
                assert product_identity(a, b, q) == (0, a - b * q)
    plus, minus = product_identity(-6, 2, 3)
    require(plus == 0 and minus == -12, "correct scalar identity rejected")
    for a, b, q in ((0, 2, 3), (5, 2, 3), (-7, 2, 2), (-8, -2, 4),
                    (-6, 2, 2)):
        try:
            plus, minus = product_identity(a, b, q)
            require(plus == 0 and minus != 0, "negative scalar identity control")
        except ArithmeticError:
            pass
        else:
            raise AssertionError("accepted invalid scalar sign/product control")
    for value in ("-0", "00", "+1", "1_0", " 1", "12 3", "1\n", "１２"):
        try:
            integer(value, "negative grammar control")
        except ArithmeticError:
            pass
        else:
            raise AssertionError(f"accepted noncanonical decimal {value.encode('unicode_escape')!r}")
    assert decimal_sha("test", -123) == hashlib.sha256(b"-123").hexdigest()
    assert modular_ratio(-2 * 1048576, 2, 1000000007).residue == 998951431
    assert modular_ratio(-2 * 1048576, 2, 1000000007).quotient == 1048576
    # Generated only in this private test directory, never as a substitute for
    # the public algorithm. Each raw arithmetic result is independently tested.
    import tempfile
    with tempfile.TemporaryDirectory(prefix="k28-witness-test-") as directory:
        root = Path(directory)
        valid = f"DET_B -{divisor * quotient}\nD {divisor}\nQ {quotient}\nEXACT_PRODUCT=DET_B_PLUS_Q_TIMES_D_ZERO\n"
        raw = root / "valid.payload"
        raw.write_text(valid, encoding="ascii", newline="\n")
        result = verify_payload(raw, divisor)
        assert result.quotient == quotient
        for label, mutate in (
            ("quotient", lambda text: text.replace(f"Q {quotient}", f"Q {quotient + 1}")),
            ("sign", lambda text: text.replace("DET_B -", "DET_B ")),
            ("denominator", lambda text: text.replace(f"D {divisor}", f"D {divisor}0")),
            ("no-newline", lambda text: text[:-1]),
            ("extra-field", lambda text: text.replace("Q ", "Q junk ")),
        ):
            bad = root / (label + ".payload")
            bad.write_text(mutate(valid), encoding="ascii", newline="\n")
            try:
                verify_payload(bad, divisor)
            except ArithmeticError:
                pass
            else:
                raise AssertionError(f"accepted corrupted {label} control")
        raw_modular = root / "modular.receipt"
        source_text = ("K28_SELECTED_MODDET1\nprime 1000000007\nthreads 4\nflint_threads 4\n"
                       "flint_version 3.6.0\ncore_dimension 15746\n"
                       "original_matrix_nonzeros 11987260\nalgorithm nmod_mat_det_plus_classical_lu\n"
                       f"core_det_mod_prime {-det % 1000000007}\n"
                       f"independent_lu_det_mod_prime {-det % 1000000007}\nrelative_sign -1\n"
                       f"selected_det_mod_prime {det % 1000000007}\nrank_mod_prime 15746\n"
                       "cpu_seconds_builtin 1\ncpu_seconds_lu 2\n"
                       "STATUS exact_modular_nonzero_candidate_only_no_integer_determinant\n")
        raw_modular.write_text(source_text, encoding="ascii", newline="\n")
        import ScalarReplay
        source_text = source_text.replace("280310566", str((-det) % 1000000007)).replace(
            "719689441", str(det % 1000000007))
        assert "independent_lu_det_mod_prime" in source_text
        raw_modular.write_text(source_text, encoding="ascii", newline="\n")
        record = [line.split(" ") for line in source_text.splitlines()]
        for j, line in enumerate(record):
            if line[0] in ("core_det_mod_prime", "independent_lu_det_mod_prime"):
                line[1] = str((-det) % 1000000007)
            if line[0] == "selected_det_mod_prime":
                line[1] = str(det % 1000000007)
        source_text = "\n".join(" ".join(line) for line in record) + "\n"
        raw_modular.write_text(source_text, encoding="ascii", newline="\n")
        modular_result = ScalarReplay.modular_payload(raw_modular, det, divisor)
        assert modular_result["quotient_under_external_strict_bound"] == quotient
        raw_modular.write_text(source_text.replace("independent_lu_det_mod_prime",
                                                   "independent_lu_det_mod_prime_junk"),
                               encoding="ascii", newline="\n")
        try:
            ScalarReplay.modular_payload(raw_modular, det, divisor)
        except ArithmeticError:
            pass
        else:
            raise AssertionError("accepted reordered/altered modular descriptor")
    print("WITNESS_ARITHMETIC_SELF_TEST_OK exact_product=1 bounded_ratio=1 negative_grammar=1 raw_native_payload_negative_controls=7 old_modular_compare_negative_control=1")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required="-self-test" not in sys.argv and
                                               "--self-test" not in sys.argv)
    mode.add_argument("--payload", type=Path, help="raw four-line integer payload, not a receipt")
    mode.add_argument("--primitive", type=Path, help="full 840MB K28PRIMITIVE1 payload")
    mode.add_argument("--integer-receipt", type=Path, help="end-boundary check of its exact scalar fields")
    parser.add_argument("--self-test", action="store_true", help="pure arithmetic negative/grammar checks")
    parser.add_argument("--expected-sha256", help="input SHA-256 identity in all modes")
    parser.add_argument("--independent-core-decimal", type=Path,
                        help="explicit independently supplied det(core) decimal, not a reconstructed value")
    parser.add_argument("--row-ids", type=Path)
    parser.add_argument("--matrix", type=Path, help="actual 149155 by 92638 sparse A matrix")
    parser.add_argument("--primitive-sha256")
    parser.add_argument("--rows-sha256")
    parser.add_argument("--matrix-sha256")
    parser.add_argument("--denominator", help="explicit primitive denominator to compare")
    parser.add_argument("--modulus", type=int, default=1000000007)
    parser.add_argument("--strict-bound", type=int, default=1 << 21)
    args = parser.parse_args()
    try:
        if args.self_test:
            self_test()
        if args.matrix is not None or args.row_ids is not None:
            require(args.primitive is not None and args.matrix is not None and args.row_ids is not None,
                    "row and matrix replay requires --primitive --row-ids --matrix")
        if args.integer_receipt is not None:
            require(not any((args.payload, args.primitive, args.row_ids, args.matrix,
                             args.primitive_sha256, args.rows_sha256, args.matrix_sha256)),
                    "receipt boundary mode excludes unrelated arithmetic modes")
            numeric, source, file_hash = integer_receipt_scalars(args.integer_receipt,
                                                                  expected_sha256=args.expected_sha256)
            print(f"INTEGER_PAYLOAD_SHA256 {file_hash}")
            print(f"DET_CORE_DECIMAL_SHA256 {decimal_sha('det_core', numeric['det_core'])}")
            print(f"DET_B_DECIMAL_SHA256 {decimal_sha('det_B', numeric['det_selected_B'])}")
            print(f"D_DECIMAL_SHA256 {decimal_sha('D', numeric['primitive_denominator'])}")
            print("RELATION_DIRECT_DECIMAL det_B_plus_det_core=0 bit_lengths=validated")
            print(f"MODULAR_RESIDUES_DIRECT core={numeric['crosscheck_core_mod_prime']} selected_B={numeric['crosscheck_detB_mod_prime']} p={numeric['crosscheck_prime']}")
            if args.independent_core_decimal is not None:
                supplied_hash = canonical_core_decimal(args.independent_core_decimal, numeric["det_core"])
                print(f"INDEPENDENT_CORE_DECIMAL_SHA256 {supplied_hash}")
                print("ROOT_SCALAR_CORE_EQUALITY confirmed not_synthesized_from_quotient=1")
            print("REPLAY_BOUNDARY receipt_decimal_arithmetic_only determinant_recomputed=0 receipt_status_not_executed=1")
        elif args.payload is not None:
            require(args.row_ids is None and args.matrix is None and args.primitive_sha256 is None and
                    args.independent_core_decimal is None and args.rows_sha256 is None and args.matrix_sha256 is None,
                    "payload-only mode does not accept primitive replay inputs")
            denominator = integer(args.denominator, "primitive denominator") if args.denominator else None
            result = verify_payload(args.payload, denominator, expected_sha256=args.expected_sha256)
            print(f"INPUT_PAYLOAD_SHA256 {result.source_sha256}")
            ratio = modular_ratio(result.det_selected_b, result.denominator, args.modulus, args.strict_bound)
            print("ARITHMETIC_ENGINE native_product_plus_secondary_Euclidean_division receipt_algorithm=0")
            print(f"DET_B_DECIMAL_SHA256 {result.determinant_decimal_sha256}")
            print(f"D_DECIMAL_SHA256 {result.denominator_decimal_sha256}")
            print(f"PRODUCT_IDENTITY det_B_plus_D_times_Q=0 det_B={result.determinant_bit_length}_bits D={result.denominator_bit_length}_bits")
            print(f"MODULAR_RATIO residue={ratio.residue} signed={ratio.signed_residue} bounded_abs_Q={ratio.quotient}")
            print("DETERMINANT_ALGORITHM_RECOMPUTED 0")
        else:
            require(args.primitive is not None, "choose an input or --self-test alone")
            result = primitive_payload(args.primitive, row_ids=args.row_ids, matrix=args.matrix,
                                      expected_sha256=args.primitive_sha256,
                                      expected_rows_sha256=args.rows_sha256,
                                      expected_matrix_sha256=args.matrix_sha256)
            require(args.denominator is None or integer(args.denominator, "denominator") == result.denominator,
                    "primitive denominator differs from explicit comparison")
            print("ARITHMETIC_ENGINE full_coefficient_gcd_and_Bezout_from_serialized_values anchored_fields_only=0")
            print(f"PRIMITIVE_SHA256 {result.source_sha256}")
            print(f"PRIMITIVE_COUNTS coefficients={len(result.coefficients)} nonzero_bezout={result.nonzero_bezout} d_bits={result.denominator.bit_length()}")
            print(f"D_DECIMAL_SHA256 {decimal_sha('D', result.denominator)}")
            print("PRIMITIVE_GCD 1")
            print("BEZOUT_IDENTITY 1")
            print(f"ACTUAL_ROW_RELATION_RECOMPUTED {int(result.row_columns_recomputed)} original_columns={DIMENSION}")
            print("SOURCE_UNIT_TAPE_AND_SCALAR_DETERMINANT_RECOMPUTED 0")
        return 0
    except (ArithmeticError, OSError, UnicodeError) as error:
        print(f"K28_PAYLOAD_ARITHMETIC_FAILED {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
