#!/usr/bin/env python3
"""Negative exact-witness controls. No determinant/receipt rerun is claimed.

Uses tiny arbitrary integer payloads and calls the same full product checker as
live ScalarReplay.py. The controls emphatically do not validate det(B) itself.
Generated files are in a private temporary directory and deleted. Run with:
    uv run --no-project python -B WitnessArithmeticTests.py
"""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import WitnessArithmetic as arithmetic  # noqa: E402


def must_fail(label: str, callback) -> Exception:
    try:
        callback()
    except (arithmetic.ArithmeticError, ValueError) as error:
        if isinstance(error, AssertionError):
            raise
        print(f"EXPECTED_REJECT {label}: {type(error).__name__}")
        return error
    raise AssertionError(f"control {label} was erroneously accepted")


def tests() -> None:
    import ScalarReplay

    arithmetic.self_test()
    d, q = (1 << 256) + 111, 1 << 20
    b = -d * q
    assert arithmetic.payload_values(b, d, q).quotient == q
    must_fail("wrong quotient", lambda: arithmetic.payload_values(b, d, q + 1))
    must_fail("opposite sign", lambda: arithmetic.payload_values(-b, d, q))
    must_fail("zero determinant", lambda: arithmetic.payload_values(0, d, q))
    must_fail("zero denominator", lambda: arithmetic.payload_values(b, 0, q))
    must_fail("false hash", lambda: arithmetic.expect_hash(Path(__file__), "00" * 32))
    must_fail("invalid explicit bound", lambda: arithmetic.modular_ratio(b, d, 0))
    must_fail("small modulus not supporting ratio bound",
              lambda: arithmetic.modular_ratio(b, d, 11))
    for bad in ("1\n", "-0", "00", "１２", "1_0", " 1", "1 "):
        must_fail(f"decimal {bad.encode('unicode_escape')!r}", lambda bad=bad: arithmetic.integer(bad, "bad"))
    # Tampering with the original row mapping is rejected before a claim.
    with tempfile.TemporaryDirectory(prefix="k28-primitive-control-") as directory:
        root = Path(directory)
        bad_primitive = root / "primitive.txt"
        bad_primitive.write_text(
            "K28PRIMITIVE1\nselected_rows 92638\nexcluded_row 4\ndenominator 7\n"
            "nonzero_coefficients 0\n", encoding="ascii", newline="\n")
        must_fail("reduced witness accepted instead of full primitive payload",
                  lambda: arithmetic.primitive_payload(bad_primitive))
    # Canonical scalar annotations use integer(), never permissive int().
    with tempfile.TemporaryDirectory(prefix="k28-canonical-control-") as directory:
        root = Path(directory)
        core = root / "core.txt"
        for bad_bits in ("+4", "4 ", "04", "-4", "4_0"):
            core.write_text(f"det_core 8\ndet_core_bits {bad_bits}\n", encoding="utf-8", newline="\n")
            must_fail("noncanonical independent-core annotation", lambda: arithmetic.canonical_core_decimal(core, 8))
        good = root / "good_core.txt"
        good.write_text("det_core 8\ndet_core_bits 4\n", encoding="ascii", newline="\n")
        assert arithmetic.canonical_core_decimal(good, 8) == arithmetic.sha256(good)
        ids = root / "selected.ids"
        ids.write_bytes(b"K28ROWS1 149155 92638 92638\n0 \n")
        missing_primitive = root / "missing.primitive"
        missing_primitive.write_bytes(b"")
        # Row-id framing is rejected before the absent primitive is ever needed.
        must_fail("noncanonical row ID whitespace", lambda: arithmetic.primitive_payload(missing_primitive, row_ids=ids))
    print("CANONICAL_SCALAR_ANNOTATION_CONTROLS_OK applied_to_root_excerpt_syntax=1")
    # Wrong structure/residue is rejected even if a bare valid schema is copied.
    with tempfile.TemporaryDirectory(prefix="k28-modular-control-") as directory:
        p = Path(directory) / "modular.receipt"
        p.write_text("K28_SELECTED_MODDET1\nprime 1000000007\nthreads 4\nflint_threads 4\n"
                     "flint_version 3.6.0\ncore_dimension 15746\n"
                     "original_matrix_nonzeros 11987260\nalgorithm nmod_mat_det_plus_classical_lu\n"
                     f"core_det_mod_prime {-b % 1000000007}\n"
                     f"independent_lu_det_mod_prime {-b % 1000000007}\n"
                     f"relative_sign -1\nselected_det_mod_prime {b % 1000000007}\n"
                     "rank_mod_prime 15746\ncpu_seconds_builtin 1\ncpu_seconds_lu 2\n"
                     "STATUS exact_modular_nonzero_candidate_only_no_integer_determinant\n",
                     encoding="ascii", newline="\n")
        content = p.read_text(encoding="ascii")
        p.write_text(content.replace("core_det_mod_prime ", "core_det_mod_prime_junk "),
                     encoding="ascii", newline="\n")
        must_fail("modular core residue field/order malformed",
                  lambda: ScalarReplay.modular_payload(p, b, d))
        p.write_text(content, encoding="ascii", newline="\n")
        # A tiny test payload must not borrow a different exact scalar's literal
        # global residue constants. The modular identity is the real relation.
        ScalarReplay.modular_payload(p, b, d)
        p.write_text(content.replace(f"core_det_mod_prime {-b % 1000000007}",
                                     f"core_det_mod_prime {(-b + 1) % 1000000007}"),
                     encoding="ascii", newline="\n")
        must_fail("modular arithmetic identity changed without detection",
                  lambda: ScalarReplay.modular_payload(p, b, d))
    # If no result exists, a shell redirect must not be converted into reported
    # success by the command wrapper. Here it is an explicit missing-result test.
    with tempfile.TemporaryDirectory(prefix="k28-exit-control-") as directory:
        requested = Path(directory) / "intended-failure.json"
        command = [sys.executable, "-B", str(HERE / "ScalarReplay.py"),
                   "--scalar", "--receipt", "does-not-exist", "--output", str(requested)]
        result = subprocess.run(command, text=True, capture_output=True, check=False)
        assert result.returncode != 0 and not requested.exists()
        print(f"EXPECTED_REJECT missing exact payload: returncode={result.returncode}, no result generated")
    print("WITNESS_NEGATIVE_CONTROLS_OK payload_and_grammar_only=1 integer_determinant_recomputed=0")


if __name__ == "__main__":
    tests()
