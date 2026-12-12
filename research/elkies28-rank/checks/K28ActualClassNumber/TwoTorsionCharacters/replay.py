#!/usr/bin/env python3
"""Replay literal weights and finite-field characters; never infer ideal classes.

Default ``--mode full`` runs the full primary producer, its independent residue
checker, and the direct factorwise third checker. ``--mode direct-check`` is an
explicit verified-primary continuation: it does not fabricate a producer run;
it freshly checks raw W*CSR and directly recomputes every character against the
supplied primary record. Both modes use native CPython 3.12 and no GP or BNF.

``--preflight-only`` does only small algebraic tests, path/header inspection,
and root/field-map validation. Its private manifest is a preflight, not a new
canonical character result. All runtime receipts go to a new --output directory.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[5]
HERE = Path(__file__).resolve().parent
PYTHON = Path(getattr(sys, "_base_executable", sys.executable)).resolve(strict=True)
# Reuse the already reviewed standard-library receipt runner, not its GP replay.
sys.path.insert(0, str(ROOT / "research/elkies28-rank/checks/K28ActualClassNumber/UnitSaturation"))
from replay import invoke  # noqa: E402

import character_probe  # noqa: E402
import check_chars_direct  # noqa: E402
import independent_check  # noqa: E402
import verify_weights  # noqa: E402


def utc():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    answer = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(8 * 1024 * 1024), b""):
            answer.update(block)
    return answer.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw-input", required=True, type=Path,
                        help="actual RelationInput.txt (private, not installed by this component)")
    parser.add_argument("--raw-csr", required=True, type=Path,
                        help="actual RelationInteger.csr (private, not installed by this component)")
    parser.add_argument("--unit-data", required=True, type=Path,
                        help="directory containing pilot-support.txt and valuation-auth/v{3,4}-01..08.gp")
    parser.add_argument("--output", required=True, type=Path,
                        help="fresh private output directory for all generated weights, logs, and JSON")
    parser.add_argument("--lean-root", type=Path,
                        help="optional explicitly supplied, separately verified fixed-import build/lib/lean tree")
    parser.add_argument("--weights", type=Path,
                        help="optional explicit prior literal-W export; raw W*CSR is still fully replayed")
    parser.add_argument("--mode", choices=("full", "direct-check"), default="full")
    parser.add_argument("--verified-primary", type=Path,
                        help="required for direct-check; forbidden for full: an explicitly untrusted prior primary record")
    parser.add_argument("--preflight-only", action="store_true",
                        help="do no canonical arithmetic; record only selftests, paths/header, and all 12 field maps")
    args = parser.parse_args()
    if sys.version_info[:2] != (3, 12):
        raise RuntimeError("this certificate replay requires native CPython 3.12")
    if sys.flags.optimize != 0:
        raise RuntimeError("optimization is forbidden: certificate assertions must execute")
    if args.mode == "direct-check" and args.verified_primary is None:
        parser.error("direct-check requires explicit --verified-primary; use full to produce a new primary")
    if args.mode == "full" and args.verified_primary is not None:
        parser.error("--verified-primary belongs only to --mode direct-check")
    raw_input = args.raw_input.resolve(strict=True)
    raw_csr = args.raw_csr.resolve(strict=True)
    unit_data = args.unit_data.resolve(strict=True)
    unit_stream = unit_data / "pilot-support.txt"
    unit_dir = unit_data / "valuation-auth"
    if not raw_input.is_file() or not raw_csr.is_file():
        parser.error("--raw-input and --raw-csr must be actual files")
    if not unit_data.is_dir() or not unit_stream.is_file() or not unit_dir.is_dir():
        parser.error("--unit-data must contain pilot-support.txt and valuation-auth/")
    lean_root = args.lean_root.resolve(strict=True) if args.lean_root else None
    weights = args.weights.resolve(strict=True) if args.weights else None
    if lean_root is not None and not (lean_root / "K28ActualModFourMath.olean").is_file():
        parser.error("--lean-root must contain the reviewed K28ActualModFourMath.olean")
    if weights is None and lean_root is not None:
        prefix = str(lean_root)
        previous = os.environ.get("LEAN_PATH")
        os.environ["LEAN_PATH"] = prefix + (os.pathsep + previous if previous else "")
    fresh_export_required = weights is None
    if weights is not None and not weights.is_file():
        parser.error("--weights must be a literal-weight export file")
    primary_cache = args.verified_primary.resolve(strict=True) if args.verified_primary else None
    if primary_cache is not None and not primary_cache.is_file():
        parser.error("--verified-primary must be an actual JSON record")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    records = []
    manifest_path = out / "replay-manifest.json"

    def save(complete, stage):
        value = {
            "format": "K28_TWO_TORSION_PUBLIC_REPLAY_V1",
            "mode": args.mode,
            "stage": stage,
            "complete": complete,
            "preflight_only": args.preflight_only,
            "producer_executed": False,
            "independent_residue_checker_executed": False,
            "direct_factorwise_checker_executed": False,
            "raw_W_CSR_fully_replayed": False,
            "fresh_lean_export_requested": fresh_export_required and not args.preflight_only,
            "fresh_lean_export_executed": any(record["label"] == "01-lean-literal-weight-export"
                                              for record in records),
            "explicit_lean_object_root": str(lean_root) if lean_root else None,
            "explicit_prior_weight_export": str(weights) if (weights and not fresh_export_required) else None,
            "explicit_verified_primary_continuation": str(primary_cache) if primary_cache else None,
            "root": str(ROOT),
            "python": str(PYTHON),
            "input_paths": {"raw_input": str(raw_input), "raw_csr": str(raw_csr),
                            "unit_stream": str(unit_stream), "native_unit_weight_directory": str(unit_dir)},
            "source_cubic": str(ROOT / "proof/K28Cubic.lean"),
            "source_cubic_sha256": digest(ROOT / "proof/K28Cubic.lean"),
            "boundaries": ["finite_field_characters_only", "no_height_one_square_equations_in_this_component",
                            "no_actual_class_number", "no_ordinary_generation_or_Lean_global_index"],
            "commands": records,
        }
        # For completed stages, amend the flags instead of inferring success from an old log.
        for record in records:
            label = record["label"]
            if label == "02-raw-W":
                value["raw_W_CSR_fully_replayed"] = True
            elif label == "03-primary-producer":
                value["producer_executed"] = True
            elif label == "04-independent-residue-checker":
                value["independent_residue_checker_executed"] = True
            elif label == "05-direct-factorwise-checker":
                value["direct_factorwise_checker_executed"] = True
        manifest_path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")

    def run(label, command):
        started = utc()
        invoke([str(part) for part in command], out / (label + ".stdout.txt"))
        records.append({"label": label, "command": [str(part) for part in command],
                        "start_utc": started, "end_utc": utc(), "exit_code": 0,
                        "stdout": str(out / (label + ".stdout.txt")),
                        "stderr": str(out / (label + ".stdout.txt.stderr.txt"))})
        save(False, label + "-passed")

    save(False, "new-private-output-created")
    run("00-environment", [PYTHON, "-B", "-c",
        "import sys; assert sys.flags.optimize == 0; assert sys.version_info[:2] == (3,12); "
        "print('VERIFIER_PYTHON_ASSERTIONS_ENABLED',sys.executable,sys.version)"])
    print(f"NEW_PRIVATE_OUTPUT={out}", flush=True)
    print(f"ACTUAL_INPUTS raw={raw_input} csr={raw_csr} unit_data={unit_data}", flush=True)
    if args.preflight_only:
        verify_weights.small_orientation_test()
        character_probe.small_finite_field_test()
        independent_check.small_separate_field_test()
        check_chars_direct.selftest()
        constants = check_chars_direct.constants(ROOT)
        if weights:
            with weights.open("r", encoding="ascii") as stream:
                assert stream.readline().strip() == "K28_LITERAL_WEIGHTS_V1 20 149155"
            print("PREFLIGHT_WEIGHT_FILE_HEADER_OK full_W_CSR_replay=False", flush=True)
        if primary_cache:
            record = json.loads(primary_cache.read_text(encoding="utf-8"))
            assert record["format"] == "K28_TWO_TORSION_CHARACTER_PRIMARY_V1"
            assert [entry["q"] for entry in record["accepted"]] == list(check_chars_direct.Q_LIST)
            for entry in record["accepted"]:
                check_chars_direct.embeddings(entry["q"], constants, entry["roots"])
            print("PREFLIGHT_VERIFIED_PRIMARY_ROOTS_AND_CORRECT_RAW_FIELD_MAPS_OK full_character_replay=False", flush=True)
        save(True, "preflight-only-complete-not-a-character-result")
        print("PREFLIGHT_ONLY_COMPLETE no_full_W_CSR_no_character_replay_no_ideal_claim", flush=True)
        return 0

    if weights is None:
        weights = out / "literal-weights.txt"
        # Follow the earlier successful exporter's path policy exactly: native
        # Lean is found on PATH, dependency paths come from Lake, the optional
        # verified root comes first, and the ordinary build root comes last.
        lean = shutil.which("lean")
        lake = shutil.which("lake")
        if not lean or not lake:
            raise RuntimeError("native lean and lake are required for a fresh export")
        base = subprocess.check_output(
            [lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
        current_build = str((ROOT / ".lake/build/lib/lean").resolve())
        paths = [entry for entry in base.split(os.pathsep)
                 if str(Path(entry).resolve()) != current_build]
        if lean_root:
            paths.insert(0, str(lean_root))
        paths.append(current_build)
        os.environ["LEAN_PATH"] = os.pathsep.join(path for path in paths if path)
        run("01-lean-literal-weight-export",
            [lean, "-j1", "--run", HERE / "ExportWeights.lean", weights])
    else:
        print(f"EXPLICIT_PRIOR_WEIGHT_EXPORT={weights} fresh_full_raw_CSR_check=True", flush=True)
    run("02-raw-W", [PYTHON, "-B", HERE / "verify_weights.py", weights, raw_csr,
                     "--json", out / "weight-verification.json"])
    if args.mode == "full":
        primary = out / "primary-characters.json"
        run("03-primary-producer",
            [PYTHON, "-B", HERE / "character_probe.py", "--root", ROOT,
             "--raw-input", raw_input, "--weights", weights,
             "--unit-weights", unit_stream,
             "--weight-verification", out / "weight-verification.json",
             "--accepted-q", "12", "--max-k", "5000", "--json", primary])
        independent = out / "independent-check.json"
        run("04-independent-residue-checker",
            [PYTHON, "-B", HERE / "independent_check.py", primary,
             "--root", ROOT, "--raw-input", raw_input, "--weights", weights,
             "--unit-weights", unit_stream, "--json", independent])
        result = json.loads(independent.read_text(encoding="utf-8"))
        assert result["rank"] == 22
        assert result["unit_separation"]["observed_x_rank_modulo_unit_character_image"] == 20
    else:
        primary = primary_cache
        print(f"VERIFIED_PRIMARY_CONTINUATION source={primary} fresh_producer=False "
              "fresh_independent_residue_checker=False direct_full_recompute=True", flush=True)
        assert primary.parent.resolve() != out
    run("05-direct-factorwise-checker",
        [PYTHON, "-B", HERE / "check_chars_direct.py", "--root", ROOT,
         "--weights", weights, "--raw-input", raw_input,
         "--unit-weights", unit_dir, "--candidate-primary", primary,
         "--output", out / "direct-result.txt"])
    direct_lines = (out / "direct-result.txt").read_text(encoding="utf-8").splitlines()
    assert "rank_full_23 22 rank_unit_image 2 rank_x_relative 20" in direct_lines
    assert "checked_nonzero_x_products 1048575" in direct_lines
    assert "checked_x_vs_span_units_products 4194300" in direct_lines
    save(True, "finite-character-replay-complete")
    print(f"FINITE_CHARACTER_REPLAY_COMPLETE rank=22 unit_image=2 x_relative=20 output={out}", flush=True)
    print("STILL_REQUIRED full original prime valuations and exact (x_t)=a_t^2 for the intended height-one ideals", flush=True)
    print("NOT_CLAIMED actual_class_number rank_elkies28 ordinary_generation full_unit_basis Lean_global_index", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
