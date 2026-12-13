#!/usr/bin/env python3
"""Render a bounded, no-BNF GP batch for literal shortIdeal rows 0 through 21.

This is external exact arithmetic discovery, not a Lean proof.  Read-only imports
must not create pycache outside this owned batch directory.  Run without -O.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import sys

sys.dont_write_bytecode = True
assert __debug__
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
DISCOVERY = HERE.parents[1] / "short-class-discovery"
REPRESENTATION = HERE.parent
MODULE_PATH = DISCOVERY / "discover.py"
spec = importlib.util.spec_from_file_location("short_class_batch_previous", MODULE_PATH)
assert spec and spec.loader
previous = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = previous
spec.loader.exec_module(previous)

PRIMES = [2, 5, 7, 11, 13, 17, 19, 48463, 20650099,
          315574902691581877528345013999136728634663121,
          376018840263193489397987439236873583997122096511452343225772113000611087671413]


def wsl_path(path: Path) -> str:
    resolved = path.resolve()
    assert resolved.drive and len(resolved.drive) == 2
    return "/mnt/" + resolved.drive[0].lower() + resolved.as_posix()[2:]


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--slot", type=int, choices=(1, 2), required=True)
    args = parser.parse_args()
    indices = list(range(22))
    constants, rows = previous.constants_and_rows(indices)
    assert len(rows) == 22
    all22_path = DISCOVERY / "all22.json"
    residual_path = REPRESENTATION / "residual.json"
    old_gp_path = REPRESENTATION / "attempt.gp"
    all22 = json.loads(all22_path.read_text(encoding="utf-8"))
    residual = json.loads(residual_path.read_text(encoding="utf-8"))
    old_gp = old_gp_path.read_text(encoding="utf-8")
    assert len(all22["records"]) == 22
    assert [r["i"] for r in all22["records"]] == indices
    assert residual["selected_shortIdeal_zero_based"] == 0

    c1 = constants["c1"]
    k = constants["k"]
    d = constants["d"]
    dfield = constants["Dfield"]

    def triple_poly(v) -> str:
        a, b, e = v
        return f"({c1 * a - 2 * d * e}+({c1 * b - k * e})*x+({e})*x^2)/{c1}"

    # Row 0 must be exactly the independently verified earlier input, not a new
    # transcription. Compare both literal triples and their GP encodings.
    assert list(rows[0][0]) == residual["z"]
    assert list(rows[0][1]) == residual["u"]
    assert f"z0={triple_poly(rows[0][0])};" in old_gp
    assert f"u0={triple_poly(rows[0][1])};" in old_gp
    assert f"if(idealnorm(nf,I0)!={residual['idealNorm']}," in old_gp
    assert f"c1={c1}; k={k}; xiD={d}; dfield={dfield};" in old_gp

    poly = previous.norm_polynomial(constants)
    manifest_rows = []
    for i, (z, u) in zip(indices, rows):
        record = all22["records"][i]
        norm_z = previous.poly_eval(poly, z)
        assert norm_z == previous.norm_resultant(z, constants) == record["normZ_signed"]
        ideal_norm = math.isqrt(abs(norm_z))
        assert ideal_norm * ideal_norm == abs(norm_z)
        assert ideal_norm == record["idealNorm_from_shortIdeal_sq"]
        manifest_rows.append({
            "index_zero_based": i,
            "z_in_1_theta_eta": list(z),
            "u_in_1_theta_eta": list(u),
            "normZ_tensor_and_resultant": norm_z,
            "idealNorm_exact_square_root": ideal_norm,
        })
    assert manifest_rows[0]["idealNorm_exact_square_root"] == residual["idealNorm"]

    outdir = HERE / "out" / f"attempt{args.slot}"
    # The bounded runner executes GP with ROOT as its working directory.
    # Keep the source portable: only the separate runtime receipt may record
    # the absolute executable or working-directory paths.
    gp_out = outdir.relative_to(ROOT).as_posix()
    script_path = HERE / f"attempt{args.slot}.gp"
    lines = [
        "/* Bounded all-22 literal shortIdeal reduction batch; external discovery only. */",
        "/* One idealred and one idealfactor(...,200441) per attempted ideal; no BNF/GRH. */",
        "failcheck(s) = {print(\"LOUD_FAILURE=\",s); quit(1);};",
        "default(nbthreads,1);",
        "default(parisize,268435456);",
        "default(parisizemax,805306368);",
        "default(realprecision,128);",
        f"c1={c1}; k={k}; xiD={d}; dfield={dfield};",
        f"cubA={constants['cubA']}; cubC={constants['cubC']};",
        "h=x^3+cubA*x+cubC;",
        "if(poldisc(h)!=c1^2*dfield,failcheck(\"polynomial discriminant transport mismatch\"));",
        "discPrimes=[" + ",".join(map(str, PRIMES)) + "];",
        "nf=nfinit([h,discPrimes]);",
        "if(nf.disc!=dfield,failcheck(\"maximal-order discriminant mismatch\"));",
        "eta0=(x^2-k*x-2*xiD)/c1;",
        "expected=[1,x,eta0]~;",
        "B0=matrix(3,3,i,j,nfalgtobasis(nf,expected[j])[i]);",
        "if(B0!=matid(3),failcheck(\"(1,theta,eta) coordinate transport is not identity\"));",
        "print(\"BASIS_CHANGE_EXPECTED_ROWS_IN_NFZK=\",B0);",
        "print(\"NF_DISC=\",nf.disc);",
        "attemptedCount=0; clearedCount=0;",
    ]
    for row in manifest_rows:
        i = row["index_zero_based"]
        tag = f"{i:02d}"
        z, u, norm = rows[i][0], rows[i][1], row["idealNorm_exact_square_root"]
        status = f"{gp_out}/status-{tag}.txt"
        summary = f"{gp_out}/summary.txt"
        candidate_j = f"{gp_out}/candidate-{tag}-J.gp"
        candidate_f = f"{gp_out}/candidate-{tag}-F.gp"
        candidate_p = f"{gp_out}/candidate-{tag}-principalPart.gp"
        lines += [
            f"z{tag}={triple_poly(z)};",
            f"u{tag}={triple_poly(u)};",
            f"I{tag}=idealhnf(nf,z{tag},u{tag});",
            f"if(idealpow(nf,I{tag},2)!=idealhnf(nf,z{tag}),failcheck(\"I{tag} square mismatch\"));",
            f"if(idealnorm(nf,I{tag})!={norm},failcheck(\"I{tag} norm mismatch\"));",
            f"red{tag}=idealred(nf,[I{tag},1]);",
            f"J{tag}=idealhnf(nf,red{tag}[1]); principalPart{tag}=red{tag}[2];",
            f"if(idealmul(nf,J{tag},principalPart{tag})!=I{tag},failcheck(\"extended idealred identity mismatch {tag}\"));",
            f"F{tag}=idealfactor(nf,J{tag},200441);",
            f"cleared{tag}=(idealfactorback(nf,F{tag})==J{tag});",
            "attemptedCount=attemptedCount+1;",
            f"write(\"{status}\",Str(\"index={i}; square_and_norm_verified=1; extended_idealred_identity=1; factorback_equals_J=\",cleared{tag},\"; J_norm=\",idealnorm(nf,J{tag})));",
            f"if(cleared{tag},clearedCount=clearedCount+1);",
            f"if(cleared{tag},write(\"{candidate_j}\",Str(\"J{tag}=\",J{tag})));",
            f"if(cleared{tag},write(\"{candidate_f}\",Str(\"F{tag}=\",F{tag})));",
            f"if(cleared{tag},write(\"{candidate_p}\",Str(\"principalPart{tag}=\",principalPart{tag})));",
            f"if(cleared{tag},print(\"BATCH_CLEARED_INDEX={i}\"));",
            f"if(cleared{tag},write(\"{summary}\",Str(\"BATCH_EARLY_CLEARED attempted=\",attemptedCount,\" cleared=\",clearedCount,\" candidate_index={i} FINAL_SUCCESS_MARKER=23\")));",
            "if(cleared" + tag + ",quit(23));",
            f"print(\"BATCH_ROW={i} STATUS=NOT_CLEARED\");",
        ]
    lines += [
        f"write(\"{gp_out}/summary.txt\",Str(\"BATCH_COMPLETE attempted=\",attemptedCount,\" cleared=\",clearedCount,\" FINAL_SUCCESS_MARKER=23\"));",
        "print(\"BATCH_COMPLETE attempted=\",attemptedCount,\" cleared=\",clearedCount,\" FINAL_SUCCESS_MARKER=23\");",
        "quit(23);",
    ]
    script = "\n".join(lines) + "\n"
    for forbidden in ("bnfinit", "bnfisprincipal", "idealfromgens", "iferr", "abort(", "\\"):
        assert forbidden not in script, forbidden
    for i in indices:
        tag = f"{i:02d}"
        assert script.count(f"red{tag}=idealred(nf,[I{tag},1]);") == 1
        assert script.count(f"F{tag}=idealfactor(nf,J{tag},200441);") == 1
    assert script.count("quit(23));") == 22  # one early-exit test per row
    assert script.endswith("quit(23);\n")
    script_path.write_text(script, encoding="utf-8", newline="\n")

    source_paths = [
        Path(__file__), MODULE_PATH, all22_path, residual_path, old_gp_path,
        ROOT / "proof" / "K28ActualTwoTorsionShort.lean",
        ROOT / "proof" / "K28Cubic.lean",
        ROOT / "proof" / "K28EtaGenerator.lean",
    ]
    manifest = {
        "level": "external exact arithmetic discovery; not a Lean proof or generation claim",
        "slot": args.slot,
        "indices": indices,
        "constants": constants,
        "rows": manifest_rows,
        "row0_matches_residual_json_and_existing_attempt_gp": True,
        "independent_norms": "tensor determinant and exact theta-power resultant agree for all 22; ideal norms are exact square roots and match all22.json",
        "gp_script": script_path.name,
        "gp_success_marker": 23,
        "gp_arithmetic_assertion_failure_marker": 1,
        "factor_bound_argument": 200441,
        "per_ideal_limits": {"idealred_calls": 1, "idealfactor_calls": 1},
        "acceptance": "idealfactorback(nf,F)=J exactly after exact I^2=(z), known ideal norm, and J*principalPart=I",
        "no_cleared_interpretation": "bounded failure only; no nonmembership, nonprincipality, ordinaryPiModTwo surjectivity, or ordinary generation conclusion",
        "candidate_mapping_obligation": "Every degree-one prime needs actual Datum, translatedRoot, rawColumn, and independently decoded keep; small rational primes require actual smallPlace semantics and no raw-column deletion assumption.",
        "sourceSha256": {str(p.relative_to(ROOT)).replace("\\", "/"): digest(p) for p in source_paths},
    }
    manifest_path = HERE / f"manifest-attempt{args.slot}.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n",
                             encoding="utf-8", newline="\n")
    print(json.dumps({"script": str(script_path), "manifest": str(manifest_path),
                      "rows": len(rows), "expected_output_directory": str(outdir)}, indent=2))


if __name__ == "__main__":
    main()
