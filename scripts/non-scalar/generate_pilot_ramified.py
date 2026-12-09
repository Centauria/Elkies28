#!/usr/bin/env python3
"""Generate exact ramified 17/19 local certificates for pilot rows [0,20).

The source exponents are reconciled independently against the packed CSR,
GeneratedPilotScaled.manifest.json, and the exact integer norm.  The proof uses
the actual two-prime fibre and a unit residue at the simple complement, not a
Hensel lift at the double root.  Only the p-adic valuation of the norm is used;
no whole-norm factorization is asserted by the generated Lean theorem.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any

import generate_pilot_scaled as source

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = Path("proof/NonScalar/GeneratedPilotRamifiedLocal.lean")
MANIFEST = Path("proof/NonScalar/GeneratedPilotRamifiedLocal.manifest.json")
SCALED_MANIFEST = Path("proof/NonScalar/GeneratedPilotScaled.manifest.json")
# retained ramified column, retained simple column, tag, p, double theta root,
# simple theta root, c1 local order at the ramified place
PLACES = (
    (11, 12, "seventeen", 17, 15, 4, 4),
    (14, 13, "nineteen", 19, 10, 18, 2),
)


def require(ok: bool, message: str) -> None:
    if not ok:
        raise RuntimeError(message)


def vp(x: int, p: int) -> int:
    require(x != 0, "vp of zero")
    x, e = abs(x), 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def build() -> tuple[list[dict[str, Any]], dict[str, str]]:
    columns, _, raw, signed, inverse, hashes = source.audit_sources()
    scaled_rows, scaled_hashes = source.build()
    scaled_manifest = json.loads((ROOT/SCALED_MANIFEST).read_text("utf-8"))
    require(scaled_manifest["schema"] == "elkies28-independent-pilot-scaled-v1",
            "unexpected scaled manifest schema")
    require(len(scaled_manifest["rows"]) == 20, "scaled manifest row count")
    hashes[str(SCALED_MANIFEST)] = hashlib.sha256((ROOT/SCALED_MANIFEST).read_bytes()).hexdigest()
    hashes.update({k: v for k, v in scaled_hashes.items() if k not in hashes})
    rows: list[dict[str, Any]] = []
    for row in range(20):
        a, b, _, _ = raw[row]
        s = a*source.C1-b*source.K
        norm = s**3+source.A*s*b**2+source.C*b**3
        require(str(a) == scaled_manifest["rows"][row]["a"] and
                b == scaled_manifest["rows"][row]["b"], f"scaled manifest a/b row {row}")
        out: dict[str, Any] = {"row": row, "a": a, "b": b, "s": s,
                               "scaled_norm": str(norm), "certificates": []}
        authoritative = {f["extended_column"]: f["exponent"]
                         for f in scaled_manifest["rows"][row]["positive_norm_factors"]
                         if f["extended_column"] in (11, 12, 13, 14)}
        for original, simple_original, tag, p, double_root, simple_root, de in PLACES:
            raw_e = signed.get((row, original), 0)
            simple_raw_e = signed.get((row, simple_original), 0)
            simple_de = source.SPECIAL[simple_original][2]
            e = raw_e+de
            require(source.SPECIAL[original] == (p, 1, de), f"ramified source data {original}")
            require(source.SPECIAL[simple_original][0] == p, f"simple source data {simple_original}")
            require(columns[original][1] is None and columns[simple_original][1] is None,
                    "actual special raw roots are absent")
            require(inverse[original] == original and inverse[simple_original] == simple_original,
                    "retained coordinate mapping")
            require(simple_raw_e+simple_de == 0, f"simple complement is not a unit row {row}/{p}")
            require(authoritative.get(original) == e and simple_original not in authoritative,
                    f"authoritative scaled exponent row {row}/{p}")
            require(scaled_rows[row]["scaled"].get(original) == e and
                    simple_original not in scaled_rows[row]["scaled"],
                    f"recomputed scaled exponent row {row}/{p}")
            require(vp(norm, p) == e, f"norm valuation row {row}/{p}")
            require((s-b*simple_root) % p != 0, f"simple residue row {row}/{p}")
            require(b % p != 0, f"b unit row {row}/{p}")
            hdouble = double_root**3+source.A*double_root+source.C
            hsimple = simple_root**3+source.A*simple_root+source.C
            require(hdouble % p == 0 and (3*double_root**2+source.A) % p == 0,
                    f"actual double theta root {p}")
            require(hsimple % p == 0 and (3*simple_root**2+source.A) % p != 0,
                    f"actual simple theta root {p}")
            digit = (abs(norm)//(p**e)) % p
            require(0 < digit < p, "exact norm digit")
            out["certificates"].append({
                "retained": original, "simple_retained": simple_original,
                "tag": tag, "p": p, "e": e, "raw_exponent": raw_e,
                "c1_ramified_order": de, "double_theta_root": double_root,
                "double_root_h_mod_p": hdouble % p,
                "double_root_derivative_mod_p": (3*double_root**2+source.A) % p,
                "simple_theta_root": simple_root,
                "simple_linear_residue_mod_p": (s-b*simple_root) % p,
                "norm_valuation": vp(norm, p), "exact_norm_digit_mod_p": digit,
                "source_trace": (f"CSR raw exponent {raw_e} + c1 local order {de} = {e}; "
                                 f"GeneratedPilotScaled.Data retained {original} exponent {e}; "
                                 f"independently vp(N,{p})={e}; simple theta root {simple_root} "
                                 f"has nonzero linear residue {(s-b*simple_root)%p}"),
            })
        rows.append(out)
    require([c["e"] for r in rows for c in r["certificates"] if c["p"] == 17].count(5) == 2,
            "17 exceptional rows")
    require([c["e"] for r in rows for c in r["certificates"] if c["p"] == 19].count(3) == 3,
            "19 exceptional rows")
    return rows, hashes


def render(rows: list[dict[str, Any]]) -> str:
    out = ["-- Generated by scripts/non-scalar/generate_pilot_ramified.py; do not edit.",
           "-- Actual ramified K28Special places 011/17 and 014/19, all 20 pilot rows.",
           "-- Exact norm digit + exclusion at the simple complement; no ramified Hensel claim.",
           "import NonScalar.GeneratedPilotThetaLocal",
           "import NonScalar.RamifiedScaledLocal", "",
           "namespace Elkies28.NonScalar.GeneratedPilotRamifiedLocal", "",
           "set_option maxRecDepth 1000000", "set_option maxHeartbeats 10000000", "",
           "open K28RowSixteen",
           "open Elkies28.NonScalar.GeneratedPilotThetaLocal",
           "open Elkies28.NonScalar.RamifiedScaledLocal", ""]
    for rec in rows:
        row = rec["row"]
        pre = f"row{row:05d}"
        for cc in rec["certificates"]:
            tag, p, e = cc["tag"], cc["p"], cc["e"]
            name = f"{pre}_{tag}_ram_cert"
            out += [f"/-- Source: {cc['source_trace']}; double root {cc['double_theta_root']} has derivative {cc['double_root_derivative_mod_p']} mod {p}. -/",
                    f"def {name} : RamifiedNormCertificate where",
                    f"  e := {e}", "",
                    f"theorem {name}_valid : {name}.ValidAt {p} {pre}_a {pre}_b {cc['simple_theta_root']} := by",
                    "  decide +kernel", "",
                    f"theorem {pre}_{tag}_ram_exact : scaledRaw {pre}_a {pre}_b ∈",
                    f"    v{tag.capitalize()}Ram.asIdeal ^ {e} ∧",
                    f"    scaledRaw {pre}_a {pre}_b ∉ v{tag.capitalize()}Ram.asIdeal ^ ({e}+1) := by",
                    f"  simpa only [{name}] using",
                    f"    RamifiedScaledLocal.{tag}_exact {pre}_a {pre}_b {name} {name}_valid", ""]
    out += ["end Elkies28.NonScalar.GeneratedPilotRamifiedLocal", ""]
    return "\n".join(out)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="recompute and compare without writing")
    args = ap.parse_args()
    rows, hashes = build()
    text = render(rows)
    entries = [c for r in rows for c in r["certificates"]]
    manifest = {
        "schema": "elkies28-direct-ramified-norm-local-v1",
        "generator": "scripts/non-scalar/generate_pilot_ramified.py",
        "output": str(OUTPUT), "rows": 20, "certificates": 40,
        "covered_ramified_columns": [11, 14],
        "exponent_histogram": {
            "17": {str(e): sum(c["p"] == 17 and c["e"] == e for c in entries) for e in (4, 5)},
            "19": {str(e): sum(c["p"] == 19 and c["e"] == e for c in entries) for e in (2, 3)},
        },
        "actual_double_theta_roots": {"17": 15, "19": 10},
        "simple_complement_theta_roots": {"17": 4, "19": 18},
        "proof_method": "exact multiplicity from vp(integer norm), degree-one absNorm, actual two-prime fibre, and nonmembership at the simple complement",
        "proof_boundary": "only retained ramified columns 11 and 14 for rows [0,20); no derivative/nonzero-Hensel assertion at either double root; no whole-norm factorization claimed",
        "checks": [
            "packed CSR, lookup, a/b, and authoritative GeneratedPilotScaled exponents reconciled",
            "raw exponent plus one c1 ramified order equals independently computed vp(scaled norm)",
            "simple complement has raw+c1 exponent zero and nonzero direct theta linear residue in every row",
            "double theta roots and vanishing derivatives checked directly from h=X^3+A*X+C",
            "exact norm digits are nonzero; b is a unit at 17 and 19",
        ],
        "sha256_sources": hashes, "entries": rows,
        "output_sha256": hashlib.sha256(text.encode()).hexdigest(),
        "generator_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    mtext = json.dumps(manifest, indent=2)+"\n"
    if args.check:
        require((ROOT/OUTPUT).read_text("utf-8") == text, "generated Lean differs")
        require((ROOT/MANIFEST).read_text("utf-8") == mtext, "manifest differs")
        print(f"RAMIFIED_CHECK_OK rows=20 certificates=40 output_sha256={manifest['output_sha256']}")
    else:
        (ROOT/OUTPUT).write_text(text, encoding="utf-8")
        (ROOT/MANIFEST).write_text(mtext, encoding="utf-8")
        print(f"RAMIFIED_GENERATED rows=20 certificates=40 output_sha256={manifest['output_sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
