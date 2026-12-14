#!/usr/bin/env python3
"""Generate direct simple theta-place Hensel certificates for pilot rows [0,20).

The input exponents come from independent reconciliation of the packed CSR and
lookup manifests.  For an actual simple retained coordinate they are the
signed raw entry plus one copy of the scalar c1 local order (the b already
occurs inside the raw relation factor).  Every emitted field is
recomputed from the displayed theta cubic h(X)=X^3+A*X+C; no eta-to-theta value
is used here.  In particular, the h derivative, lifted h divisibility, linear
residue decomposition, and exact next-power exclusion are independently
checked before emission.  Ramified places and primes 2,3 are not claimed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Any

import generate_pilot_scaled as source

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = Path("proof/NonScalar/GeneratedPilotThetaLocal.lean")
MANIFEST = Path("proof/NonScalar/GeneratedPilotThetaLocal.manifest.json")
A = source.A
C = source.C
PLACES = (
    # original retained coordinate, Lean tag, prime, actual theta residue
    (8, "seven", 7, 4),
    (9, "eleven", 11, 1),
    (10, "thirteen", 13, 11),
    (12, "seventeen", 17, 4),
    (13, "nineteen", 19, 18),
)


def require(ok: bool, message: str) -> None:
    if not ok:
        raise RuntimeError(message)


def li(n: int) -> str:
    return f"({n})" if n < 0 else str(n)


def vp(x: int, p: int) -> int:
    require(x != 0, "vp of zero")
    x, e = abs(x), 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def hensel(p: int, r0: int, depth: int) -> int:
    require(depth >= 1, "depth")
    require((r0**3 + A*r0 + C) % p == 0, f"bad base root mod {p}: {r0}")
    require((3*r0*r0 + A) % p != 0, f"nonsimple root mod {p}: {r0}")
    r, mod = r0, p
    inv = pow(3*r0*r0 + A, -1, p)
    for _ in range(1, depth):
        r += (-(r**3 + A*r + C)//mod*inv % p)*mod
        mod *= p
        require((r**3 + A*r + C) % mod == 0, "Hensel iteration")
    require((r-r0) % p == 0 and (3*r*r+A) % p != 0, "lift congruence/derivative")
    return r


def make_cert(a: int, b: int, p: int, r0: int, e: int) -> dict[str, int]:
    depth = max(1, e+1)
    r = hensel(p, r0, depth)
    s = a*source.C1-b*source.K
    residue = s-b*r
    pe, pe1 = p**e, p**(e+1)
    d = (residue % pe1)//pe
    quotient = (residue-pe*d)//pe1
    require(depth >= e+1, "depth")
    require((r**3+A*r+C) % p**depth == 0, "lifted polynomial divisibility")
    require(0 < d < p and residue-pe*d == pe1*quotient, "residual decomposition")
    require((pe*d) % pe1 != 0, "next power exclusion")
    require(vp(residue, p) == e, "linear-residue exponent")
    return {"r": r, "quotient": quotient, "e": e, "d": d, "depth": depth}


def build() -> tuple[list[dict[str, Any]], dict[str, str]]:
    columns, lookup, raw, signed, inverse, hashes = source.audit_sources()
    rows = []
    for row in range(20):
        a, b, numerator, denominator = raw[row]
        s = a*source.C1-b*source.K
        norm = s**3+A*s*b**2+C*b**3
        rawpoly = source.C1*a**3-source.C2*a*a*b+source.C3*a*b*b-source.C4*b**3
        require(norm == source.C1**2*rawpoly, f"norm/raw polynomial row {row}")
        require(norm*denominator == numerator*source.C1**3,
                f"RelationInput norm crosscheck row {row}")
        out = {"row": row, "a": a, "b": b, "s": s, "scaled_norm": str(norm),
               "certificates": []}
        for original, tag, p, r0 in PLACES:
            raw_e = signed.get((row, original), 0)
            source_p, source_root = columns[original]
            require(source_p == p and source_root is None, f"special column {original}")
            de = source.SPECIAL[original][2]
            # scaledRaw is c1 times the raw relation factor.  The multiplier is
            # one copy of c1, not b copies: the b already occurs inside the raw
            # relation factor.  At these five actual simple places c1 has order de.
            e = raw_e+de
            require(e == vp(s-b*r0, p), f"direct residue exponent row {row} col {original}")
            trace = (f"lookup signed raw exponent {raw_e} + c1 local order {de} "
                     f"(one scalar multiplier, not b copies) = {e}; "
                     f"independently vp((a*c1-b*k)-b*{r0},{p})")
            cert = make_cert(a, b, p, r0, e)
            require(vp(norm, p) >= e, "global norm lower bound")
            out["certificates"].append({
                "original": original, "retained": inverse[original], "tag": tag,
                "p": p, "theta_root": r0, "derivative_mod_p": (3*r0*r0+A)%p,
                "sparse_raw_exponent": raw_e, "per_b_denominator_exponent": de,
                "scaled_exponent": e, "source_trace": trace,
                "h_at_base_mod_p": (r0**3+A*r0+C)%p,
                "h_at_lift_mod_p_depth": (cert["r"]**3+A*cert["r"]+C) % p**cert["depth"],
                "linear_residue": str(s-b*cert["r"]), **cert})
        require(all(x["e"] == 0 for x in out["certificates"]),
                f"audited actual simple places are exact units in row {row}")
        rows.append(out)
    return rows, hashes


def render(rows: list[dict[str, Any]]) -> str:
    out = ["-- Generated by scripts/non-scalar/generate_pilot_theta.py; do not edit.",
           "-- Actual simple K28Special places: 008/7,009/11,010/13,012/17,013/19.",
           "-- p=2,3,5 and the ramified retained places are outside this module's scope.",
           "import NonScalar.SeparableThetaLocal", "",
           "namespace Elkies28.NonScalar.GeneratedPilotThetaLocal", "",
           "set_option maxRecDepth 1000000", "set_option maxHeartbeats 10000000", "",
           "open K28RowSixteen", "open Elkies28.NonScalar.SeparableThetaLocal", "",
           "local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩",
           "local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩",
           "local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩",
           "local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩",
           "local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩", ""]
    for rec in rows:
        row, a, b = rec["row"], rec["a"], rec["b"]
        pre = f"row{row:05d}"
        out += [f"def {pre}_a : ℤ := {li(a)}", f"def {pre}_b : ℤ := {b}", ""]
        for cc in rec["certificates"]:
            tag = cc["tag"]
            name = f"{pre}_{tag}_cert"
            out += [f"/-- Source: {cc['source_trace']}; h root {cc['theta_root']}, derivative mod p {cc['derivative_mod_p']}. -/",
                    f"def {name} : ThetaLocalCertificate where",
                    f"  r := {li(cc['r'])}", f"  quotient := {li(cc['quotient'])}",
                    f"  e := {cc['e']}", f"  d := {cc['d']}", f"  depth := {cc['depth']}", "",
                    f"theorem {name}_valid : {name}.ValidAt {cc['p']} {cc['theta_root']} {pre}_a {pre}_b := by",
                    "  decide +kernel", "",
                    f"theorem {pre}_{tag}_exact : scaledRaw {pre}_a {pre}_b ∈",
                    f"    v{tag.capitalize()}.asIdeal ^ {cc['e']} ∧",
                    f"    scaledRaw {pre}_a {pre}_b ∉ v{tag.capitalize()}.asIdeal ^ ({cc['e']}+1) := by",
                    f"  simpa only [{name}] using",
                    f"    {tag}_exact {pre}_a {pre}_b {name} {name}_valid", ""]
    out += ["end Elkies28.NonScalar.GeneratedPilotThetaLocal", ""]
    return "\n".join(out)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="recompute and compare without writing")
    args = ap.parse_args()
    rows, hashes = build()
    text = render(rows)
    manifest = {
        "schema": "elkies28-direct-simple-theta-local-v1",
        "generator": "scripts/non-scalar/generate_pilot_theta.py",
        "output": str(OUTPUT), "rows": len(rows), "certificates": 100,
        "positive_scaled_exponent_certificates": 0,
        "zero_scaled_exponent_certificates": 100,
        "actual_roots": {str(p): r0 for _, _, p, r0 in PLACES},
        "covered_columns": [x[0] for x in PLACES],
        "not_covered": "p=2,p=3,p=5 and ramified coordinates 11,14; this is not an all-support certificate",
        "residual_model": "(a*c1-b*k)-b*r = p^e*d+p^(e+1)*quotient",
        "lift_polynomial": "h(X)=X^3+A*X+C with derivative 3*r^2+A",
        "source_exponent_rule": "signed CSR/lookup raw exponent + one copy of v_p(c1); direct linear residue valuation confirms equality",
        "sha256_sources": hashes,
        "entries": rows,
        "output_sha256": hashlib.sha256(text.encode()).hexdigest(),
        "generator_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    mtext = json.dumps(manifest, indent=2)+"\n"
    if args.check:
        require((ROOT/OUTPUT).read_text() == text, "generated Lean differs")
        require((ROOT/MANIFEST).read_text() == mtext, "manifest differs")
        print(f"THETA_CHECK_OK rows=20 certificates=100 positive=0 zero=100 output_sha256={manifest['output_sha256']}")
    else:
        (ROOT/OUTPUT).write_text(text)
        (ROOT/MANIFEST).write_text(mtext)
        print(f"THETA_GENERATED rows=20 certificates=100 positive=0 zero=100 output_sha256={manifest['output_sha256']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
