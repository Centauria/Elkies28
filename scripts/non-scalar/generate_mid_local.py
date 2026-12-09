#!/usr/bin/env python3
"""Generate exact p=7,11,13 local certificates for genuine relation rows [0,20).

The generator reads and audits the pinned global CSR/RelationInput arrays directly.
No generated lookup, raw TSV, or previous special-place exponent list is used as a
membership fact.  Quadratic targets come from the exact norm of scaledRaw(a,b);
degree-one nonmembership comes from the independently evaluated eta residue.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
INPUT = Path(".scratch/non-scalar-pilot/input")
OUTPUT = Path("proof/NonScalar/GeneratedMidLocal.lean")
MANIFEST = Path("proof/NonScalar/GeneratedMidLocal.manifest.json")
NROWS, NCOLS = 149155, 92945
C1 = 64023127168000
K = 3436517841995946837496929249
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
MID_D = -69043295714402138353376748510210837676894689434302674
MID_C0 = -477846132838016545483767311994021463925059998869756371697804672685402165684154843
MID_C1 = 1286292667421777548566287022027195060870
PLACES = (("seven", 7, 3), ("eleven", 11, -3), ("thirteen", 13, 4))
EXPECTED_SHA256 = {
    "Columns.txt": "e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb",
    "RelationInput.txt": "a7b522a226bfed89bc7838319e67659ed98627b79948dae868b5e5c432072145",
    "RelationInteger.csr": "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1",
}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    with path.open("rb") as h:
        return hashlib.file_digest(h, "sha256").hexdigest()


def li(n: int) -> str:
    return f"({n})" if n < 0 else str(n)


def vp(x: int, p: int) -> int:
    require(x != 0, "vp of zero")
    x, e = abs(x), 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def load_columns() -> list[tuple[int, int | None]]:
    columns: list[tuple[int, int | None]] = []
    lines = (ROOT / INPUT / "Columns.txt").read_text("ascii").splitlines()
    require(len(lines) == NCOLS, f"Columns count {len(lines)}")
    for j, line in enumerate(lines):
        at, ps, label = line.split()
        p = int(ps)
        require(int(at) == j and prime(p), f"bad column line {j}")
        if label.startswith("r"):
            require(label[1:].isdigit(), f"bad ordinary label {j}")
            r = int(label[1:])
            require(0 <= r < p, f"bad raw root {j}")
            t = (-C1 * r - K) % p
            require((t * t * t + A * t + C) % p == 0, f"translated root mismatch {j}")
        else:
            require(label in ("j1", "j2", "j3"), f"bad special label {j}")
            r = None
        columns.append((p, r))
    require(sum(r is not None for _, r in columns) == 92928, "ordinary count")
    return columns


def audit_sources() -> tuple[list[tuple[int, int]], list[dict[str, Any]], dict[str, str]]:
    hashes = {name: sha256(ROOT / INPUT / name) for name in EXPECTED_SHA256}
    require(hashes == EXPECTED_SHA256, f"input hashes {hashes}")
    columns = load_columns()
    source_rows: list[list[tuple[int, int]]] = [[] for _ in range(20)]
    with (ROOT / INPUT / "RelationInteger.csr").open(encoding="ascii") as h:
        require(h.readline().split() == ["#", "rows", str(NROWS), "columns", str(NCOLS)],
                "CSR header")
        for row in range(NROWS):
            line = h.readline()
            require(line != "", f"CSR premature EOF {row}")
            previous = -1
            for cell in line.split():
                cs, es = cell.split(":")
                col, exponent = int(cs), int(es)
                require(previous < col < NCOLS and exponent != 0, f"CSR cell {row}:{cell}")
                if row < 20:
                    source_rows[row].append((col, exponent))
                previous = col
        require(h.read(1) == "", "extra CSR rows")

    records: list[dict[str, Any]] = []
    with (ROOT / INPUT / "RelationInput.txt").open(encoding="ascii") as h:
        for row, line in enumerate(h):
            values = json.loads(line)
            require(type(values) is list and len(values) == 4 and
                    all(type(value) is int for value in values), f"RelationInput {row}")
            a, b, n, d = values
            require(d > 0 and ((b > 0) if row < NROWS - 15515 else b == 0),
                    f"coefficient row {row}")
            if row >= 20:
                continue
            entries = source_rows[row]
            raw_product = Fraction(1)
            for col, exponent in entries:
                raw_product *= Fraction(columns[col][0]) ** exponent
            require(raw_product == abs(Fraction(n, d)),
                    f"raw norm factorization row {row}: {raw_product} != {abs(Fraction(n, d))}")
            s = a * C1 - b * K
            norm = s ** 3 + A * s * b ** 2 + C * b ** 3
            require(norm != 0 and norm * d == n * C1 ** 3, f"scaled norm source row {row}")
            places = {}
            failures = []
            for tag, p, r in PLACES:
                residue = a * MID_D * C1 - b * (MID_D * K + MID_C0 + r * MID_C1 + r * r)
                exponent = vp(norm, p)
                valid = residue % p != 0
                supported = valid and exponent % 2 == 0 and exponent > 0
                if not supported:
                    failures.append({"prime": p, "residue_mod_p": residue % p,
                                     "norm_exponent": exponent, "residue_certificate": valid})
                    continue
                target = exponent // 2
                places[tag] = {
                    "prime": p, "eta_residue": r, "residue_mod_p": residue % p,
                    "residue_certificate": True, "norm_exponent": exponent,
                    "quadratic_target": target,
                    "raw_rational_norm_exponent": vp(n, p) - vp(d, p),
                }
            require(not failures, f"unsupported mid certificates row {row}: {failures}")
            records.append({
                "row": row, "a": a, "b": b, "n": n, "d": d, "s": s, "norm": norm,
                "source_entries": entries, "source_signed_coordinates": len(entries),
                "raw_norm_factor_abs": str(raw_product), "places": places,
            })
        require(row == NROWS - 1 and len(records) == 20, "RelationInput full row count")
    return columns, records, hashes


def render(records: list[dict[str, Any]]) -> str:
    out = [
        "-- Generated by scripts/non-scalar/generate_mid_local.py; do not edit.",
        "-- Genuine rows [0,20): finite degree-one certificates and norm-derived",
        "-- exact quadratic orders.  No global ideal factorization is asserted.",
        "import NonScalar.MidLocal", "",
        "namespace Elkies28.NonScalar.GeneratedMidLocal", "",
        "set_option maxRecDepth 1000000", "set_option maxHeartbeats 10000000", "",
        "open NumberField IsDedekindDomain", "open Elkies28 Elkies28.K28Cubic",
        "open Elkies28.K28RowSixteen Elkies28.K28SmallResidueTwo",
        "open Elkies28.NonScalar.MidLocal", "",
    ]
    axiom_names: list[str] = []
    for rec in records:
        row, a, b, norm = rec["row"], rec["a"], rec["b"], rec["norm"]
        pre = f"row{row:05d}"
        pa, pb, pn = f"{pre}_a", f"{pre}_b", f"{pre}_scaledNorm"
        out += [
            f"/-- Genuine zero-based relation row {row}; {rec['source_signed_coordinates']} signed CSR entries. -/",
            f"def {pa} : ℤ := {li(a)}", f"def {pb} : ℤ := {li(b)}",
            f"def {pn} : ℤ := {li(norm)}", "",
            f"theorem {pre}_norm_scaledRaw : Algebra.norm ℤ (scaledRaw {pa} {pb}) = {pn} := by",
            "  rw [Elkies28.NonScalar.RawArithmetic.norm_scaledRaw]",
            f"  norm_num [Elkies28.NonScalar.RawArithmetic.rawLinearNorm, {pa}, {pb}, {pn},",
            "    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]", "",
            f"theorem {pre}_ne_zero : scaledRaw {pa} {pb} ≠ 0 := by",
            "  apply scaledRaw_ne_zero_of_norm_ne_zero",
            f"  rw [{pre}_norm_scaledRaw]", f"  norm_num [{pn}]", "",
        ]
        for tag, p, _ in PLACES:
            data = rec["places"][tag]
            e, target = data["norm_exponent"], data["quadratic_target"]
            cert = {"seven": "SevenLinearCertificate", "eleven": "ElevenLinearCertificate",
                    "thirteen": "ThirteenLinearCertificate"}[tag]
            v1, v2 = f"{tag.capitalize()}.vOne", f"{tag.capitalize()}.vTwo"
            linear = f"{pre}_{tag}_linear"
            norm_exact = f"{pre}_{tag}_norm_exact"
            quadratic = f"{pre}_{tag}_quadratic_exact"
            out += [
                f"theorem {linear} : scaledRaw {pa} {pb} ∉ {v1}.asIdeal := by",
                f"  apply {tag}_linear_not_mem",
                f"  norm_num [{cert}, midResidue, midD, midC0, midC1, {pa}, {pb},",
                "    K28Cubic.c1, K28Cubic.k]", "",
                f"theorem {norm_exact} : {p} ^ {e} ∣",
                f"    (Ideal.span {{scaledRaw {pa} {pb}}} : Ideal (𝓞 K28Cubic.K)).absNorm ∧",
                f"      ¬{p} ^ {e + 1} ∣ (Ideal.span {{scaledRaw {pa} {pb}}} :",
                "        Ideal (𝓞 K28Cubic.K)).absNorm := by",
                f"  rw [absNorm_span_scaledRaw, {pre}_norm_scaledRaw]",
                f"  constructor <;> norm_num [{pn}]", "",
                f"theorem {quadratic} : scaledRaw {pa} {pb} ∈ {v2}.asIdeal ^ {target} ∧",
                f"    scaledRaw {pa} {pb} ∉ {v2}.asIdeal ^ {target + 1} := by",
                f"  simpa using ({tag}_quadratic_exact_of_norm {pa} {pb} {e} {target}",
                f"    {pre}_ne_zero {linear} {norm_exact}.1 {norm_exact}.2 (by norm_num))", "",
            ]
            axiom_names += [linear, quadratic]
    out += [f"#print axioms {name}" for name in axiom_names]
    out += ["", "end Elkies28.NonScalar.GeneratedMidLocal", ""]
    return "\n".join(out)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true",
                        help="regenerate in memory and require exact reproducibility")
    args = parser.parse_args()
    _, records, hashes = audit_sources()
    lean = render(records)
    if args.check:
        require((ROOT / OUTPUT).read_text("utf-8") == lean, f"nonreproducible {OUTPUT}")
    else:
        (ROOT / OUTPUT).write_text(lean, "utf-8")
    manifest = {
        "schema": "elkies28-mid-local-v1",
        "generator": "scripts/non-scalar/generate_mid_local.py",
        "generator_sha256": sha256(Path(__file__).resolve()),
        "sources": hashes,
        "source_audit": {
            "rows_parsed": NROWS, "columns_parsed": NCOLS,
            "ordinary_translated_roots_checked": 92928,
            "genuine_row_range": {"start": 0, "stop": 20},
            "signed_source_coordinates": sum(r["source_signed_coordinates"] for r in records),
            "raw_norm_factorization_checked_per_row": True,
            "scaled_norm_identity": "N=(a*c1-b*k)^3+cubA*(a*c1-b*k)*b^2+cubC*b^3; N*d=n*c1^3",
        },
        "checks": [
            "all 60 eta-residue certificates are nonzero modulo their prime",
            "all 60 exact norm exponents are positive and even",
            "quadratic target is norm_exponent/2 because degree-one order is zero and inertia degree is two",
            "no generated lookup or prior special-place exponent list is used",
        ],
        "proof_boundary": {
            "proved": ["60 degree-one nonmembership theorems", "60 exact quadratic membership/nonmembership theorems"],
            "not_claimed": ["global ideal factorization", "full scaled factor assembly", "class-number conclusion"],
        },
        "rows": [{k: v for k, v in rec.items() if k != "source_entries"} for rec in records],
        "output": {"path": str(OUTPUT), "sha256": hashlib.sha256(lean.encode()).hexdigest(),
                   "bytes": len(lean.encode())},
    }
    if args.check:
        old = json.loads((ROOT / MANIFEST).read_text("utf-8"))
        old.pop("generator_sha256", None)
        new = dict(manifest)
        new.pop("generator_sha256", None)
        require(old == new, "manifest mismatch beyond generator self-hash")
    else:
        (ROOT / MANIFEST).write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", "utf-8")
    print(json.dumps({
        "rows": len(records), "linear_certificates": 60, "quadratic_exact": 60,
        "signed_source_coordinates": sum(r["source_signed_coordinates"] for r in records),
        "targets": {tag: sorted({r["places"][tag]["quadratic_target"] for r in records})
                    for tag, _, _ in PLACES},
        "output": str(OUTPUT), "check": args.check,
    }, indent=2))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"generation failed: {exc}", file=sys.stderr)
        raise
