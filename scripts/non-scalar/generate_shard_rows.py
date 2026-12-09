#!/usr/bin/env python3
"""Generate Lean certificates for an authenticated non-scalar row interval.

The default interval is [20,70); --start/--stop/--plan/--out select another shard.

The source plan supplies finite arithmetic data, not Lean proofs.  Every actual
matrix row is decoded again by Lean, every ordinary prime uses its generated
RootCert identity, and all local ideal divisibilities are derived from generic
arbitrary-a,b theorems.  ``--check`` compares all generated files byte-for-byte.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_START = 20
DEFAULT_STOP = 70
BASE_DEN = {
    0: 20, 1: 10, 5: 3, 6: 3, 7: 3, 8: 2, 9: 1, 10: 2,
    11: 4, 12: 2, 13: 1, 14: 2, 92638: 2, 92639: 1, 92640: 2,
}
QA = -570816353154148311752055700176740771582015439990868096
QB = 81457827257050340823648163002183585044968135644715574706564256742235880623668737312059630600442312844182996
QC = -3420404718387725243061769134355617439556252464513002948584026395636607090996257310172315136733847650047840826876392573527552602187744072544347496466495626891216
BASIS_DEN = 5230988218979450344035818867738487706759578760811828636017440945759885024494436
BASIS_C = -10461976437958900688071637735476975413519157521623657272034881891519770048988872
BASIS_B = -285408176577074155876027850088370385791007719995434048
MID_D = -69043295714402138353376748510210837676894689434302674
MID_C0 = -477846132838016545483767311994021463925059998869756371697804672685402165684154843
MID_C1 = 1286292667421777548566287022027195060870
C1 = 64023127168000
K = 3436517841995946837496929249
DIVISIBLE_LINEAR = {
    "sevenLinear": (7, 8, 3),
    "thirteenLinear": (13, 10, 4),
}
DIVISIBLE_AUX = {"quadraticSeven": 7, "quadraticThirteen": 13}
SMALL_FAMILIES = {
    "twoFirst", "twoSecond", "threeFirst", "threeSecond", "threeThird",
    "fiveFirst", "fiveSecond", "fiveThird", "seventeenRamified",
    "nineteenRamified",
}
RAW_ONLY_FAMILIES = SMALL_FAMILIES | {
    "ordinary", "sevenLinear", "elevenLinear", "thirteenLinear",
    "seventeenSimple", "nineteenSimple",
}
AUX_FAMILIES = {"quadraticSeven", "quadraticEleven", "quadraticThirteen"}
LARGE48463_ROOT_CERTS = {
    "large48463Ramified": {
        "column": 4899, "p": 48463, "rawRoot": 34187, "translatedRoot": 5956,
        "ramificationIndex": 2, "cert": "cert4899",
        "ordinaryPrime": "ordinaryPrime4899_eq_cert",
        "ordinaryPrimeAbsNorm": "ordinaryPrime4899_absNorm",
    },
    "large48463Simple": {
        "column": 4900, "p": 48463, "rawRoot": 20044, "translatedRoot": 36551,
        "ramificationIndex": 1, "cert": "cert4900",
        "ordinaryPrime": "ordinaryPrime4900_eq_cert",
        "ordinaryPrimeAbsNorm": "ordinaryPrime4900_absNorm",
    },
}
ROOT_CERT_FAMILIES = {"ordinary", *LARGE48463_ROOT_CERTS}
THREE_CERT = {
    "threeFirst": ("002", "cert002", "primeOfCert002"),
    "threeSecond": ("003", "cert003", "primeOfCert003"),
    "threeThird": ("004", "cert004", "primeOfCert004"),
}
FIVE_API = {
    "fiveFirst": ("vFour", 1),
    "fiveSecond": ("vTwo", 3),
    "fiveThird": ("vThree", 2),
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    return hashlib.file_digest(path.open("rb"), "sha256").hexdigest()


def li(value: int) -> str:
    return f"({value})" if value < 0 else str(value)


def vp(value: int, prime: int) -> int:
    require(value != 0, "vp(0) is not a finite certificate")
    value = abs(value)
    result = 0
    while value % prime == 0:
        result += 1
        value //= prime
    return result


def mid_residue(a: int, b: int, root: int) -> int:
    return a * MID_D * C1 - b * (MID_D * K + MID_C0 + root * MID_C1 + root * root)


def divisible_certificate_prime(row: dict[str, Any]) -> int | None:
    """Authenticate the narrow p|b tail path; ordinary rows return None."""
    r, a, b = row["row"], row["a"], row["b"]
    candidates = [p for p in (7, 13) if b % p == 0]
    require(len(candidates) <= 1, f"ambiguous divisible prime row {r}")
    if not candidates:
        return None
    p = candidates[0]
    family = "sevenLinear" if p == 7 else "thirteenLinear"
    j, root = (8, 3) if p == 7 else (10, 4)
    aux = 92638 if p == 7 else 92640
    s, norm = row["scaledLinear"], row["scaledNorm"]
    require(s % p == 0, f"scaledLinear not divisible by {p} at row {r}")
    require(vp(norm, p) == 5, f"scaled norm digit is not five at row {r}")
    residue = mid_residue(a, b, root)
    require(residue % p == 0 and residue % (p * p) != 0,
            f"bad divisible second-order residue at row {r}")
    linear = [x for x in row["scaledEntries"] if x["retained"] == j]
    quadratic = [x for x in row["scaledEntries"] if x["retained"] == aux]
    require(len(linear) == 1 and linear[0]["family"] == family and
            linear[0]["exponent"] == 1 and linear[0]["p"] == p,
            f"missing divisible linear exponent one at row {r}")
    require(len(quadratic) == 1 and quadratic[0]["exponent"] == 2,
            f"missing divisible quadratic exponent two at row {r}")
    raw = [x for x in row["rawEntries"] if x["retained"] == j]
    require(len(raw) == 1 and raw[0]["family"] == family and
            raw[0]["exponent"] == -1 and raw[0]["scaledExponent"] == 1,
            f"divisible linear raw exponent is not minus one at row {r}")
    return p


def block(column: int) -> str:
    start = column // 1000 * 1000
    stop = min(start + 1000, 92638)
    return f"R{start:05d}R{stop:05d}"


def cert_ref(column: int, declaration: str) -> str:
    name = (f"ordinaryPrime_{column:05d}_absNorm"
            if declaration == "ordinaryPrime_absNorm"
            else f"{declaration}_{column:05d}")
    return f"Elkies28.NonScalar.GeneratedColumns.Blocks.{block(column)}.{name}"


def is_root_cert(entry: dict[str, Any]) -> bool:
    return entry["family"] in ROOT_CERT_FAMILIES


def root_cert_ref(entry: dict[str, Any], declaration: str) -> str:
    family, column = entry["family"], entry["retained"]
    if family == "ordinary":
        return cert_ref(column, declaration)
    spec = LARGE48463_ROOT_CERTS[family]
    require(column == spec["column"], f"wrong large 48463 column at {column}")
    name = {"rootCert": spec["cert"], "ordinaryPrime": spec["ordinaryPrime"],
            "ordinaryPrime_absNorm": spec["ordinaryPrimeAbsNorm"]}[declaration]
    return f"Elkies28.NonScalar.Large48463RootCert.{name}"


def fin(column: int) -> str:
    return f"⟨{column}, by decide⟩"


def fmt_entries(entries: list[dict[str, Any]], exponent: str) -> str:
    if not entries:
        return "[]"
    return "[\n    " + ",\n    ".join(
        f"({fin(x['retained'])}, {li(x[exponent])})" for x in entries
    ) + "\n  ]"


def fmt_scaled_entries(row: dict[str, Any]) -> str:
    pre = f"row{row['row']:05d}"

    def coordinate(x: dict[str, Any]) -> str:
        j = x["retained"]
        return f"{pre}_ext_{j:05d}" if is_root_cert(x) else fin(j)

    entries = row["scaledEntries"]
    if not entries:
        return "[]"
    return "[\n    " + ",\n    ".join(
        f"({coordinate(x)}, {li(x['exponent'])})" for x in entries
    ) + "\n  ]"


def validate(plan: dict[str, Any], start: int, stop: int) -> None:
    require(plan["schema"] == "elkies28-non-scalar-source-plan-v1", "unsupported schema")
    require(0 <= start < stop <= 149155, "invalid row interval")
    require((plan["start"], plan["stop"]) == (start, stop), "wrong row interval")
    rows = list(range(start, stop))
    require(plan["rowNumbers"] == rows, "non-contiguous row numbers")
    require([r["row"] for r in plan["rows"]] == rows, "row ordering")
    computed_summary = {
        "maximumRawEntries": max(len(r["rawEntries"]) for r in plan["rows"]),
        "maximumScaledEntries": max(len(r["scaledEntries"]) for r in plan["rows"]),
        "ordinaryScaledEntryCount": sum(x["family"] == "ordinary"
                                        for r in plan["rows"] for x in r["scaledEntries"]),
        "rawEntryCount": sum(len(r["rawEntries"]) for r in plan["rows"]),
        "rowCount": len(rows),
        "scaledEntryCount": sum(len(r["scaledEntries"]) for r in plan["rows"]),
        "usedRetainedColumns": sorted({x["retained"] for r in plan["rows"]
                                       for x in r["rawEntries"]}),
    }
    require(plan["summary"] == computed_summary, "summary mismatch")
    c1, k = plan["constants"]["c1"], plan["constants"]["k"]
    generated_ordinary_used: set[int] = set()
    for row in plan["rows"]:
        a, b = row["a"], row["b"]
        require(b != 0 and a != 0, f"zero scalar row {row['row']}")
        require(b % 11 != 0, f"unsupported eleven divides b at row {row['row']}")
        divisible = divisible_certificate_prime(row)
        require(row["scaledLinear"] == a * c1 - b * k, f"scaledLinear row {row['row']}")
        raw = {x["retained"]: x for x in row["rawEntries"]}
        require(len(raw) == len(row["rawEntries"]), f"duplicate raw row {row['row']}")
        require(list(raw) == sorted(raw), f"unsorted raw row {row['row']}")
        for x in row["rawEntries"]:
            family = x["family"]
            require(family in RAW_ONLY_FAMILIES | ROOT_CERT_FAMILIES,
                    f"unsupported raw family {family} at row {row['row']}")
            require(x["c1Correction"] == BASE_DEN.get(x["retained"], 0),
                    f"raw denominator correction row {row['row']} retained {x['retained']}")
            require(x["scaledExponent"] == x["exponent"] + x["c1Correction"],
                    f"raw correction row {row['row']} retained {x['retained']}")
            if x["p"] == 48463 and family not in LARGE48463_ROOT_CERTS:
                raise RuntimeError(f"mislabeled 48463 family {family} at row {row['row']}")
            if family == "ordinary":
                require(x["p"] >= 29, f"small ordinary prime row {row['row']}")
                require(b % x["p"] != 0, f"ordinary p divides b at row {row['row']}")
            elif family in LARGE48463_ROOT_CERTS:
                spec = LARGE48463_ROOT_CERTS[family]
                require((x["original"], x["retained"], x["p"], x["root"],
                         x["ramificationIndex"], x["rootModel"]) ==
                        (spec["column"], spec["column"], spec["p"], spec["translatedRoot"],
                         spec["ramificationIndex"], "theta"),
                        f"wrong {family} source data at row {row['row']}")
                require(b % spec["p"] != 0, f"48463 divides b at row {row['row']}")
        scaled = {x["retained"]: x for x in row["scaledEntries"]}
        require(len(scaled) == len(row["scaledEntries"]), f"duplicate scaled row {row['row']}")
        require(list(scaled) == sorted(scaled), f"unsorted scaled row {row['row']}")
        for x in row["scaledEntries"]:
            family, retained, exponent = x["family"], x["retained"], x["exponent"]
            require(exponent > 0, f"nonpositive scaled entry row {row['row']}")
            if family in AUX_FAMILIES:
                require(x["kind"] == "auxiliary" and retained in (92638, 92639, 92640),
                        f"bad auxiliary row {row['row']}")
                require(exponent == BASE_DEN[retained], f"auxiliary exponent row {row['row']}")
                continue
            require(family in SMALL_FAMILIES | ROOT_CERT_FAMILIES | set(DIVISIBLE_LINEAR),
                    f"unsupported scaled family {family} at row {row['row']}")
            if x["p"] == 48463 and family not in LARGE48463_ROOT_CERTS:
                raise RuntimeError(f"mislabeled 48463 family {family} at row {row['row']}")
            if x["kind"] == "denominator":
                require(retained not in raw and not x["rawPresent"] and x["rawExponent"] == 0,
                        f"denominator/raw mismatch row {row['row']} retained {retained}")
                require(exponent == x["c1Correction"] == BASE_DEN[retained],
                        f"denominator exponent row {row['row']} retained {retained}")
            else:
                require(x["kind"] == "raw" and x["rawPresent"] and retained in raw,
                        f"scaled raw mismatch row {row['row']} retained {retained}")
                require(x["rawExponent"] == raw[retained]["exponent"],
                        f"raw exponent mismatch row {row['row']} retained {retained}")
                require(exponent == raw[retained]["scaledExponent"],
                        f"scaled exponent mismatch row {row['row']} retained {retained}")
                require(family == raw[retained]["family"],
                        f"family mismatch row {row['row']} retained {retained}")
            if is_root_cert(x):
                require(b % x["p"] != 0,
                        f"RootCert prime divides b at row {row['row']} retained {retained}")
                if family == "ordinary":
                    require(x["p"] >= 29,
                            f"unsupported ordinary local row {row['row']} retained {retained}")
                    generated_ordinary_used.add(retained)
                else:
                    spec = LARGE48463_ROOT_CERTS[family]
                    require(retained == spec["column"] and x["p"] == spec["p"],
                            f"wrong {family} local data at row {row['row']}")
            if family in DIVISIBLE_LINEAR:
                p, expected_j, _ = DIVISIBLE_LINEAR[family]
                require(divisible == p and retained == expected_j and exponent == 1 and
                        x["p"] == p and x["kind"] == "raw",
                        f"non-divisible or unsupported scaled {family} at row {row['row']}")
        # Derive support from the actual signed row and the common denominator.
        # A raw entry can cancel a baseline denominator contribution completely.
        expected_scaled = {
            j for j, x in raw.items()
            if x["exponent"] + BASE_DEN.get(j, 0) > 0
        } | {j for j, correction in BASE_DEN.items() if j not in raw and correction > 0}
        require(set(scaled) == expected_scaled, f"scaled coverage row {row['row']}")
    # Refuse a typo in a generated block before producing a large shard.
    for retained in sorted(generated_ordinary_used):
        path = ROOT / f"proof/NonScalar/GeneratedColumns/Blocks/{block(retained)}.lean"
        text = path.read_text()
        declarations = (
            f"noncomputable def rootCert_{retained:05d}",
            f"theorem ordinaryPrime_{retained:05d} :",
            f"theorem ordinaryPrime_{retained:05d}_absNorm",
        )
        for declaration in declarations:
            require(declaration in text, f"missing {declaration} in {path}")


def hensel_root(r0: int, depth: int) -> int:
    r, modulus = r0, 5
    require((r**3 + QA*r*r + QB*r + QC) % 5 == 0, "bad initial five root")
    require((3*r*r + 2*QA*r + QB) % 5 != 0, "non-simple five root")
    inverse = pow(3*r*r + 2*QA*r + QB, -1, 5)
    for _ in range(1, depth):
        r += (-(r**3 + QA*r*r + QB*r + QC) // modulus * inverse % 5) * modulus
        modulus *= 5
        require((r**3 + QA*r*r + QB*r + QC) % modulus == 0, "Hensel root failure")
    return r


def five_cert(a: int, b: int, r0: int, e: int) -> dict[str, int]:
    depth = max(1, e + 1)
    r = hensel_root(r0, depth)
    residue = BASIS_DEN * (a * 64023127168000 - b * 3436517841995946837496929249) - b * (
        BASIS_C + BASIS_B * r + r * r
    )
    pe, pe1 = 5**e, 5**(e + 1)
    d = (residue % pe1) // pe
    require(0 < d < 5 and (residue - pe*d) % pe1 == 0, "five residue certificate")
    return {"r": r, "quotient": (residue - pe*d) // pe1, "e": e, "d": d, "depth": depth}


def local_name(row: int, entry: dict[str, Any]) -> str:
    family = entry["family"]
    if family == "ordinary":
        return f"ordinary_{entry['retained']:05d}"
    return family


def render_divisible_arguments(row: dict[str, Any]) -> list[str]:
    """Discharge hb, hs, hx, the second-order residue, and exact norm digit."""
    pre = f"row{row['row']:05d}"
    return [
        f"  · norm_num [{pre}_b]",
        f"  · norm_num [{pre}_a, {pre}_b, K28Cubic.c1, K28Cubic.k]",
        f"  · exact {pre}_ne_zero",
        "  · norm_num [QuadraticScaledLocal.midResidue, QuadraticScaledLocal.midD,",
        "      QuadraticScaledLocal.midC0, QuadraticScaledLocal.midC1,",
        f"      {pre}_a, {pre}_b, K28Cubic.c1, K28Cubic.k]",
        f"  · rw [Ideal.absNorm_span_singleton, {pre}_norm_scaledRaw]",
        f"    norm_num [{pre}_scaledNorm]",
        f"  · rw [Ideal.absNorm_span_singleton, {pre}_norm_scaledRaw]",
        f"    norm_num [{pre}_scaledNorm]",
    ]


def render_local(row: dict[str, Any], entry: dict[str, Any]) -> list[str]:
    r, a, b = row["row"], row["a"], row["b"]
    pre = f"row{r:05d}"
    family, j, e = entry["family"], entry["retained"], entry["exponent"]
    name = local_name(r, entry)
    target_coordinate = f"{pre}_ext_{j:05d}" if is_root_cert(entry) else fin(j)
    target = (f"(ClassRowFinal.extendedPrime {target_coordinate}).asIdeal ^ {e} ∣\n"
              f"      Ideal.span {{scaledRaw {pre}_a {pre}_b}}")
    out = [f"/-- Actual {family} local certificate at retained {j}. -/",
           f"theorem {pre}_{name}_dvd : {target} := by"]
    if is_root_cert(entry):
        p = entry["p"]
        raw_root = (entry["root"] if family == "ordinary"
                    else LARGE48463_ROOT_CERTS[family]["rawRoot"])
        hprime = (f"by rw [ShardRowSupport.extendedPrime_eq_ordinaryPrime _ (by decide),\n"
                  f"      {root_cert_ref(entry, 'ordinaryPrime')}]")
        out += [
            f"  simp only [{pre}_ext_{j:05d}]",
            f"  apply ShardRowSupport.extendedPrime_pow_dvd_span_of_cert",
            f"    {pre}_a {pre}_b {fin(j)} {root_cert_ref(entry, 'rootCert')}"
            f" ({hprime}) {pre}_hab",
            f"  · change ¬ ({p} : ℤ) ∣ {pre}_b",
            f"    norm_num [{pre}_b]",
            f"  · change ({pre}_a : ZMod {p}) + ({pre}_b : ZMod {p}) * ({raw_root} : ZMod {p}) = 0",
            f"    norm_num [{pre}_a, {pre}_b]",
            "    decide +kernel",
            f"  · rw [{pre}_norm_scaledRaw]",
            f"    change {p} ^ {e} ∣ ({li(row['scaledNorm'])} : ℤ).natAbs",
            "    norm_num",
            f"  · rw [{pre}_norm_scaledRaw]",
            f"    change ¬ {p} ^ ({e} + 1) ∣ ({li(row['scaledNorm'])} : ℤ).natAbs",
            "    norm_num",
        ]
    elif family.startswith("three"):
        suffix, cert, prime = THREE_CERT[family]
        p, raw_root = entry["p"], {"threeFirst": 1, "threeSecond": 2, "threeThird": 0}[family]
        out += [
            f"  apply ShardRowSupport.extendedPrime_pow_dvd_span_of_cert",
            f"    {pre}_a {pre}_b {fin(j)} Special23Local.{cert} (by",
            "      rw [ShardRowSupport.extendedPrime_eq_ordinaryPrime _ (by decide),",
            f"        GeneratedLookup.SpecialRows.ordinaryPrime_{j:05d},",
            f"        ← Special23Local.{prime}]) {pre}_hab",
            f"  · change ¬ ({p} : ℤ) ∣ {pre}_b",
            f"    norm_num [{pre}_b]",
            f"  · change ({pre}_a : ZMod {p}) + ({pre}_b : ZMod {p}) * ({raw_root} : ZMod {p}) = 0",
            f"    norm_num [{pre}_a, {pre}_b]",
            "    decide +kernel",
            f"  · rw [{pre}_norm_scaledRaw]",
            f"    change {p} ^ {e} ∣ ({li(row['scaledNorm'])} : ℤ).natAbs",
            "    norm_num",
            f"  · rw [{pre}_norm_scaledRaw]",
            f"    change ¬ {p} ^ ({e} + 1) ∣ ({li(row['scaledNorm'])} : ℤ).natAbs",
            "    norm_num",
        ]
    elif family == "twoFirst":
        shift = e - 20
        require(shift >= 0, f"negative shifted dyadic exponent row {r}")
        out += [
            f"  apply ShardRowSupport.twoFirst_pow_dvd_span {pre}_a {pre}_b {pre}_hab",
            f"    {pre}_dyadicCertificate {shift}",
            f"  · rw [Ideal.absNorm_span_singleton, {pre}_norm_scaledRaw]",
            f"    norm_num [{pre}_scaledNorm, {pre}_dyadicCertificate]",
            f"  · rw [Ideal.absNorm_span_singleton, {pre}_norm_scaledRaw]",
            f"    norm_num [{pre}_scaledNorm, {pre}_dyadicCertificate]",
        ]
    elif family == "twoSecond":
        out += [
            f"  simpa only [{pre}_dyadicCertificate] using",
            f"    ShardRowSupport.twoSecond_pow_dvd_span {pre}_a {pre}_b {pre}_dyadicCertificate",
        ]
    elif family in FIVE_API:
        api, root = FIVE_API[family]
        cert = five_cert(a, b, root, e)
        # Replace the preliminary theorem with the certificate definitions first.
        out = [
            f"def {pre}_{name}_cert : FiveLocal.EtaLocalCertificate where",
            f"  r := {li(cert['r'])}", f"  quotient := {li(cert['quotient'])}",
            f"  e := {e}", f"  d := {cert['d']}", f"  depth := {cert['depth']}", "",
            f"theorem {pre}_{name}_cert_valid :",
            f"    {pre}_{name}_cert.ValidAt {root} {pre}_a {pre}_b := by",
            "  decide +kernel", "",
            f"theorem {pre}_{name}_dvd : {target} := by",
            f"  simpa only [{pre}_{name}_cert] using",
            f"    FiveAllLocal.{api}_pow_dvd_span_of_valid {pre}_a {pre}_b",
            f"      {pre}_{name}_cert {pre}_{name}_cert_valid",
        ]
    elif family in ("seventeenRamified", "nineteenRamified"):
        p, simple, api = ((17, 4, "seventeenRamified") if family == "seventeenRamified"
                          else (19, 18, "nineteenRamified"))
        out = [
            f"def {pre}_{name}_cert : RamifiedScaledLocal.RamifiedNormCertificate where",
            f"  e := {e}", "",
            f"theorem {pre}_{name}_cert_valid :",
            f"    {pre}_{name}_cert.ValidAt {p} {pre}_a {pre}_b {simple} := by",
            "  decide +kernel", "",
            f"theorem {pre}_{name}_dvd : {target} := by",
            f"  simpa only [{pre}_{name}_cert] using",
            f"    ShardRowSupport.{api}_pow_dvd_span {pre}_a {pre}_b",
            f"      {pre}_{name}_cert {pre}_{name}_cert_valid",
        ]
    elif family in DIVISIBLE_LINEAR:
        short = "seven" if family == "sevenLinear" else "thirteen"
        require(b % (7 if short == "seven" else 13) == 0,
                f"scaled {family} without p divides b at row {r}")
        out += [
            f"  apply DivisibleShardSupport.{short}Linear_pow_dvd_span_of_divisible",
            f"    {pre}_a {pre}_b",
        ] + render_divisible_arguments(row)
    elif family in AUX_FAMILIES:
        short = {"quadraticSeven": "seven", "quadraticEleven": "eleven",
                 "quadraticThirteen": "thirteen"}[family]
        p = {"seven": 7, "eleven": 11, "thirteen": 13}[short]
        if short in ("seven", "thirteen") and b % p == 0:
            wrapper = f"{short}Quadratic_sq_dvd_span_of_divisible"
            out += [
                f"  apply DivisibleShardSupport.{wrapper} {pre}_a {pre}_b",
            ] + render_divisible_arguments(row)
        else:
            power = {"seven": "sq", "eleven": "", "thirteen": "sq"}[short]
            wrapper = (f"{short}_quadratic_{power + '_' if power else ''}dvd_span")
            aux = {"seven": "92638", "eleven": "92639", "thirteen": "92640"}[short]
            linear = {"seven": "Seven", "eleven": "Eleven", "thirteen": "Thirteen"}[short]
            out += [
                f"  rw [ClassRowFinal.extendedPrime_aux_{aux}]",
                f"  apply QuadraticScaledLocal.{wrapper}",
                f"  · norm_num [QuadraticScaledLocal.{linear}LinearCertificate,",
                "      QuadraticScaledLocal.midResidue, QuadraticScaledLocal.midD,",
                f"      QuadraticScaledLocal.midC0, QuadraticScaledLocal.midC1, {pre}_a, {pre}_b,",
                "      K28Cubic.c1, K28Cubic.k]",
                f"  · exact {pre}_ne_zero",
                f"  · rw [QuadraticScaledLocal.absNorm_span_scaledRaw, {pre}_norm_scaledRaw]",
                f"    norm_num [{pre}_scaledNorm]",
            ]
    else:
        raise RuntimeError(f"no local renderer for {family}")
    return out + [""]


def render_row(row: dict[str, Any], shard: str, plan_sha: str, generator_sha: str) -> str:
    r, a, b = row["row"], row["a"], row["b"]
    pre = f"row{r:05d}"
    # Both large certificate families explicitly share the ordinary RootCert path.
    root_cert_entries = [x for x in row["scaledEntries"] if is_root_cert(x)]
    blocks = sorted({block(x["retained"]) for x in root_cert_entries
                     if x["family"] == "ordinary"})
    c1, k = 64023127168000, 3436517841995946837496929249
    s = a * c1 - b * k
    dyadic_e = min(vp(s, 2), vp(b, 2))
    dyadic_s0, dyadic_b0 = s // 2**dyadic_e, b // 2**dyadic_e
    support_imports = ["import NonScalar.ShardRowSupport"]
    if any(x["family"] in LARGE48463_ROOT_CERTS for x in root_cert_entries):
        support_imports.append("import NonScalar.Large48463RootCert")
    if divisible_certificate_prime(row) is not None:
        support_imports.append("import NonScalar.DivisibleShardSupport")
    support_imports.append("import NonScalar.ClassRowBridge")
    out = [
        "-- Generated by scripts/non-scalar/generate_shard_rows.py; do not edit.",
        f"-- source-plan-sha256 {plan_sha}", f"-- generator-sha256 {generator_sha}",
    ] + support_imports + [f"import NonScalar.GeneratedColumns.Blocks.{x}" for x in blocks] + [
        "", f"namespace Elkies28.NonScalar.GeneratedShards.{shard}.Row{r:05d}", "",
        "open Polynomial NumberField IsDedekindDomain",
        "open Elkies28 Elkies28.K28RowSixteen Elkies28.K28CompactRoot",
        "open Elkies28.NonScalar Elkies28.NonScalar.ClassRowFinal",
        "open Elkies28.NonScalar.PrimeBridge", "", "noncomputable section", "",
        "set_option maxRecDepth 1000000", "",
        f"def {pre}_a : ℤ := {li(a)}", f"def {pre}_b : ℤ := {li(b)}",
        *[f"def {pre}_ext_{x['retained']:05d} : Fin 92641 := {fin(x['retained'])}"
          for x in root_cert_entries],
        f"def {pre}_scaledNorm : ℤ := {li(row['scaledNorm'])}", "",
        f"theorem {pre}_hab : {pre}_a ≠ 0 ∨ {pre}_b ≠ 0 := by",
        f"  norm_num [{pre}_a, {pre}_b]", "",
        f"theorem {pre}_scaledLinear :",
        f"    {pre}_a * K28Cubic.c1 - {pre}_b * K28Cubic.k = {li(s)} := by",
        f"  norm_num [{pre}_a, {pre}_b, K28Cubic.c1, K28Cubic.k]", "",
        f"theorem {pre}_norm_scaledRaw : Algebra.norm ℤ (scaledRaw {pre}_a {pre}_b) =",
        f"      {pre}_scaledNorm := by",
        "  rw [RawArithmetic.norm_scaledRaw]",
        f"  norm_num [RawArithmetic.rawLinearNorm, {pre}_a, {pre}_b, {pre}_scaledNorm,",
        "    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]", "",
        f"theorem {pre}_ne_zero : scaledRaw {pre}_a {pre}_b ≠ 0 := by",
        "  apply QuadraticScaledLocal.scaledRaw_ne_zero_of_norm_ne_zero",
        f"  rw [{pre}_norm_scaledRaw]", f"  norm_num [{pre}_scaledNorm]", "",
        f"def {pre}_signed : List (Fin 92638 × ℤ) := {fmt_entries(row['rawEntries'], 'exponent')}", "",
        f"def {pre}_raw : List (Fin 92641 × ℤ) := {fmt_entries(row['rawEntries'], 'exponent')}", "",
        f"def {pre}_den : List (Fin 92641 × ℕ) := ShardRowSupport.shardDenominatorList", "",
        f"def {pre}_scaled : List (Fin 92641 × ℕ) := {fmt_scaled_entries(row)}", "",
        f"theorem {pre}_decode :",
        f"    Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode {r}) =",
        f"      Elkies28.NonScalar.ClassRowBridge.encodeSignedRow {pre}_signed := by",
        "  decide +kernel", "",
        f"theorem {pre}_nodup : ({pre}_signed.map Prod.fst).Nodup := by decide +kernel", "",
        f"theorem {pre}_A_row : FullData.A.row ⟨{r}, by decide⟩ =",
        f"      K28NonScalar.sparseRow {pre}_signed := by",
        f"  apply ClassRowBridge.A_row_eq_sparseRow_of_encode_decode (i := ⟨{r}, by decide⟩) {pre}_signed",
        f"  · simpa only [FullData.rowCode] using {pre}_decode",
        f"  · exact {pre}_nodup", "",
        f"theorem {pre}_raw_matches : {pre}_raw =",
        f"      {pre}_signed.map fun p => (Fin.castAdd 3 p.1, p.2) := by decide +kernel", "",
        f"theorem {pre}_merge : K28NonScalar.addPows {pre}_raw",
        f"      ({pre}_den.map fun p => (p.1, (p.2 : ℤ))) =",
        f"        {pre}_scaled.map fun p => (p.1, (p.2 : ℤ)) := by decide +kernel", "",
        f"theorem {pre}_scaled_sorted : {pre}_scaled.Pairwise fun x y => x.1 < y.1 := by",
        "  decide +kernel", "",
        f"def {pre}_ordinaryPositions : List (Fin 92638) := [",
        "    " + ", ".join(fin(x["retained"]) for x in root_cert_entries) + "]", "",
        f"def {pre}_ordinaryCertificates : List RootCert := [",
        "    " + ",\n    ".join(root_cert_ref(x, "rootCert") for x in root_cert_entries) + "]", "",
        f"theorem {pre}_ordinary_map :",
        f"    {pre}_ordinaryPositions.map K28OrdinaryPresentation.ordinaryPrime =",
        f"      {pre}_ordinaryCertificates.map primeOfCert := by",
        f"  simp only [{pre}_ordinaryPositions, {pre}_ordinaryCertificates,",
        "    List.map_cons, List.map_nil]",
    ]
    if root_cert_entries:
        out += ["  rw [" + ",\n    ".join(root_cert_ref(x, "ordinaryPrime") for x in root_cert_entries) + "]"]
    else:
        out += ["  rfl"]
    out += [
        "", f"theorem {pre}_ordinaryKeys_pairwise :",
        f"    {pre}_ordinaryCertificates.Pairwise fun c d =>",
        "      ShardRowSupport.rootKey c ≠ ShardRowSupport.rootKey d := by decide +kernel", "",
        f"def {pre}_dyadicCertificate : Special23Local.DyadicCertificate {pre}_a {pre}_b where",
        f"  e := {dyadic_e}", f"  s0 := {li(dyadic_s0)}", f"  b0 := {li(dyadic_b0)}",
        f"  hs := by norm_num [{pre}_a, {pre}_b, K28Cubic.c1, K28Cubic.k]",
        f"  hb := by norm_num [{pre}_b]", "  hsodd := by norm_num", "",
    ]
    for entry in row["scaledEntries"]:
        out += render_local(row, entry)
    out += [
        f"theorem {pre}_scaled_pairwise : {pre}_scaled.Pairwise fun a b =>",
        "    ClassRowFinal.extendedPrime a.1 ≠ ClassRowFinal.extendedPrime b.1 := by",
        f"  apply ShardRowSupport.pairwise_extendedPrime_of_sorted {pre}_scaled",
        f"    {pre}_ordinaryPositions {pre}_ordinaryCertificates",
        f"  · exact {pre}_scaled_sorted", "  · decide +kernel", "  · decide +kernel",
        f"  · exact {pre}_ordinary_map", f"  · exact {pre}_ordinaryKeys_pairwise",
        "  · decide +kernel", "",
        f"theorem {pre}_scaled_dvd : ∀ p ∈ {pre}_scaled,",
        "    (ClassRowFinal.extendedPrime p.1).asIdeal ^ p.2 ∣",
        f"      Ideal.span {{scaledRaw {pre}_a {pre}_b}} := by",
        "  apply (List.forall_iff_forall_mem",
        "    (p := fun q : Fin 92641 × Nat =>",
        "      (ClassRowFinal.extendedPrime q.1).asIdeal ^ q.2 ∣",
        f"        Ideal.span {{scaledRaw {pre}_a {pre}_b}})).mp",
        f"  simp only [{pre}_scaled, List.Forall]",
    ]
    certificates = [f"{pre}_{local_name(r, x)}_dvd" for x in row["scaledEntries"]]
    if certificates:
        out += ["  exact ⟨"]
        out += [f"    {certificate}," for certificate in certificates[:-1]]
        out += [f"    {certificates[-1]}", "  ⟩"]
    else:
        out += ["  trivial"]
    out += ["", f"theorem {pre}_scaled_absNorm :",
            f"    (K28NonScalar.integralPrimePowerProduct ClassRowFinal.extendedPrime {pre}_scaled).absNorm =",
            f"      (Algebra.norm ℤ (scaledRaw {pre}_a {pre}_b)).natAbs := by"]
    for entry in row["scaledEntries"]:
        j, p, family = entry["retained"], entry["p"], entry["family"]
        name = f"hnorm_{j:05d}"
        out += [f"  have {name} :",
                f"      (ClassRowFinal.extendedPrime ({fin(j)} : Fin 92641)).asIdeal.absNorm = {p if j < 15 else (p*p if j >= 92638 else p)} := by"]
        if j < 15:
            out += [f"    rw [ShardRowSupport.extendedPrime_absNorm_of_small (i := {fin(j)}) (by decide)]",
                    "    decide +kernel"]
        elif j >= 92638:
            out += [f"    exact ShardRowSupport.extendedPrime_absNorm_{j}"]
        else:
            require(is_root_cert(entry), f"missing RootCert norm API for {family}")
            out += ["    rw [ShardRowSupport.extendedPrime_eq_ordinaryPrime _ (by decide)]",
                    f"    exact {root_cert_ref(entry, 'ordinaryPrime_absNorm')}"]
    out += [
        f"  rw [ShardRowSupport.absNorm_integralPrimePowerProduct, {pre}_norm_scaledRaw]",
        f"  simp only [{pre}_scaled, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]",
    ]
    if root_cert_entries:
        out += ["  simp only [" + ", ".join(
            f"{pre}_ext_{x['retained']:05d}" for x in root_cert_entries) + "]"]
    out += [
        "  rw [" + ", ".join(f"hnorm_{x['retained']:05d}" for x in row["scaledEntries"]) + "]",
        f"  norm_num [{pre}_scaledNorm]", "",
        f"def {pre}_certificate : RowScaledCertificate ClassRowFinal.extendedPrime (Fin.castAdd 3) id :=",
        "  ShardRowSupport.mkExtendedRowCertificate",
        f"    (index := ⟨{r}, by decide⟩) (entries := {pre}_signed) (raw := {pre}_raw)",
        f"    (denominator := {pre}_den) (scaled := {pre}_scaled) (a := {pre}_a) (b := {pre}_b)",
        f"    (hA := {pre}_A_row) (hraw := {pre}_raw_matches) (hmerge := {pre}_merge)",
        f"    (hden := by simpa only [{pre}_den] using ShardRowSupport.shardDenominator_factorization)",
        f"    (hscaled := {pre}_scaled_pairwise) (hlocal := {pre}_scaled_dvd)",
        f"    (hnorm := {pre}_scaled_absNorm)", "",
        f"theorem {pre}_scaledFactorization :",
        f"    K28NonScalar.integralPrimePowerProduct ClassRowFinal.extendedPrime {pre}_scaled =",
        f"      Ideal.span {{scaledRaw {pre}_a {pre}_b}} := {pre}_certificate.scaledFactorization", "",
        f"theorem {pre}_index_eq : {pre}_certificate.index = ⟨{r}, by decide⟩ := rfl", "",
        f"theorem {pre}_ordinaryPi :",
        f"    K28OrdinaryPresentation.ordinaryPi (FullData.A.row ⟨{r}, by decide⟩) = 0 := by",
        f"  rw [← {pre}_index_eq]", f"  exact {pre}_certificate.ordinaryPi", "",
        f"#print axioms {pre}_ordinaryPi", "", "end", "",
    ]
    return "\n".join(out)


def render_interval(plan: dict[str, Any], shard: str, plan_sha: str, generator_sha: str) -> str:
    start, stop = plan["start"], plan["stop"]
    rows = plan["rowNumbers"]
    out = [
        "-- Generated by scripts/non-scalar/generate_shard_rows.py; do not edit.",
        f"-- source-plan-sha256 {plan_sha}", f"-- generator-sha256 {generator_sha}",
        "import NonScalar.OrdinaryPiOn",
    ] + [f"import NonScalar.GeneratedShards.{shard}.Row{r:05d}" for r in rows] + [
        "", f"namespace Elkies28.NonScalar.GeneratedShards.{shard}", "",
        "open Elkies28.NonScalar", "",
    ]
    for r in rows:
        out += [
            f"theorem row{r:05d}_ordinaryPiOn : OrdinaryPiOn {r} {r + 1} :=",
            f"  ordinaryPiOn_singleton ⟨{r}, by decide⟩ Row{r:05d}.row{r:05d}_ordinaryPi", "",
        ]
    out += [f"/-- The {len(rows)} authenticated relations, assembled as a balanced binary tree. -/",
            f"theorem ordinaryPiOn_{start}_{stop} : OrdinaryPiOn {start} {stop} := by"]
    intervals = [(r, r + 1, f"row{r:05d}_ordinaryPiOn") for r in rows]
    while len(intervals) > 1:
        next_intervals = []
        for k in range(0, len(intervals), 2):
            if k + 1 == len(intervals):
                next_intervals.append(intervals[k])
                continue
            left, right = intervals[k], intervals[k + 1]
            require(left[1] == right[0], "non-adjacent interval assembly")
            name = f"h{left[0]}_{right[1]}"
            out += [f"  have {name} : OrdinaryPiOn {left[0]} {right[1]} :=",
                    f"    ordinaryPiOn_concat {left[2]} {right[2]}"]
            next_intervals.append((left[0], right[1], name))
        intervals = next_intervals
    out += [f"  exact {intervals[0][2]}", "",
            f"#print axioms ordinaryPiOn_{start}_{stop}", "",
            f"end Elkies28.NonScalar.GeneratedShards.{shard}", ""]
    return "\n".join(out)


def display_path(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--start", type=int, default=DEFAULT_START, help="first row (inclusive)")
    parser.add_argument("--stop", type=int, default=DEFAULT_STOP, help="last row (exclusive)")
    parser.add_argument("--plan", type=Path, help="source-plan.json; default follows START-STOP")
    parser.add_argument("--out", type=Path, help="generated shard directory; default follows START-STOP")
    parser.add_argument("--check", action="store_true", help="verify exact generated bytes; never write")
    args = parser.parse_args()
    require(0 <= args.start < args.stop <= 149155, "invalid row interval")
    shard = f"R{args.start:06d}R{args.stop:06d}"
    plan_path = (args.plan or ROOT /
                 f".scratch/non-scalar-shards/{args.start:06d}-{args.stop:06d}/source-plan.json")
    out_dir = args.out or ROOT / f"proof/NonScalar/GeneratedShards/{shard}"
    plan_sha = sha256(plan_path)
    generator_sha = sha256(Path(__file__).resolve())
    plan = json.loads(plan_path.read_text())
    validate(plan, args.start, args.stop)
    files = {out_dir / f"Row{row['row']:05d}.lean":
             render_row(row, shard, plan_sha, generator_sha) for row in plan["rows"]}
    files[out_dir / "Interval.lean"] = render_interval(plan, shard, plan_sha, generator_sha)
    if args.check:
        failures = []
        for path, expected in files.items():
            if not path.exists():
                failures.append(f"missing {display_path(path)}")
            elif path.read_text() != expected:
                failures.append(f"byte mismatch {display_path(path)}")
        expected_names = {p.relative_to(out_dir) for p in files}
        if out_dir.exists():
            for path in out_dir.rglob("*"):
                if path.is_file() and path.relative_to(out_dir) not in expected_names:
                    failures.append(f"unexpected generated file {display_path(path)}")
        if failures:
            print("\n".join(failures), file=sys.stderr)
            return 1
        print(f"OK: {len(files)} files match exactly; plan {plan_sha}; generator {generator_sha}")
        return 0
    out_dir.mkdir(parents=True, exist_ok=True)
    for path, content in files.items():
        path.write_text(content)
    print(f"generated {len(files)} files under {display_path(out_dir)}")
    print(f"source-plan-sha256 {plan_sha}")
    print(f"generator-sha256 {generator_sha}")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except RuntimeError as error:
        print(f"error: {error}", file=sys.stderr)
        raise SystemExit(2)
