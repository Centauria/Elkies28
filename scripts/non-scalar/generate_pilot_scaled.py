#!/usr/bin/env python3
"""Independent exact scalar normalization data for genuine RelationInteger rows [0,20).

Every source coordinate is reconstructed from the pinned CSR and matrix export.  This
script deliberately does not emit ideal factorization assertions.  It emits exact
integer/rational arithmetic, signed-list merging, and genuine finite FiveLocal proofs.
Remaining special-place membership/exactness obligations are Prop interfaces, not axioms.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
INPUT = Path(".scratch/non-scalar-pilot/input")
PILOT_MANIFEST = Path("proof/NonScalar/GeneratedLookup/Pilot000020.manifest.json")
SPECIAL_MANIFEST = Path("proof/NonScalar/GeneratedLookup/SpecialRows.manifest.json")
OUTPUT = Path("proof/NonScalar/GeneratedPilotScaled.lean")
MANIFEST = Path("proof/NonScalar/GeneratedPilotScaled.manifest.json")
CHUNKS = Path("proof/NonScalar/GeneratedPilotScaled")
NROWS, NCOLS, NKEEP, NONSCALAR = 149155, 92945, 92638, 133640
NEXT = 92641
B_VALUES = [3,5,5,2,5,5,1,2,3,2,4,2,1,4,1,1,1,4,1,5]
C1 = 64023127168000
K = 3436517841995946837496929249
A = -35676022072134269484503481261046298223875964999429256003
C = -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
C2 = 10309553525987840512490787747
C3 = -3858878002265332645698861066081585182608
C4 = -69043295714402138353376748510210837676894689434302674
EXPECTED_SHA256 = {
    "Columns.txt": "e3579c2ac6db3a8a5259958df7ce59e01fb4b805182a79aa69175a52033e32eb",
    "RelationInput.txt": "a7b522a226bfed89bc7838319e67659ed98627b79948dae868b5e5c432072145",
    "RelationInteger.csr": "c01b1a3931033323b9679b7893641e5406df6b74b1a7ea80d908ee76a1a596a1",
}
# Denominator coordinates, identical to Row16Denominator's numerical data but kept
# light: this module needs neither Row16Sparse nor any row16 local-ideal proof.
BASE_DEN = [(0,20),(1,10),(5,3),(6,3),(7,3),(8,2),(9,1),(10,2),
            (11,4),(12,2),(13,1),(14,2),(92638,2),(92639,1),(92640,2)]
SPECIAL = {
    0:(2,1,20), 1:(2,1,10), 2:(3,1,0), 3:(3,1,0), 4:(3,1,0),
    5:(5,1,3), 6:(5,1,3), 7:(5,1,3), 8:(7,1,2), 9:(11,1,1),
    10:(13,1,2), 11:(17,1,4), 12:(17,1,2), 13:(19,1,1), 14:(19,1,2),
    92638:(7,2,2), 92639:(11,2,1), 92640:(13,2,2),
}
# q for eta^3+qA*eta^2+qB*eta+qC, used to derive fresh finite Hensel roots.
QA = -570816353154148311752055700176740771582015439990868096
QB = 81457827257050340823648163002183585044968135644715574706564256742235880623668737312059630600442312844182996
QC = -3420404718387725243061769134355617439556252464513002948584026395636607090996257310172315136733847650047840826876392573527552602187744072544347496466495626891216
BASIS_DEN = 5230988218979450344035818867738487706759578760811828636017440945759885024494436
BASIS_C = -10461976437958900688071637735476975413519157521623657272034881891519770048988872
BASIS_B = -285408176577074155876027850088370385791007719995434048
SPECIAL_ORDER = [0,1,2,3,4,5,6,7,8,92638,9,92639,10,92640,11,12,13,14]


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
    while d*d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def load_columns() -> list[tuple[int,int|None]]:
    ans=[]
    for j,line in enumerate((ROOT/INPUT/"Columns.txt").read_text("ascii").splitlines()):
        at, ps, label=line.split()
        require(int(at)==j and prime(int(ps)) and (C1 % int(ps)!=0 or label.startswith("j")),
                f"bad column line {j}")
        p=int(ps)
        if label.startswith("r"):
            require(label[1:].isdigit() and C1%p!=0, f"bad ordinary column {j}")
            r=int(label[1:])
            require(0<=r<p, f"bad root {j}")
        else:
            require(label in ("j1","j2","j3"), f"bad special column {j}")
            r=None
        ans.append((p,r))
    require(len(ans)==NCOLS, "Columns count")
    require(sum(r is not None for _,r in ans)==92928, "ordinary count")
    return ans


def audit_datums(columns: list[tuple[int,int|None]]) -> dict[int,dict[str,Any]]:
    pattern=re.compile(r"(?m)^def datum(\d{3}) : Datum :=\s*\n\s*⟨(\d+), (\d+), (\d+), (\d+),")
    data={}
    paths=sorted(ROOT.glob("proof/roots/K28[QRZ]*.lean"))
    for path in paths:
        for m in pattern.finditer(path.read_text("utf-8")):
            suffix,original,p,r,t=map(int,m.groups())
            require(original not in data and columns[original][1] is not None, f"bad Datum original {original}")
            require(columns[original]==(p,r) and (-C1*r-K)%p==t%p, f"Datum mismatch {original}")
            require((t*t*t+A*t+C)%p==0, f"Datum root mismatch {original}")
            data[original]={"module":path.stem,"name":f"datum{suffix:03d}","rational_prime":p,
                            "raw_root":r,"translated_root":t,"raw_column":original}
    require(len(data)==92928, f"Datum count {len(data)}")
    return data


def audit_sources() -> tuple[Any,...]:
    hashes={name:sha256(ROOT/INPUT/name) for name in EXPECTED_SHA256}
    require(hashes==EXPECTED_SHA256, f"input hashes {hashes}")
    columns=load_columns()
    data=audit_datums(columns)
    raw={}
    with (ROOT/INPUT/"RelationInput.txt").open(encoding="ascii") as h:
        for row,line in enumerate(h):
            vals=json.loads(line)
            require(type(vals) is list and len(vals)==4 and all(type(z) is int for z in vals), f"RelationInput {row}")
            a,b,n,d=vals
            require(d>0 and ((b>0) if row<NONSCALAR else b==0), f"coefficient row {row}")
            if row<20:
                require(b==B_VALUES[row], f"actual b row {row} is {b}")
                raw[row]=vals
    require(row==NROWS-1 and len(raw)==20, "RelationInput full row count")
    support=bytearray(NCOLS)
    signed={}
    with (ROOT/INPUT/"RelationInteger.csr").open(encoding="ascii") as h:
        require(h.readline().split()==["#","rows",str(NROWS),"columns",str(NCOLS)], "CSR header")
        for row in range(NROWS):
            line=h.readline()
            require(line!="", f"CSR premature EOF {row}")
            prev=-1
            for cell in line.split():
                cs,es=cell.split(":")
                col,e=int(cs),int(es)
                require(prev<col<NCOLS and e!=0, f"CSR cell {row}:{cell}")
                support[col]=1
                if row<20:
                    signed[row,col]=e
                prev=col
        require(h.read(1)=="", "extra CSR rows")
    keep=[j for j,x in enumerate(support) if x]
    require(len(keep)==NKEEP, f"keep count {len(keep)}")
    inverse={original:j for j,original in enumerate(keep)}
    pilot=json.loads((ROOT/PILOT_MANIFEST).read_text("utf-8"))
    special=json.loads((ROOT/SPECIAL_MANIFEST).read_text("utf-8"))
    require(pilot["schema"]=="elkies28-independent-pilot-lookup-v1" and len(pilot["entries"])==434,
            "pilot manifest count/schema")
    require({(e["row"],e["original"]) for e in pilot["entries"]}==set(signed), "lookup source coordinates")
    for e in pilot["entries"]:
        key=(e["row"],e["original"])
        require(e["retained"]==inverse[e["original"]] and e["exponent"]==signed[key], f"lookup exponent {key}")
        p,r=columns[e["original"]]
        require(e["column"]["rational_prime"]==p and e["column"]["raw_root"]==r, f"lookup column {key}")
        if r is not None:
            require(e["datum"]==data[e["original"]], f"lookup Datum {key}")
    se={e["original"]:e for e in special["entries"]}
    require(set(se)==set(range(15)), "special source coverage")
    for original,e in se.items():
        require(e["retained"]==original and e["column"]["raw_root"] is None, f"special mapping {original}")
        require(e["column"]["rational_prime"]==columns[original][0], f"special prime {original}")
    hashes[str(PILOT_MANIFEST)]=sha256(ROOT/PILOT_MANIFEST)
    hashes[str(SPECIAL_MANIFEST)]=sha256(ROOT/SPECIAL_MANIFEST)
    return columns,data,raw,signed,inverse,hashes


def special_counts(s: int, b: int, raw_special: dict[int,int]) -> dict[int,int]:
    """Compute all local exponents directly, rather than infer them from source rows."""
    c={}
    for j,(p,_,de) in SPECIAL.items():
        if p==5:
            continue
        # The raw special coordinate is taken only after exact packed-source/CSR
        # reconciliation; an absent coordinate is zero, never an omitted-column claim.
        c[j]=raw_special.get(j,0)+de
    # The RelationInput scalar normalization has denominator c1, not c1^b.
    # At p5 the shifted vFour/vThree rows are exactly the genuine CSR signed
    # coordinates plus the fixed denominator 3; FiveLocal independently checks
    # the resulting exact order via a fresh finite Hensel root below.
    c[7],c[6],c[5]=(raw_special.get(j,0)+3 for j in (7,6,5))
    for j in (92638,92639,92640):
        c[j]=SPECIAL[j][2]  # raw quadratic coordinates are identically zero in this family.
    return c


def build() -> tuple[list[dict[str,Any]],dict[str,str]]:
    columns,data,raw,signed,inverse,hashes=audit_sources()
    require({e[0] for e in BASE_DEN}<=set(SPECIAL) and
            [(j,de) for j,(_,_,de) in sorted(SPECIAL.items()) if de]==BASE_DEN, "denominator ledger")
    rows=[]
    for row in range(20):
        a,b,n,d=raw[row]
        s=a*C1-b*K
        N=s**3+A*s*b**2+C*b**3
        rawpoly=C1*a**3-C2*a*a*b+C3*a*b*b-C4*b**3
        require(N==C1**2*rawpoly and N*d==n*C1**3 and N!=0, f"norm source row {row}")
        # Every source entry, including negatives, is independently represented.
        sr=sorted((inverse[orig],e,orig,columns[orig]) for (r,orig),e in signed.items() if r==row)
        require(len(sr)==sum(1 for r,_ in signed if r==row), f"source completeness {row}")
        local=special_counts(s,b,{j:e for j,e,_,_ in sr})
        ordinary={j:e for j,e,orig,(p,r) in sr if r is not None}
        for j,e,orig,(p,r) in sr:
            if r is not None:
                require(e>0 and (a+b*r)%p==0 and vp(N,p)==e, f"ordinary valuation row {row} col {orig}")
                require(data[orig]["raw_root"]==r, f"Datum row {row}")
            else:
                require(j in SPECIAL and e==local[j]-SPECIAL[j][2], f"special raw exponent row {row} col {orig}")
        scaled=dict(ordinary)
        scaled.update({j:e for j,e in local.items() if e>0})
        require(all(e>0 for e in scaled.values()), f"nonpositive scaled row {row}")
        # Merge independently, without deriving the canonical list from the intended result.
        merged=Counter({j:e for j,e,_,_ in sr})
        for j,de in BASE_DEN:
            merged[j]+=de
        merged={j:e for j,e in merged.items() if e}
        require(merged==scaled, f"merged exponents row {row}: "+str({j:(merged.get(j),scaled.get(j)) for j in sorted(set(merged)|set(scaled)) if merged.get(j)!=scaled.get(j)}))
        # Exact rational factorization of |n/d| (negative signed entries retained).
        rawprod=Fraction(1)
        for j,e,orig,(p,r) in sr:
            rawprod*=Fraction(p)**e
        require(rawprod==abs(Fraction(n,d)), f"raw norm factorization row {row}: {rawprod} != {abs(Fraction(n,d))}")
        normprod=1
        factors=[]
        for j,e in sorted(scaled.items()):
            if j in SPECIAL:
                p,f,_=SPECIAL[j]
            else:
                p,f=0,1
                # The source lookup ties every ordinary coordinate to its original.
                # The source lookup ties every retained ordinary coordinate to one unique original.
                hits=[(orig,p) for jj,_,orig,(p,r) in sr if jj==j]
                require(len(hits)==1, f"ordinary lookup missing row {row} retained {j}")
                orig,p=hits[0]
            normprod*=p**(f*e)
            factors.append((p**f,e,j))
        require(normprod==abs(N), f"scaled norm factorization row {row}: {normprod} != {abs(N)}")
        rows.append({"row":row,"a":a,"b":b,"n":n,"d":d,"s":s,"N":N,
                     "source":sr,"scaled":scaled,"factors":factors,"rawprod":str(rawprod),
                     "ordinary":[dict(data[orig],original=orig,retained=j,exponent=e) for j,e,orig,(p,r) in sr if r is not None]})
    require(vp(rows[16]["N"],5)==6 and next(e for j,e,_,_ in rows[16]["source"] if j==6)==-3, "row16 p5 total six correction")
    require(next(e for j,e,orig,_ in rows[8]["source"] if orig==16)==2, "row8 original16 exponent2")
    require(sum(len(r["source"]) for r in rows)==434, "total 434 signed source entries")
    return rows,hashes


def fin(x: int) -> str:
    return f"⟨{x}, by decide⟩"


def fmt_raw(entries: list[tuple[int,int,int,tuple[int,int|None]]]) -> str:
    if not entries:
        return "[]"
    body=",\n    ".join(f"({fin(j)}, {li(e)})" for j,e,_,_ in entries)
    return "[\n    "+body+"\n  ]"


def fmt_scaled(scaled: dict[int,int]) -> str:
    body=",\n    ".join(f"({fin(j)}, {e})" for j,e in sorted(scaled.items()))
    return "[\n    "+body+"\n  ]"


def render_data(rows: list[dict[str,Any]]) -> str:
    out=["-- Generated by scripts/non-scalar/generate_pilot_scaled.py; do not edit.",
         "-- Exact packed-source signed coordinates and scalar clearing arithmetic.",
         "-- These lists are not assertions of sparse-prime distinctness or ideal factorization.",
         "import NonScalar.SignedRow",
         "import NonScalar.GeneratedLookup.Pilot000020", "", "namespace Elkies28.NonScalar.GeneratedPilotScaled", "",
         "set_option maxRecDepth 1000000", "set_option maxHeartbeats 10000000", "",
         "open K28NonScalar", "", "abbrev ScaledExponentList := List (Fin 92641 × ℕ)", "",
         f"def pilotDenominatorList : List (Fin {NEXT} × ℕ) := [",
         "  "+", ".join(f"({fin(j)}, {e})" for j,e in BASE_DEN), "]", ""]
    for r in rows:
        row=r["row"]; pre=f"row{row:05d}"
        out += [f"/-- Actual b={r['b']}; all {len(r['source'])} source coordinates, with signs. -/",
                f"def {pre}_raw : List (Fin {NEXT} × ℤ) := {fmt_raw(r['source'])}", "",
                f"def {pre}_den : List (Fin {NEXT} × ℕ) := pilotDenominatorList", "",
                f"/-- Positive scaled integral exponent data; ordinary raw entries are unchanged. -/",
                f"def {pre}_scaled : ScaledExponentList := {fmt_scaled(r['scaled'])}", "",
                f"theorem {pre}_scaled_sorted : {pre}_scaled.Pairwise fun x y => x.1 < y.1 := by",
                "  decide +kernel", "",
                f"theorem {pre}_raw_source : {pre}_raw =",
                f"    Elkies28.NonScalar.GeneratedLookup.Pilot000020.{pre}_column_choices.map",
                "      (fun x => (Fin.castAdd 3 x.retainedColumn, x.exponent)) := by",
                f"  decide +kernel", "",
                f"theorem {pre}_merge : addPows {pre}_raw",
                f"      ({pre}_den.map fun x => (x.1, (x.2 : ℤ))) =",
                f"      {pre}_scaled.map fun x => (x.1, (x.2 : ℤ)) := by",
                "  decide +kernel", "",
                f"theorem {pre}_scaled_positive : ∀ x ∈ {pre}_scaled, 0 < x.2 := by",
                "  decide +kernel", ""]
    out += ["end Elkies28.NonScalar.GeneratedPilotScaled", ""]
    return "\n".join(out)


def render_arithmetic(rows: list[dict[str,Any]]) -> str:
    out=["-- Generated by scripts/non-scalar/generate_pilot_scaled.py; do not edit.",
         "-- Rational-prime-power candidates are proved equal to |N|, not claimed as ideal products.",
         "import NonScalar.GeneratedPilotScaled.Data", "import NonScalar.RawArithmetic", "",
         "namespace Elkies28.NonScalar.GeneratedPilotScaled", "",
         "set_option maxRecDepth 1000000", "set_option maxHeartbeats 10000000", "",
         "open Elkies28.K28RowSixteen Elkies28.NonScalar.RawArithmetic", ""]
    for r in rows:
        row=r["row"]; pre=f"row{row:05d}"
        fl=", ".join(f"({p}, {e})" for p,e,_ in r["factors"])
        out += [f"def {pre}_a : ℤ := {li(r['a'])}", f"def {pre}_b : ℤ := {li(r['b'])}", "",
                f"def {pre}_scaledNorm : ℤ := {li(r['N'])}", "",
                f"theorem {pre}_norm_scaledRaw : Algebra.norm ℤ (scaledRaw {pre}_a {pre}_b) = {pre}_scaledNorm := by",
                "  rw [norm_scaledRaw]", f"  norm_num [rawLinearNorm, {pre}_a, {pre}_b, {pre}_scaledNorm,",
                "    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]", "",
                f"/-- Exact RelationInput rational norm multiplied by c1^3: {r['n']}/{r['d']}. -/",
                f"theorem {pre}_source_norm_scale : ((Algebra.norm ℤ (scaledRaw {pre}_a {pre}_b) : ℤ) : ℚ) =",
                f"    ({li(r['n'])} : ℚ) / {r['d']} * (K28Cubic.c1 : ℚ)^3 := by",
                f"  rw [{pre}_norm_scaledRaw]", f"  norm_num [{pre}_scaledNorm, K28Cubic.c1]", "",
                f"def {pre}_normFactors : List (ℕ × ℕ) := [{fl}]", "",
                f"theorem {pre}_normFactors_prod :",
                f"    ({pre}_normFactors.map fun x => x.1 ^ x.2).prod = {pre}_scaledNorm.natAbs := by",
                f"  norm_num [{pre}_normFactors, {pre}_scaledNorm]", ""]
    out += ["end Elkies28.NonScalar.GeneratedPilotScaled", ""]
    return "\n".join(out)


def hensel_root(r0: int, depth: int) -> int:
    r=r0
    mod=5
    require(True, "initial residue tested below")
    require((r**3+QA*r*r+QB*r+QC)%5==0 and (3*r*r+2*QA*r+QB)%5!=0, f"bad five initial root {r0}")
    inv=pow(3*r*r+2*QA*r+QB,-1,5)
    for _ in range(1,depth):
        r+=(-(r**3+QA*r*r+QB*r+QC)//mod*inv%5)*mod
        mod*=5
        require((r**3+QA*r*r+QB*r+QC)%mod==0, "Hensel root")
    return r


def five_cert(a: int,b: int,r0: int,e: int) -> dict[str,int]:
    depth=max(1,e+1); r=hensel_root(r0,depth)
    residue=BASIS_DEN*(a*C1-b*K)-b*(BASIS_C+BASIS_B*r+r*r)
    pe,pe1=5**e,5**(e+1)
    d=(residue%pe1)//pe
    require(0<d<5 and (residue-5**e*d)%pe1==0 and d%5!=0, f"five residue e {e}")
    quotient=(residue-5**e*d)//pe1
    return {"r":r,"quotient":quotient,"e":e,"d":d,"depth":depth}


def render_five(rows: list[dict[str,Any]]) -> str:
    out=["-- Generated by scripts/non-scalar/generate_pilot_scaled.py; do not edit.",
         "-- Direct finite Hensel certificates; no K28KummerWitnessData or special axiom.",
         "import NonScalar.GeneratedPilotScaled.Arithmetic", "import NonScalar.FiveLocal", "",
         "namespace Elkies28.NonScalar.GeneratedPilotScaled", "",
         "set_option maxRecDepth 1000000", "set_option maxHeartbeats 10000000", "",
         "open Elkies28.K28RowSixteen Elkies28.NonScalar.FiveLocal Elkies28.K28PrimeFive", ""]
    for rec in rows:
        row=rec["row"]; pre=f"row{row:05d}"
        for tag,col,r0 in (("two",6,3),("three",7,2),("four",5,1)):
            e=rec["scaled"].get(col,0)
            try:
                c=five_cert(rec["a"],rec["b"],r0,e)
            except RuntimeError as x:
                raise RuntimeError(f"row {row}, five {tag}, expected {e}: {x}") from x
            out += [f"def {pre}_five_{tag}_cert : EtaLocalCertificate where",
                    f"  r := {li(c['r'])}", f"  quotient := {li(c['quotient'])}",
                    f"  e := {e}", f"  d := {c['d']}", f"  depth := {c['depth']}", "",
                    f"theorem {pre}_five_{tag}_cert_valid :",
                    f"    {pre}_five_{tag}_cert.ValidAt {r0} {pre}_a {pre}_b := by",
                    "  decide +kernel", "",
                    f"theorem {pre}_five_{tag}_exact : scaledRaw {pre}_a {pre}_b ∈",
                    f"    {({'two':'vTwo','three':'vThree','four':'vFour'}[tag])}.asIdeal ^ {e} ∧",
                    f"    scaledRaw {pre}_a {pre}_b ∉ {({'two':'vTwo','three':'vThree','four':'vFour'}[tag])}.asIdeal ^ ({e}+1) := by",
                    f"  simpa only [{pre}_five_{tag}_cert] using",
                    f"    five_v{tag.capitalize()}_exact {pre}_a {pre}_b {pre}_five_{tag}_cert {pre}_five_{tag}_cert_valid", ""]
    out += ["/-- Regression for the corrected row16 total: vTwo=-3, vFour=vThree=3, and column 7 is 6. -/",
            "theorem row00016_five_total : row00016_scaledNorm = (-34242689722591476166264295919011443377324759446422269889657198872771214407321517665813263636747497 : ℤ) := by rfl" if False else
            "example : (5 : ℤ)^6 ∣ row00016_scaledNorm.natAbs ∧ ¬(5 : ℤ)^7 ∣ row00016_scaledNorm.natAbs := by norm_num [row00016_scaledNorm]",
            "", "end Elkies28.NonScalar.GeneratedPilotScaled", ""]
    return "\n".join(out)


def render_interfaces(rows: list[dict[str,Any]]) -> str:
    entries=",\n    ".join(f"({fin(j)}, {p}, {f})" for j,(p,f,_) in sorted(SPECIAL.items()))
    out=["-- Generated by scripts/non-scalar/generate_pilot_scaled.py; do not edit.",
         "-- Pending special-local obligations are Props/definitions, never assumed proofs.",
         "import NonScalar.GeneratedPilotScaled.Arithmetic", "import NonScalar.FiveLocal", "",
         "namespace Elkies28.NonScalar.GeneratedPilotScaled", "",
         "open NumberField IsDedekindDomain Elkies28.K28RowSixteen", "",
         "/-- A prospective common 92641-place family; only local positions are demanded here. -/",
         "abbrev ExtendedPrimeMap := Fin 92641 → HeightOneSpectrum (𝓞 K28Cubic.K)", "",
         "/-- Exact ideal-power order at one place. -/",
         "def ExactPowerAt (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (x : 𝓞 K28Cubic.K) (e : ℕ) : Prop :=",
         "  x ∈ v.asIdeal ^ e ∧ x ∉ v.asIdeal ^ (e+1)", "",
         "/-- All 18 special/extended coordinates; p and inertia degree are informational routing data. -/",
         f"def specialPlaces : List (Fin {NEXT} × ℕ × ℕ) := [", "    "+entries, "  ]", "",
         "def SpecialValuationTarget (v : ExtendedPrimeMap)",
         "    (a b : ℤ) (expected : Fin 92641 → ℕ) : Prop :=",
         "  ∀ x : Fin 92641 × ℕ × ℕ, x ∈ specialPlaces → ExactPowerAt (v x.1) (scaledRaw a b) (expected x.1)", "",
         "/-- Expected exponent is given by the merged list; no membership is postulated. -/",
         "def scaledExponent (xs : ScaledExponentList) : Fin 92641 → ℕ :=",
         "  fun j => (xs.find? (fun x => x.1 = j)).map Prod.snd |>.getD 0", "",
         "def allSpecialValuationTargets (v : ExtendedPrimeMap) : Prop :="]
    for row in range(20):
        pre=f"row{row:05d}"
        out += [f"  SpecialValuationTarget v row{row:05d}_a row{row:05d}_b (scaledExponent {pre}_scaled) ∧" if row==0 else
                f"  SpecialValuationTarget v row{row:05d}_a row{row:05d}_b (scaledExponent {pre}_scaled)"+
                (" ∧" if row<19 else "")]
    out += ["", "/-! Generic p=2/3/7/11/13/17/19 proofs must instantiate this target through real local modules. -/",
            "end Elkies28.NonScalar.GeneratedPilotScaled", ""]
    return "\n".join(out)


def render_ordinary(rows: list[dict[str,Any]]) -> str:
    out=["-- Generated by scripts/non-scalar/generate_pilot_scaled.py; do not edit.",
         "-- Pairwise distinctness compares dependent numeric root keys, not ideals pair by pair.",
         "-- This covers the 252 actual ordinary pilot occurrences, not absent/deleted columns.",
         "import NonScalar.GeneratedPilotScaled.Data", "import NonScalar.PrimeDistinct",
         "import NonScalar.PrimeBridge", "import NonScalar.MainOrdinaryBridge", "",
         "namespace Elkies28.NonScalar.GeneratedPilotScaled", "",
         "set_option maxRecDepth 1000000", "set_option maxHeartbeats 10000000", "",
         "open NumberField IsDedekindDomain Elkies28.K28CompactRoot",
         "open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.PrimeDistinct Elkies28.K28GlobalPrime", "",
         "def rootKey (c : RootCert) : Σ p : ℕ, ZMod p := ⟨c.p, c.t⟩", "",
         "theorem primeOfCert_ne_of_rootKey_ne (c d : RootCert) (h : rootKey c ≠ rootKey d) :",
         "    primeOfCert c ≠ primeOfCert d := by",
         "  by_cases hp : c.p = d.p",
         "  · cases d with",
         "    | mk original p hprime raw translated hrt hc1 hexp hroot =>",
         "      cases hp",
         "      letI : Fact c.p.Prime := ⟨c.hp⟩",
         "      change primeOfRoot c.p c.t c.hpExp c.ht ≠ primeOfRoot c.p translated hexp hroot",
         "      apply primeOfRoot_ne_of_root_ne",
         "      intro heq",
         "      apply h",
         "      exact Sigma.ext rfl (heq_of_eq heq)",
         "  · exact primeOfCert_ne_of_p_ne c d hp", "",
         "theorem pairwise_primeOfCert_of_pairwise_rootKey (cs : List RootCert)",
         "    (h : cs.Pairwise fun c d => rootKey c ≠ rootKey d) :",
         "    (cs.map primeOfCert).Pairwise (· ≠ ·) := by",
         "  induction cs with",
         "  | nil => simp only [List.map_nil]; exact List.Pairwise.nil",
         "  | cons c cs ih =>",
         "    simp only [List.pairwise_cons] at h",
         "    simp only [List.map_cons, List.pairwise_cons]",
         "    refine ⟨?_, ih h.2⟩",
         "    intro hd hmem",
         "    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem",
         "    exact primeOfCert_ne_of_rootKey_ne c d (h.1 d hd)", ""]
    for rec in rows:
        pre=f"row{rec['row']:05d}"; ordinary=rec["ordinary"]
        cert_rewrites=[]; positions=[]
        for item in ordinary:
            j=item["retained"]; orig=item["original"]
            dn=f"Elkies28.{item['module']}.{item['name']}"
            positions.append(str(j))
            cert_rewrites.append(f"{pre}_retained_{j:05d}")
            out += [f"/-- Actual ordinary source datum at retained {j}, original {orig}; p={item['rational_prime']}. -/",
                    f"theorem {pre}_retained_{j:05d} :",
                    f"    K28OrdinaryPresentation.ordinaryPrime ⟨{j}, by decide⟩ =",
                    f"      primeOfCert (certOfDatum {dn} ⟨{orig}, by decide⟩) := by",
                    "  rw [Elkies28.NonScalar.GeneratedLookup.Pilot000020."+
                    f"{pre}_ordinaryPrime_{j:05d}]",
                    f"  exact datum_primeIdeal_eq_certOfDatum {dn} ⟨{orig}, by decide⟩", "",
                    f"theorem {pre}_retained_{j:05d}_absNorm :",
                    f"    (K28OrdinaryPresentation.ordinaryPrime ⟨{j}, by decide⟩).asIdeal.absNorm =",
                    f"      {item['rational_prime']} := by",
                    f"  rw [{pre}_retained_{j:05d}]", "  exact primeOfCert_absNorm _", ""]
        pos=", ".join(f"⟨{j}, by decide⟩" for j in positions)
        certs=",\n    ".join(f"certOfDatum Elkies28.{x['module']}.{x['name']} ⟨{x['original']}, by decide⟩"
                             for x in ordinary)
        out += [f"def {pre}_ordinaryPositions : List (Fin 92638) := [{pos}]", "",
                f"noncomputable def {pre}_ordinaryCertificates : List RootCert := [", "    "+certs, "  ]", "",
                f"theorem {pre}_ordinaryKeys_pairwise :",
                f"    {pre}_ordinaryCertificates.Pairwise fun c d => rootKey c ≠ rootKey d := by",
                "  decide +kernel", "",
                f"theorem {pre}_ordinary_map : {pre}_ordinaryPositions.map K28OrdinaryPresentation.ordinaryPrime =",
                f"    {pre}_ordinaryCertificates.map primeOfCert := by",
                "  simp only ["+f"{pre}_ordinaryPositions, {pre}_ordinaryCertificates,",
                "    List.map_cons, List.map_nil, "+", ".join(cert_rewrites)+"]", "",
                f"theorem {pre}_ordinary_distinct :",
                f"    ({pre}_ordinaryPositions.map K28OrdinaryPresentation.ordinaryPrime).Pairwise (· ≠ ·) := by",
                f"  rw [{pre}_ordinary_map]",
                "  exact pairwise_primeOfCert_of_pairwise_rootKey _ "+
                f"{pre}_ordinaryKeys_pairwise", ""]
    out += ["end Elkies28.NonScalar.GeneratedPilotScaled", ""]
    return "\n".join(out)


def render_main() -> str:
    return """-- Generated by scripts/non-scalar/generate_pilot_scaled.py; do not edit.
import NonScalar.GeneratedPilotScaled.Data
import NonScalar.GeneratedPilotScaled.Arithmetic
import NonScalar.GeneratedPilotScaled.FiveLocal
import NonScalar.GeneratedPilotScaled.Interfaces
import NonScalar.GeneratedPilotScaled.Ordinary

/-! Exact source data, scalar-normalization arithmetic and direct p=5 local proofs.
The generic remaining special-local valuation target is pending; this file does not
claim an ideal factorization or full scalar-class relation. -/
"""



def direct_check(workspace: Path, receipt_path: Path) -> dict[str,Any]:
    """Compile all six files (no lake build), retaining actual compiler/resource receipts."""
    import shlex
    result={"workspace":str(workspace),"threads":4,"cpu_affinity":"12-15",
            "timeout_per_module":"12m (SIGKILL after another 20s)","receipts":[]}
    for name in ["Data","Arithmetic","FiveLocal","Interfaces","Ordinary","GeneratedPilotScaled"]:
        rel=Path("NonScalar/GeneratedPilotScaled.lean") if name=="GeneratedPilotScaled" else Path("NonScalar/GeneratedPilotScaled")/(name+".lean")
        source=ROOT/"proof"/rel
        obj=workspace/".lake/build/lib/lean"/rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        cmd=["/usr/bin/time","-f","resource exit=%x elapsed_s=%e user_s=%U sys_s=%S maxrss_kb=%M",
             "timeout","-k","20s","12m","taskset","-c","12-15",
             "lake","env","lean","-T","4",f"--root={ROOT}","-o",str(obj),str(source)]
        log=receipt_path.parent/(name+".check.log")
        cp=subprocess.run(cmd,cwd=workspace,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=750)
        log.write_text("$ "+" ".join(shlex.quote(x) for x in cmd)+"\n"+cp.stdout+"\n# wrapper_return_code="+str(cp.returncode)+"\n","utf-8")
        if "declaration uses" in cp.stdout or "sorryAx" in cp.stdout or cp.returncode!=0:
            raise RuntimeError(f"{name} failed or used a proof hole: rc={cp.returncode}; log={log}")
        rec={"module":name,"return_code":cp.returncode,"source":str(source),"object":str(obj),"log":str(log),
             "source_sha256":sha256(source)}
        result["receipts"].append(rec)
        print(f"{name} rc={cp.returncode} resources_in={log}",flush=True)
    result["lean_return_codes"]=[r["return_code"] for r in result["receipts"]]
    result["status"]="all six direct lean invocations rc0; no proof-hole warnings"
    receipt_path.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n","utf-8")
    return result


def main() -> int:
    ap=argparse.ArgumentParser()
    ap.add_argument("--check",action="store_true",help="exact reproducibility check; does not rewrite outputs")
    ap.add_argument("--lean-check",action="store_true",help="directly verify all six generated Lean modules in the allowed workspace")
    ap.add_argument("--workspace",type=Path,default=ROOT/".scratch/non-scalar-main/verify/workspace")
    ap.add_argument("--receipts",type=Path,default=None,help="embed prior direct Lean RC0 receipts; --check ignores only this payload")
    args=ap.parse_args()
    if args.check and args.lean_check:
        raise ValueError("first --lean-check, then --check --receipts PATH")
    receipts=None
    if args.receipts:
        rp=ROOT/args.receipts
        receipts=json.loads(rp.read_text("utf-8"))
        require(receipts.get("lean_return_codes")==[0]*6, "six direct RC0 receipts required")
        require([r.get("module") for r in receipts.get("receipts",[])]==
                ["Data","Arithmetic","FiveLocal","Interfaces","Ordinary","GeneratedPilotScaled"],
                "complete direct-check module coverage required")
        require(all(r.get("return_code")==0 for r in receipts["receipts"]), "nonzero Lean return code")
    rows,hashes=build()
    outputs={OUTPUT:render_main(),CHUNKS/"Data.lean":render_data(rows),
             CHUNKS/"Arithmetic.lean":render_arithmetic(rows),CHUNKS/"FiveLocal.lean":render_five(rows),
             CHUNKS/"Interfaces.lean":render_interfaces(rows),CHUNKS/"Ordinary.lean":render_ordinary(rows)}
    if args.check:
        for path,content in outputs.items():
            require((ROOT/path).read_text("utf-8")==content,f"nonreproducible output {path}")
    else:
        CHUNKS.mkdir(parents=True,exist_ok=True)
        for path,content in outputs.items():
            (ROOT/path).write_text(content,"utf-8")
    manifest={
        "schema":"elkies28-independent-pilot-scaled-v1",
        "generator":"scripts/non-scalar/generate_pilot_scaled.py",
        "generator_sha256":sha256(Path(__file__).resolve()),
        "sources":hashes,
        "row_range":{"start":0,"stop":20},
        "actual_b":B_VALUES,
        "denominator":"2^10*5^3*7^2*11*13^2*17^2*19",
        "denominator_clearing":"ideal denominator norm c1^3; RelationInput scaled rational norm uses rational norm*c1^3",
        "common_scaled_list_type":"List (Fin 92641 × Nat), strictly increasing columns",
        "ordinary_coordinates":252,"source_signed_coordinates":434,"special_coordinates":18,
        "checks":[
            "all three pinned input hashes and all 149155 rows parsed",
            "all 92928 ordinary root Datums reconciled; all 434 packed-lookup rows/exponents checked",
            "s=a*c1-b*k; norm=s^3+cubA*s*b^2+cubC*b^3; norm*d=n*c1^3",
            "independent raw normalized rational norm |n/d| equals signed prime product for every row",
            "independent absorbed exponents equal CSR raw plus the c1 denominator; every scaled entry positive",
            "scaled lists are sorted, exactly source+denominator via addPows, and positive after omission of zeros",
            "rational-prime-power absolute-norm products exactly equal |scaled norm| for every row",
            "row16 p5 exact exponents {vTwo:0,vFour:3,vThree:3}, p5 norm total six; row8 original16 exponent2",
            "FiveLocal certificates independently generated, derivative/norm checked, then directly Lean verified",
        ],
        "outputs":{str(p):{"sha256":hashlib.sha256(text.encode()).hexdigest(),"bytes":len(text.encode())} for p,text in outputs.items()},
        "proof_boundary":{
            "complete":["integer/rational norm arithmetic","exact normalized raw norm factorization","exact signed source lookup equality",
                        "canonical sorted scaled positive exponent lists","addPows denominator merging",
                        "all three p=5 membership/nonmembership exact-power statements per row",
                        "252 actual ordinary pilot root-key distinctness rows and degree-one absolute norms"],
            "pending":["extended cross-family distinctness",
                       "special local p=2/3/7/11/13/17/19 exact valuations",
                       "integralPrimePowerProduct=Ideal.span{scaledRaw}",
                       "consequent principal fractional ideal class relations"],
            "forbidden":"No axiom, assumed local certificate, or numerical factorization list is offered as an ideal-factorization proof."
        },
        "direct_lean_check":receipts or {"status":"not recorded in this invocation"},
        "rows":[{"row":r["row"],"a":str(r["a"]),"b":r["b"],"n":str(r["n"]),"d":r["d"],
                 "s":str(r["s"]),"scaled_norm":str(r["N"]),
                 "raw_norm_factor_abs":r["rawprod"],"source_entries":len(r["source"]),
                 "positive_norm_factors":[{"rational_prime_power":str(p),"exponent":e,"extended_column":j}
                                           for p,e,j in r["factors"]],
                 "scaled_entries":len(r["scaled"]),
                 "scaled":{str(j):e for j,e in sorted(r["scaled"].items())}} for r in rows],
    }
    text=json.dumps(manifest,indent=2,sort_keys=True)+"\n"
    if args.check:
        old=json.loads((ROOT/MANIFEST).read_text("utf-8"))
        new=dict(manifest)
        for obj in [old,new]:
            obj.pop("generator_sha256",None)
            obj.pop("direct_lean_check",None)
        if old!=new:
            keys=sorted(set(old)|set(new))
            difference={key:{"old":old.get(key),"new":new.get(key)} for key in keys if old.get(key)!=new.get(key)}
            raise RuntimeError(f"manifest mismatch beyond generator/check metadata: {difference}")
    else:
        (ROOT/MANIFEST).write_text(text,"utf-8")
    if args.lean_check:
        workspace=ROOT/args.workspace
        workspace.mkdir(parents=True,exist_ok=True)
        direct_check(workspace.resolve(),workspace/"generated-pilot-scaled-checks.json")
    print(json.dumps({"rows":20,"signed":434,"ordinary":252,"reproducibility_check":args.check,
                      "lean_check_executed":args.lean_check,"checks_embedded":receipts is not None,
                      "manifest":str(MANIFEST)},indent=2))
    return 0

if __name__=="__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"generation failed: {exc}",file=sys.stderr)
        raise
