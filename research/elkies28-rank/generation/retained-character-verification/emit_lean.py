"""Emit a small Lean certificate from independently replayed source records.

No external arithmetic fact is made into a Lean axiom. Literal matrix products
and prime identifications must still be typechecked by Lean.
"""

import json
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import replay


def product(a, b):
    n = len(a)
    return [
        [sum(a[i][k] * b[k][j] for k in range(n)) % 2 for j in range(n)]
        for i in range(n)
    ]


def inverse(rows):
    n = len(rows)
    augmented = [rows[i][:] + [int(i == j) for j in range(n)] for i in range(n)]
    for col in range(n):
        pivot = next(i for i in range(col, n) if augmented[i][col])
        augmented[col], augmented[pivot] = augmented[pivot], augmented[col]
        for i in range(n):
            if i != col and augmented[i][col]:
                augmented[i] = [x ^ y for x, y in zip(augmented[i], augmented[col])]
    return [row[n:] for row in augmented]


def vec(values):
    values = ", ".join(str(x) for x in values)
    return f"![{values}]"


def main():
    replay.check()
    result = json.loads((HERE / "result.json").read_text(encoding="utf-8"))
    records = result["selectedRecords"]
    assert result["rank"] == len(records) == 20
    rows = [r["characterBits"] for r in records]
    assert replay.exact_rank(rows) == 20
    pivots = []
    echelon = [r[:] for r in rows]
    at = 0
    for col in range(22):
        hit = next((i for i in range(at, 20) if echelon[i][col]), None)
        if hit is None:
            continue
        echelon[at], echelon[hit] = echelon[hit], echelon[at]
        for i in range(20):
            if i != at and echelon[i][col]:
                echelon[i] = [a ^ b for a, b in zip(echelon[i], echelon[at])]
        pivots.append(col)
        at += 1
    assert len(pivots) == 20
    minor = [[r[col] for col in pivots] for r in rows]
    inv = inverse(minor)
    assert product(minor, inv) == product(inv, minor) == [
        [int(i == j) for j in range(20)] for i in range(20)
    ]
    blocks = sorted({r["archiveSource"] for r in records})
    imports = "\n".join(
        "import " + Path(p).with_suffix("").as_posix().replace("/", ".").removeprefix("proof.")
        for p in blocks
    )
    parts = [
        imports,
        "import Mathlib.Algebra.Field.ZMod",
        "import Mathlib.LinearAlgebra.Matrix.Rank",
        "import Mathlib.LinearAlgebra.Dimension.DivisionRing",
        "import K28Audit.AxiomCheck",
        "",
        "local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩",
        "set_option maxRecDepth 200000",
        "",
        "/-! Literal GF2 detection data and genuine retained-prime certificates.",
        "The residue bits are not yet interpreted as ordinary-class generation.",
        "A separate local-square/Hecke-character bridge is required for that.",
        "-/",
        "namespace Elkies28.K28RetainedResidueCertificate",
        "noncomputable section",
        "open Elkies28.K28OrdinaryPresentation Elkies28.K28RootDatum",
        "open Elkies28.NonScalar.GeneratedColumns.Blocks",
        "",
        "def retainedCoordinate : Fin 20 → Fin 92638 :=",
        "  " + vec([r["retained"] for r in records]),
        "def rootCertificate : Fin 20 → Elkies28.K28CompactRoot.RootCert :=",
        "  " + vec([Path(r["archiveSource"]).stem + "." + r["rootCertificate"] for r in records]),
        "def selectedRationalPrime : Fin 20 → ℕ :=",
        "  " + vec([r["rationalPrime"] for r in records]),
        "",
        "theorem ordinaryPrime_at_retainedCoordinate (j : Fin 20) :",
        "    ordinaryPrime (retainedCoordinate j) =",
        "      Elkies28.K28CompactRoot.primeOfCert (rootCertificate j) := by",
        "  fin_cases j",
    ]
    for r in records:
        parts.append(f"  · exact {Path(r['archiveSource']).stem}.{r['ordinaryPrimeProof']}")
    parts += [
        "",
        "theorem retainedCoordinate_injective : Function.Injective retainedCoordinate := by decide+kernel",
        "",
        "def residueDetectionMatrix : Matrix (Fin 20) (Fin 22) (ZMod 2) :=",
        "  " + vec([vec(row) for row in rows]),
        "def selectedShortColumns : Fin 20 → Fin 22 :=",
        "  " + vec(pivots),
        "def minorInverse : Matrix (Fin 20) (Fin 20) (ZMod 2) :=",
        "  " + vec([vec(row) for row in inv]),
        "",
        "theorem minor_mul_inverse :",
        "    (residueDetectionMatrix.submatrix id selectedShortColumns) * minorInverse = 1 := by",
        "  decide+kernel",
        "theorem inverse_mul_minor :",
        "    minorInverse * (residueDetectionMatrix.submatrix id selectedShortColumns) = 1 := by",
        "  decide+kernel",
        "",
        "theorem minor_isUnit : IsUnit (residueDetectionMatrix.submatrix id selectedShortColumns) := by",
        "  exact ⟨⟨_, minorInverse, minor_mul_inverse, inverse_mul_minor⟩, rfl⟩",
        "theorem minor_rank_eq_twenty :",
        "    (residueDetectionMatrix.submatrix id selectedShortColumns).rank = 20 := by",
        "  simpa using Matrix.rank_of_isUnit _ minor_isUnit",
        "",
        "/-! The entire selected 20 by 22 residue-bit matrix has rank exactly 20. -/",
        "theorem residueDetectionMatrix_rank_eq_twenty :",
        "    residueDetectionMatrix.rank = 20 := by",
        "  apply le_antisymm (Matrix.rank_le_height _)",
        "  calc",
        "    20 = (residueDetectionMatrix.submatrix id selectedShortColumns).rank := minor_rank_eq_twenty.symm",
        "    _ ≤ residueDetectionMatrix.rank := Matrix.rank_submatrix_le _ _ _",
        "",
        "end",
        "end Elkies28.K28RetainedResidueCertificate",
    ]
    names = [
        "retainedCoordinate", "rootCertificate", "ordinaryPrime_at_retainedCoordinate",
        "retainedCoordinate_injective", "residueDetectionMatrix", "selectedShortColumns",
        "minorInverse", "minor_mul_inverse", "inverse_mul_minor", "minor_isUnit",
        "minor_rank_eq_twenty", "residueDetectionMatrix_rank_eq_twenty",
    ]
    parts += ["#print sig Elkies28.K28RetainedResidueCertificate." + n for n in names]
    parts += ["assert_axioms_only Elkies28.K28RetainedResidueCertificate." + n for n in names]
    target = HERE.parents[3] / "proof" / "K28RetainedResidueCertificate.lean"
    encoded = "\n".join(parts) + "\n"
    if target.exists() and target.read_text(encoding="utf-8") != encoded:
        raise RuntimeError("Existing proof differs; inspect before regenerating")
    target.write_text(encoded, encoding="utf-8")
    metadata = {
        "schema": "rank20-Lean-source-provenance-v1",
        "sourceCommit": "e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb",
        "blocks": blocks,
        "shortColumns": pivots,
        "minorMatrix": minor,
        "minorInverse": inv,
        "scope": "literal bit matrix and true ordinary-prime certificates; local-square semantics pending",
    }
    (HERE / "rank20-Lean-provenance.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    print(f"EMITTED {target}; blocks={len(blocks)}, rank=20; no generation conclusion")


if __name__ == "__main__":
    main()
