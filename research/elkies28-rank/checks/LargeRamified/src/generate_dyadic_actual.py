"""Generate resumable, chunkwise Lean certificates for the actual dyadic rows.

Python only proposes small numerical statements.  Every chunk and every Lean
inference is checked by Lean's kernel with `decide +kernel`; no Python result is
an axiom or a Lean theorem.
"""
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "src/K28KummerWitnessData.lean"
text = SOURCE.read_text(encoding="utf-8")
chunks = {
    m[1]: [tuple(map(int, row)) for row in re.findall(r"\((-?\d+),\s*(\d+)\)", m[2])]
    for m in re.finditer(
        r"(?ms)^def (chi(?:110|101)_chunk_\d+)\s*:\s*List \(ℤ × ℕ\)\s*:=\s*(\[.*?\])",
        text,
    )
}

def names(chi):
    declaration = text.split(f"def chi{chi}_chunks :", 1)[1].split(" :=", 1)[1].split("\n\n", 1)[0]
    return re.findall(rf"chi{chi}_chunk_\d+", declaration)

def row_exponent(row):
    a, _ = row
    return 21 if a % 2 == 0 else 20

def reduce_pair(p):
    return (p[0] % 8, p[1] % 8)

def mul_pair(p, q):
    a, b = p
    c, d = q
    return reduce_pair((a*c - 2*b*d, a*d + b*c))

def row_pair(row):
    a, n = row
    v = -5 * (n + 1)
    return (v, -(a // 2)) if a % 2 == 0 else (a, v)

def fold_chunk(state, rows):
    for row in rows:
        state = mul_pair(state, row_pair(row))
    return state

def fmt_pair(p):
    return f"({p[0]}, {p[1]})"

out = [
    "import K28DyadicProducts",
    "",
    "/-! Chunkwise kernel certificates for the original chi110/chi101 data.",
    "No whole-list residue computation is asked of the kernel. -/",
    "open NumberField",
    "open Elkies28.K28KummerWitnessData",
    "namespace Elkies28.RamifiedTwoRepair",
    "set_option maxRecDepth 262144",
    "set_option maxHeartbeats 12000000",
    "",
    "private def foldFrom (z : Pair) (xss : List (List Row)) : Pair :=",
    "  xss.foldl (fun d xs => xs.foldl pairStep d) z",
    "",
]

for chi, half, root in ((110, 410572, 2), (101, 409672, 1)):
    ns = names(chi)
    rows = [row for name in ns for row in chunks[name]]
    assert len(rows) == (40292 if chi == 110 else 40202)
    assert sum(row_exponent(row) for row in rows) == 2 * half
    states = [(1, 0)]
    for name in ns:
        states.append(fold_chunk(states[-1], chunks[name]))
    expected = (1, 4) if chi == 110 else (7, 2)
    assert states[-1] == expected

    out.append(f"/-- Exponent checks for the {len(ns)} original chi{chi} chunks. -/")
    exp_names = []
    for i, name in enumerate(ns):
        theorem = f"chi{chi}_chunk_{i:03d}_exponent"
        exp_names.append(theorem)
        value = sum(row_exponent(row) for row in chunks[name])
        out.extend([
            f"private theorem {theorem} :",
            f"    ({name}.map rowExponent).sum = {value} := by decide +kernel",
        ])
    out.extend([
        f"private theorem chi{chi}_chunks_exponent :",
        f"    chunksExponent chi{chi}_chunks = 2 * {half} := by",
        f"  rw [chi{chi}_chunks]",
        "  simp only [chunksExponent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,",
        "    " + ",\n    ".join(exp_names) + "]",
        "  decide",
        "",
        f"/-- Each tail step checks one 256-row chunk from an explicit small state. -/",
    ])
    tail_names = []
    out.append(f"private theorem chi{chi}_tail_{len(ns):03d} :")
    out.append(f"    foldFrom {fmt_pair(states[-1])} [] = {fmt_pair(states[-1])} := rfl")
    for i in reversed(range(len(ns))):
        theorem = f"chi{chi}_tail_{i:03d}"
        tail_names.append(theorem)
        suffix = "[" + ", ".join(ns[i:]) + "]"
        out.extend([
            f"private theorem {theorem} :",
            f"    foldFrom {fmt_pair(states[i])} {suffix} = {fmt_pair(states[-1])} := by",
            "  unfold foldFrom",
            "  rw [List.foldl_cons]",
            f"  rw [show {ns[i]}.foldl pairStep {fmt_pair(states[i])} = {fmt_pair(states[i+1])} by decide +kernel]",
            f"  exact chi{chi}_tail_{i+1:03d}",
        ])
    out.extend([
        f"private theorem chi{chi}_chunks_pair :",
        f"    chunksPair chi{chi}_chunks = {fmt_pair(states[-1])} := by",
        f"  change foldFrom (1, 0) chi{chi}_chunks = {fmt_pair(states[-1])}",
        f"  rw [chi{chi}_chunks]",
        f"  exact chi{chi}_tail_000",
        "",
        f"theorem chi{chi}_ramifiedTwo_isSquare :",
        "    IsSquare (algebraMap K28Cubic.K (New.LocField ramifiedTwo)",
        f"      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K chi{chi}_integral)) := by",
        f"  apply square_ramified_of_residue chi{chi}_data {half} {root}",
        f"  · rw [chi{chi}_data]",
        "    decide +kernel",
        f"  · rw [chi{chi}_data, exponent_flatten]",
        f"    exact chi{chi}_chunks_exponent",
        f"  · rw [chi{chi}_data, pairProduct_flatten]",
        f"    exact chi{chi}_chunks_pair",
        "",
        f"#print sig chi{chi}_ramifiedTwo_isSquare",
        f"#print axioms chi{chi}_ramifiedTwo_isSquare",
        "",
    ])

out.append("end Elkies28.RamifiedTwoRepair")
(HERE / "K28DyadicActual.lean").write_text("\n".join(out) + "\n", encoding="utf-8")
print(f"Wrote {HERE / 'K28DyadicActual.lean'} with {len(out)} generated lines")
