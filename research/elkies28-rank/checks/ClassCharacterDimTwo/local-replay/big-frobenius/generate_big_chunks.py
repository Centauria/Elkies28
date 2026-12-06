from pathlib import Path
import re

ROOT = Path(r"D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks")
source = ROOT / "LargeRamified/src/K28KummerWitnessData.lean"
out_dir = ROOT / "ClassCharacterDimTwo/local-replay/big-frobenius"
text = source.read_text(encoding="utf-8")
p = 20650099
c1 = 64023127168000
k = 3436517841995946837496929249
r = 3215712

header = """import BigPrimeAggregation

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.BigFrobenius

open New WithZero Elkies28 K28KummerWitnessData

noncomputable section

"""
lines = [header]
totals = []
for chi in (110, 101):
    expected = 40292 if chi == 110 else 40202
    names = re.findall(rf"(?m)^def (chi{chi}_chunk_\d+) :", text)
    assert len(names) == 158, (chi, len(names))
    seen = 0
    total = 1
    for name in names:
        start = text.index(f"def {name} :")
        open_bracket = text.index("[", start)
        close_bracket = text.index("]", open_bracket)
        body = text[open_bracket:close_bracket]
        pairs = [(int(a), int(n)) for a, n in re.findall(r"\((-?\d+),\s*(\d+)\)", body)]
        assert pairs, name
        seen += len(pairs)
        residue = 1
        for a, n in pairs:
            value = (a * c1 - (n + 1) * k - (n + 1) * r) % p
            residue = residue * value % p
        total = total * residue % p
        lines.append(f"theorem {name}_allBigResidue :\n")
        lines.append(f"    bigResidueHom (integralProduct {name}) = ({residue} : ZMod 20650099) := by\n")
        lines.append("  rw [bigResidueHom_integralProduct]\n")
        lines.append("  decide\n\n")
    assert seen == expected, (chi, seen, expected)
    totals.append(total)
    lines.append(f"#print axioms {names[0]}_allBigResidue\n")
    lines.append(f"#print axioms {names[-1]}_allBigResidue\n\n")
lines += ["end\n\nend Elkies28.BigFrobenius\n"]
(out_dir / "BigPrimeAllChunks.lean").write_text("".join(lines), encoding="utf-8")
assert totals == [11720472, 19718698], totals
print(f"generated 316 chunk theorems; totals={totals}")
