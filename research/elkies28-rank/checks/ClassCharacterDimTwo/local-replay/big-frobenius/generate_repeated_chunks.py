from pathlib import Path
import re

ROOT = Path(r"D:\Spaces\Lean\Elkies28\research\elkies28-rank\checks")
text = (ROOT / "LargeRamified/src/K28KummerWitnessData.lean").read_text(encoding="utf-8")
out_dir = ROOT / "ClassCharacterDimTwo/local-replay/big-frobenius"
c1 = 64023127168000
k = 3436517841995946837496929249
primes = [
    ("p1", "P1", 315574902691581877528345013999136728634663121, 1742622396584901136396536192672733868182527),
    ("p2", "P2", 376018840263193489397987439236873583997122096511452343225772113000611087671413, 27189037545566384582859951550337650846254588316306419786777928987480344383074),
]
header = """import RepeatedPrimeTemplate

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Elkies28.BigFrobenius

open New WithZero Elkies28 K28KummerWitnessData

noncomputable section

"""
lines = [header]
for lower, upper, p, r in primes:
    print(lower, "modulus", p)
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
            lines.append(f"theorem {name}_{lower}Residue :\n")
            lines.append(f"    {lower}ResidueHom (integralProduct {name}) = ({residue} : ZMod ElkiesBK.{upper}) := by\n")
            lines.append(f"  rw [{lower}ResidueHom, repeatedResidueHom_integralProduct]\n")
            lines.append("  decide\n\n")
        assert seen == expected, (chi, seen, expected)
        euler = pow(total, (p - 1) // 2, p)
        print(lower, chi, "total", total, "euler", euler, "nonsquare", euler == p - 1)
        lines.append(f"#print axioms {names[0]}_{lower}Residue\n")
        lines.append(f"#print axioms {names[-1]}_{lower}Residue\n\n")
lines += ["end\n\nend Elkies28.BigFrobenius\n"]
(out_dir / "RepeatedPrimeAllChunks.lean").write_text("".join(lines), encoding="utf-8")
print("generated 632 repeated-prime chunk theorems")
