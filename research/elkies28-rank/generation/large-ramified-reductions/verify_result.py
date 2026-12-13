"""Audit the completed flat GP trace; do not infer class generation from it."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = Path(__file__).resolve().parents[4]
out = (HERE / "lead-flat-final.stdout.log").read_text(encoding="utf8")
prog = (HERE / "attempt.gp").read_text(encoding="utf8")
stack = [line for line in out.splitlines() if "***" in line]
assert stack == [
    "  ***   Warning: new stack size = 268435456 (256.000 Mbytes).",
    "  ***   Warning: new maximum stack size = 805306368 (768.000 Mbytes).",
]
assert out.count("BASIS_CHANGE_EXPECTED_ROWS_IN_NFZK=[1, 0, 0; 0, 1, 0; 0, 0, 1]") == 1
assert prog.count("=idealred(nf,[W") == 3
assert prog.count('if(idealmul(nf,J') == 3
assert "bnfinit" not in prog and "bnfcert" not in prog
cases = []
for i in range(3):
    section = out.split(f"LITERAL_RAMIFIED_INDEX={i};", 1)[1]
    p, r = map(int, re.match(r"p=(\d+);r=(\d+)", section).groups())
    assert f"p{i}= {p};" in prog and f"r{i}= {r};" in prog
    assert f'if(subst(h,x,r{i})%p{i}!=0,failcheck("literal modular root rejected"));' in prog
    assert f'if(idealnorm(nf,W{i})!=p{i},failcheck("literal prime ideal norm rejected"));' in prog
    assert f'if(idealmul(nf,J{i},alpha{i})!=W{i},failcheck("literal reduction identity rejected"));' in prog
    assert f"RAMIFIED_OUTCOME index={i};complete=0" in section
    match = re.search(r"RAMIFIED_PRIME_HNF=([^\n]+)\nREDUCED_HNF=([^\n]+)\n"
                      r"PRINCIPAL_MULTIPLIER=([^\n]+)\nFINITE_FACTORIZATION=([^\n]+)",
                      section)
    assert match
    w, j, alpha, factors = match.groups()
    cases.append({"index": i, "p": str(p), "r": str(r),
                  "primeHNF": w, "reducedHNF": j, "principalMultiplier": alpha,
                  "factorization": factors,
                  "factorizationChangedIdeal": w != j, "factorbackComplete": False})
assert cases[0]["factorizationChangedIdeal"] is False
assert cases[1]["factorizationChangedIdeal"] is False
assert cases[2]["factorizationChangedIdeal"] is True
assert cases[2]["factorization"].startswith("[[2, ")
assert "FACTOR_DATA: p=2;f=1;norm=2;exponent=1" in out
assert "FACTOR_DATA: p=3;f=1;norm=3;exponent=2" in out
assert out.endswith("THREE_LITERAL_RAMIFIED_REDUCTIONS_FINISHED; no generation conclusion\n")
assert (HERE / "lead-flat-final-process.result.txt").read_text(encoding="utf8") == "CORRECTED_GP_PROCESS_EXIT=23\n"
result = {
    "status": "EXACT_EXTERNAL_LITERAL_REDUCTION_BUT_NO_RETAINED_CANDIDATE",
    "casesCompleted": 3,
    "factorbackCompleteCount": 0,
    "cases": cases,
    "sourceSha256": hashlib.sha256(prog.encode()).hexdigest(),
    "scope": ["The literal field and integral-basis controls were checked.",
              "Three literal (p,theta-r) ideals passed rational-prime, modular-root and norm checks.",
              "Each exact J*alpha=W identity passed before inspecting factors.",
              "All three idealfactorback comparisons failed.",
              "No ordinary class representative, nonmembership, generation theorem, or kernel-zero theorem follows."],
}
(HERE / "lead-verification.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
print("RAMIFIED_LITERAL_AUDIT_PASS=3 cases; 0 factorback completions; no generation conclusion")
