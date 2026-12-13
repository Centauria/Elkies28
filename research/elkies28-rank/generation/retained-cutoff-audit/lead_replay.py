"""Independent GP replay into a new output directory; existing outcomes are untouched."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from hashlib import sha256
import json
import sys

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "replay_pairs.py"
RESTORE_ARGV = sys.argv[:]
SOURCE_HASH = sha256(SCRIPT.read_bytes()).hexdigest()
SPEC = spec_from_file_location("isolated_retained_pair_replay", SCRIPT)
assert SPEC is not None and SPEC.loader is not None
MODULE = module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)
MODULE.OUT = HERE / "out" / "lead-replay-2"
MODULE.GP_SOURCE = HERE / "pairs-lead-replay-2.gp"
assert not MODULE.OUT.exists(), "refusing to mix a lead GP result with other outputs"
before_script_hash = sha256((HERE / "audit_retained.py").read_bytes()).hexdigest()
# The producer separates preparation (command.json, no GP) from --run.
# Materialize that exact preparation first, then execute the single bounded run.
sys.argv = ["replay_pairs.py", "--generate-only"]
MODULE.main()
assert (MODULE.OUT / "command.json").is_file()
sys.argv = ["replay_pairs.py", "--run"]
try:
    assert MODULE.main.__globals__["OUT"] == MODULE.OUT
    MODULE.main()
finally:
    sys.argv = RESTORE_ARGV
assert sha256(SCRIPT.read_bytes()).hexdigest() == SOURCE_HASH
assert before_script_hash == sha256((HERE / "audit_retained.py").read_bytes()).hexdigest()
report = json.loads((MODULE.OUT / "outcomes.json").read_text(encoding="utf-8"))
assert report["status"] == "VERIFIED_BOUNDED_PAIR_COMPLETION"
assert report["statusCount"] == 231 and report["candidateCount"] == 0
assert report["returnCode"] == 23 and not report["arithmeticErrorsDetected"]
assert all(not row["factorback"] for row in report["outcomes"])
result = {
    "status": "LEAD_INDEPENDENT_GP_REPLAY_PASS_NOT_LEAN_PROOF",
    "statusCount": report["statusCount"],
    "factorbackCompleteCount": sum(row["factorback"] for row in report["outcomes"]),
    "candidateCount": report["candidateCount"],
    "cutoffExclusive": report["cutoffExclusive"],
    "actualElapsedMs": report["elapsedMs"],
    "producerSourceUnchanged": True,
    "auditSourceUnchanged": True,
    "boundedOneProcessReplay": True,
    "inputFormQualification": report["idealfactorLimitInputFormWarning"],
    "scope": "231 exact literal single reductions, no representative, no nonmembership, no generation, no rank claim",
}
(HERE / "lead-gp-replay-result.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
print(json.dumps(result, indent=2))
