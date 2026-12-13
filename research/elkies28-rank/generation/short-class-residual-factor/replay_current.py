"""Independent one-process replay from the inspected direct-factorization source.
Only destination paths and the corresponding preparation hash are changed.
No agent result record is reused as the result of this lead replay.
"""
from pathlib import Path
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import copy
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
OUT = HERE / "lead-replay"
assert sys.argv[1:] in (["--run"], ["--verify-only"]), "use --run once, or --verify-only"
assert not OUT.exists(), "refusing to overwrite any existing replay output"
sys.dont_write_bytecode = True

def load(name, path):
    spec = spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

# The only GP-source edit is the output directory; reversion must recover exactly
# every arithmetic statement of the inspected, already guarded script.
verified = (HERE / "lead-residual-factor.gp").read_text(encoding="utf-8")
new_path = HERE / "lead-replayed-residual-factor.gp"
if "--run" in sys.argv:
    assert digest(HERE / "lead-residual-factor.gp") == "f6b380214a72e00bb4fe9f85a6942c953869cd41aafaac45078b96a04c016d4b"
    redirect = "research/elkies28-rank/generation/short-class-residual-factor/lead-out/"
    replacement = "research/elkies28-rank/generation/short-class-residual-factor/lead-replay/"
    assert verified.count(redirect) == 14
    replayed = verified.replace(redirect, replacement)
    assert replayed.replace(replacement, redirect) == verified
    new_path.write_text(replayed, encoding="utf-8", newline="\n")
    original = json.loads((HERE / "lead-preparation.json").read_text(encoding="utf-8"))
    preparation = copy.deepcopy(original)
    preparation["gpScriptSha256"] = digest(new_path)
    preparation["leadReplayOfCorrectedOnlyOnce"] = True
    (HERE / "lead-replay-preparation.json").write_text(
        json.dumps(preparation, indent=2) + "\n", encoding="utf-8")

    # Reuse the inspected launcher's full process, timeout, warning and guard logic.
    # Only its destination variables and destination-path check are parameterized.
    launcher_text = (HERE / "lead_run_once.py").read_text(encoding="utf-8")
    replacements = {
        'OUT = HERE / "lead-out"': 'OUT = HERE / "lead-replay"',
        'GP_SCRIPT = HERE / "lead-residual-factor.gp"':
            'GP_SCRIPT = HERE / "lead-replayed-residual-factor.gp"',
        'PREPARATION = HERE / "lead-preparation.json"':
            'PREPARATION = HERE / "lead-replay-preparation.json"',
        'assert "/lead-out/" in line': 'assert "/lead-replay/" in line',
        'hashes["lead-out/" + path.name]': 'hashes["lead-replay/" + path.name]',
    }
    for old, new in replacements.items():
        assert launcher_text.count(old) == 1, old
        launcher_text = launcher_text.replace(old, new)
    old_script = "short-class-residual-factor/lead-residual-factor.gp\""
    new_script = "short-class-residual-factor/lead-replayed-residual-factor.gp\""
    assert launcher_text.count(old_script) == 1
    launcher_text = launcher_text.replace(old_script, new_script)
    lead_launcher = HERE / "lead_replay_runner.py"
    lead_launcher.write_text(launcher_text, encoding="utf-8", newline="\n")
    launcher = load("independent_direct_R0_launcher", lead_launcher)
    code = launcher.main()
    assert code in (23, 24, 25), f"rejected GP execution wrapper result {code}"

# The auditor launches zero GP processes and independently recomputes the
# product of actual ideal norms, plus all three serialized factor presentations.
reconciler = load("independent_direct_R0_reconciler", HERE / "lead_reconcile.py")
reconciler.OUT = OUT
reconciler.main()
result = json.loads((OUT / "reconciliation.json").read_text(encoding="utf-8"))
print(json.dumps({
    "leadReplayOutcome": result["status"],
    "freshIndependentExecution": True,
    "factorCount": result["rawFactorCountDynamicallyObserved"],
    "factorbackAccepted": result["acceptedFactorback"],
    "completeFactorizationAccepted": result["acceptedCompleteFactorization"],
    "candidate": result["candidate"],
    "scope": "external arithmetic only; no nonmembership, generation, or rank conclusion",
}, indent=2))
assert result["acceptedFactorback"]
assert result["acceptedCompleteFactorization"]
