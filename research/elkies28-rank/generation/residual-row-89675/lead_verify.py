"""Path-pinned lead replay of row 89675 data, never overwriting production source."""
from importlib.util import module_from_spec, spec_from_file_location
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve()
OUT = HERE.parent
PRODUCTION = OUT.parents[3] / "proof" / "K28ResidualRow89675.lean"
SPEC = spec_from_file_location("isolated_residual_89675_producer", OUT / "generate.py")
if SPEC is None or SPEC.loader is None:
    raise RuntimeError("cannot pin the scoped producer")
PRODUCER = module_from_spec(SPEC)
SPEC.loader.exec_module(PRODUCER)
SOURCE_BEFORE = sha256(PRODUCTION.read_bytes()).hexdigest()
PRODUCER.TARGET = OUT / "lead-generated.lean"
PRODUCER.main()
# This scoped producer has a None return and writes verification.json itself.
RESULT = json.loads((OUT / "verification.json").read_text(encoding="utf-8"))
SCRATCH = OUT / "lead-generated.lean"
SOURCE_AFTER = sha256(PRODUCTION.read_bytes()).hexdigest()
REPORT = {
    "status": "pass" if SOURCE_BEFORE == SOURCE_AFTER and SCRATCH.exists() else "failure",
    "productionSourceSha256": SOURCE_BEFORE,
    "sourceUnchanged": SOURCE_BEFORE == SOURCE_AFTER,
    "scratchSha256": sha256(SCRATCH.read_bytes()).hexdigest() if SCRATCH.exists() else None,
    "sourceBytesEqual": SCRATCH.exists() and PRODUCTION.read_bytes() == SCRATCH.read_bytes(),
    "producerResult": RESULT,
    "proofScope": "actual source 89675 at residual slot3 / selected position83421 only",
}
assert REPORT["status"] == "pass"
assert REPORT["sourceUnchanged"]
assert REPORT["sourceBytesEqual"]
assert REPORT["producerResult"].get("status") == "exact replay and source generation passed; Lean compilation pending"
(OUT / "lead-input-validation.json").write_text(json.dumps(REPORT, indent=2) + "\n", encoding="utf-8")
print(json.dumps(REPORT, indent=2))
