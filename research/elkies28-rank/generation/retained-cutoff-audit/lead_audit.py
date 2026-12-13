"""Non-destructive lead replay; canonical producer/labels are never overwritten."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "audit_retained.py"
SOURCE_BEFORE = SCRIPT.read_bytes()
SOURCE_HASH = sha256(SOURCE_BEFORE).hexdigest()
SPEC = spec_from_file_location("isolated_retained_cutoff_producer", SCRIPT)
assert SPEC is not None and SPEC.loader is not None
MODULE = module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)
OUT = HERE / "lead-replay"
OUT.mkdir(exist_ok=True)
# Change only the output root. Reading rawData, datums, and packed tables uses PROOF.
MODULE.HERE = OUT
MODULE.main()
assert SCRIPT.read_bytes() == SOURCE_BEFORE

CANONICAL = json.loads((HERE / "retained-audit.json").read_text(encoding="utf-8"))
REPLAY = json.loads((OUT / "retained-audit.json").read_text(encoding="utf-8"))
KEYS = [
    "status", "scope", "retainedCount", "rawCount", "deletedCount",
    "keep_inv_bijection_verified", "rawDataRowsJoined", "degreeOneDatumRowsJoined",
    "retainedDatumRows", "retainedSpecialRows", "retainedSpecialBelowMaximum",
    "deletedDatumRows", "deletedSpecialRows", "retainedBelowMaximum",
    "allMaximumRecords", "maximumRawCoordinateCount",
    "strictIdealFactorLimitForAllRetainedPrimes",
    "legacyThreshold200440IsNotRetainedMaximum", "retainedRowsWithBelowGreaterThan200440",
    "deletedMinimumBelow", "deletedMinimumRecord",
    "historicalDeletedCount307AndMinimum504817Match",
    "rootAndModelArithmeticCheckedForEveryDatumRow", "semanticControlCount",
    "retainedDatumLabelsSha256", "rootModulesRead",
    "rootModuleDeclarationsReadOncePerContiguousModule", "auditScriptSha256",
]
for key in KEYS:
    assert CANONICAL[key] == REPLAY[key], key
assert CANONICAL["retainedDatumLabelsPath"].endswith("retained-datum-labels.txt")
assert (HERE / "retained-datum-labels.txt").read_bytes() == (OUT / "retained-datum-labels.txt").read_bytes()
assert json.loads((HERE / "source-hashes.json").read_bytes()) == json.loads((OUT / "source-hashes.json").read_bytes())
assert json.loads((HERE / "semantic-controls.json").read_bytes()) == json.loads((OUT / "semantic-controls.json").read_bytes())
maximum = REPLAY["allMaximumRecords"]
assert [(row["raw"], row["retained"], row["below"]) for row in maximum] == [
    (92942, 92635, 1202629), (92943, 92636, 1202629), (92944, 92637, 1202629)
]
assert [row["datum"] for row in maximum] == [
    "Elkies28.K28Z045.datum525", "Elkies28.K28Z045.datum526", "Elkies28.K28Z045.datum527"
]
summary = {
    "status": "ISOLATED_LITERAL_REPLAY_PASS_NOT_A_LEAN_THEOREM",
    "auditSourceUnchanged": True,
    "auditScriptSha256": SOURCE_HASH,
    "retainedMaximum": REPLAY["retainedBelowMaximum"],
    "strictExclusiveLimit": REPLAY["strictIdealFactorLimitForAllRetainedPrimes"],
    "retainedCount": 92638,
    "rawCount": 92945,
    "deletedCount": 307,
    "retainedSpecialRows": 17,
    "retainedDatumRows": 92621,
    "maximumTriples": [[row["raw"], row["retained"], row["below"]] for row in maximum],
    "exactComparedKeys": KEYS,
    "allSemanticControlsAndSourceHashesByteEqual": True,
    "allRetainedDatumLabelsByteEqual": True,
    "replayPeakBytes": REPLAY["tracemallocPeakBytes"],
    "replayWallSeconds": REPLAY["wallSeconds"],
    "scope": "external literal audit only; no class generation, rank theorem, or universal Lean bound claimed"
}
(HERE / "lead-replay-result.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
print(json.dumps(summary, indent=2))
