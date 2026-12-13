"""Small standard-library-only rehearsal; no existing output is deleted/bypassed.

In unit-style toy tests, reassert q-search identity and all 36 bound primes.
For an optional actual context, pass RUN BASE OUTPUT; this is separate from a
complete final verifier run, not evidence of a new theorem.
"""
from __future__ import annotations

from argparse import ArgumentParser
from pathlib import Path
import json
import sys

from common import (HERE, ROOT, SHORT, BASE, RESEARCH, OLD_PRIMES, input_bytes,
                    require_interpreter, sha, prerequisites, source_digest, EXPANDED_SHA)
from SelectAndRun import find_q
import VerifyBoundedSaturation as verifier


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("run", nargs="?", type=Path)
    parser.add_argument("base", nargs="?", type=Path)
    parser.add_argument("output", nargs="?", type=Path)
    args = parser.parse_args()
    require_interpreter()
    # pathlib zero-based parents verify exactly against the public fixed layout.
    assert HERE == BASE / "ShortUnitIndex"
    assert HERE.parents[0] == BASE and HERE.parents[1] == BASE.parent
    assert HERE.parents[3] == RESEARCH and HERE.parents[4] == ROOT
    assert (ROOT / "research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex" == HERE)
    assert HERE.relative_to(ROOT).as_posix() == "research/elkies28-rank/checks/K28ActualClassNumber/ShortUnitIndex"
    assert (SHORT / "input-data.zip").is_file() and sha(HERE / "input-data.zip") == sha(SHORT / "input-data.zip")
    assert set(input_bytes()) == {"RelationInput.txt", "v2minor.ids", "inact64.ops"}
    assert len(OLD_PRIMES) == 10
    all_primes = [p for p in range(2,152) if verifier.is_prime_exact(p)]
    assert all_primes[:10] == [2,3,5,7,11,13,17,19,23,29]
    assert len(all_primes) == 36 and all_primes[-1] == 151
    assert prerequisites(151)["multiplier_index_ratio_floor"] == 151
    p, q, ex = 5, 1201, 240
    classes = {min((s*a%p, s*b%p) for s in range(1,p)) for a in range(p) for b in range(p) if a or b}
    assert classes == {(1,b) for b in range(p)} | {(0,1)}
    assert (q-1) % p == 0 and ((q-1)//p) == ex
    print("SMALL_PUBLIC_LAYOUT_INPUT_ARCHIVE_HASH_BOUND_AND_PROJECTIVE_ENUM_OK", flush=True)
    if (args.run, args.base, args.output).count(None) != 0:
        assert args.run is None and args.base is None and args.output is None, "real replay requires all three RUN BASE OUTPUT"
        return 0
    plan = json.loads((args.run / "plan.json").read_text(encoding="utf-8"))
    assert plan["kind"] == "K28_SHORT_UNIT_PROJECTIVE_CHARACTER_SEARCH_v1_NOT_A_BOUNDED_PROOF"
    if plan["source_sha256"] != source_digest():
        raise RuntimeError("this optional replay is not bound to current source; run the public producer afresh")
    contexts = [verifier.load_context(item, args.run, i) for i,item in enumerate(plan["results"])]
    verifier.canonical_raw_weights(args.base, args.base / "expanded.hex", contexts)
    for ctx in contexts:
        verifier.verify_new(ctx, args.base)
    verifier.negative_control(contexts[0], args.base, args.base / "expanded.hex", args.output / "negative-control")
    print("OPTIONAL_CAPTURED_RUN_AND_NEGATIVE_CONTROL_REPLAY_PASSED", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
