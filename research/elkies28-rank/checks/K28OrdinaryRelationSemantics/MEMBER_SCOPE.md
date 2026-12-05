# D2 bounded producer: verified two-row ordinary-class relation semantics

## Result

`K28OrdinaryRelationSemantics.lean` constructs a genuine six-prime family in
`HeightOneSpectrum (𝓞 K28Cubic.K)` and the linear map `ordinaryPi6` into the
ordinary ideal class group. It proves the literal raw rows 133645 and 133646
are in its kernel, proves their integral and mod-two independence, proves the
span inclusion `rawRelationSubmodule_le_ker`, and constructs the induced map
`ordinaryPresentedPi6` from the corresponding finitely presented quotient.

This is a partial `hA`/kernel producer, not a generation theorem, a full
presentation, or a proof of `hg`.

## Exact raw/root convention

The raw columns are `17,18,19,22,23,24`, with raw labels
`r17,r19,r21,r22,r42,r58`. The raw polynomial substitution over `ZMod 41` is
compiled as `rawEval41_model_change`. In particular the three 41 columns map
to translated roots `32,0,9`, so `ordinaryPrime6` is in the order
`[v32,v0,v9,v22,v42,v58]`; using the accepted producer's display order
`[v0,v9,v32]` as raw-file order would be incorrect. The actual raw roots are
proved by `rawRoot17_is_root`, `rawRoot19_is_root`, and `rawRoot21_is_root`.
The 59 assignments are inherited from `K28RawColumns59` in its explicit order.

`RawRowAudit.txt` independently displays the source rows/columns and their
payload hashes. It is external evidence only, never a substitute for Lean.

## Fresh compilation

Run from this member directory:

```bash
bash replay.sh
```

The final run used `leanprover/lean4:v4.36.0`, private `-o`, `-j1`, and
`flock 9` on `.scratch/dk-sw-layer-36/compile.lock`. The base was the exact
14-entry `LEAN_PATH` returned by `lake env printenv LEAN_PATH` in
`.scratch/dk-sw-layer-36/source`, with `/opt/mathlib` and `/opt/lean` rejected.
The full environment and paths are recorded in `logs/environment.txt`.

Final receipt (`status.tsv`): begin `2026-12-05T19:39:34Z`, end
`2026-12-05T19:39:43Z`, exit `0`, wall time `9` seconds.

* Source SHA-256:
  `09b5be9ae60af272d3d1a36b8e707fe1e0bf0db985affcddbd2ff92df2a998af`.
* Output log SHA-256:
  `a14b1f07114c5b3b0d1bafcec0995d724eea12cc1bee1d61dcf575c722be9ca1`.
* Fresh olean SHA-256:
  `0fb0b3918331ac21f7164172db9acc87a32eae8c49097beb9e0ff75507a8082d`.

The new member source was freshly elaborated. Two dependencies were adopted
from accepted originals, not rebuilt in this run: the fixed-67 core cache and
the K28 relation-producer olean cache. Their exact paths are in
`logs/environment.txt`; `Probe.lean` checks the two imported class-relation
types and their axioms. No 67/1351 or full matrix replay was run.

`logs/K28OrdinaryRelationSemantics.log` prints the actual raw objects, expanded
signatures, and raw axiom reports. Every retained declaration reported there
depends only on `{propext, Classical.choice, Quot.sound}`. The final source
contains no sorry/admit/native_decide/custom axiom/opaque/unsafe/extern/
implemented_by/External input.

## What remains for the full D2 object

The missing full object is a literal 92,638-coordinate maximal-order ideal
family extending these six assignments, with all required genuine principal
relations and its own class-generation proof. Exactness additionally requires
the reverse kernel inclusion (equivalently injectivity of the full induced
quotient map), justified by a complementary argument; neither is implied by
this two-row construction. Consequently this file makes no claim about
`surjective ordinaryPresentedPi6`, its injectivity, full 149155-row `hA`,
`hgen`, `g_S`, or `hg`. It does no `dim W` work.
