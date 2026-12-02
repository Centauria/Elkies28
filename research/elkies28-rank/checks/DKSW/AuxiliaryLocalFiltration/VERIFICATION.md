# Coordinator verification record

This checkpoint records `smx5n7aeg/m7` under direction d6. The submitted source
is retained byte-for-byte as `AuxiliaryLocalFiltration.lean`; the SHA-256 is
`996834fcc7a1423da084d1f5177050fea028085392f353edb398c807a973f859`.
The author's `RESULT.md` and the verbatim replay script are retained unchanged.

## Independent replay

Command, run by the coordinator from the project root:

```sh
bash .scratch/dk-sw-smx5n7aeg-m7-review/replay.sh
```

Background job `jmx5oy1dq`, exit status **0** after **7 min 49 s**. Its complete
output is `Independent.replay.log`; the compiler output is `build/replay.log`.
The final marker is

```text
M7_LOCAL_FILTER_REPLAY_OK: R29 plus three new declarations; four standard-axiom reports.
```

The replay first compiled the unchanged accepted R29 source
`../Lemma312/DKSWLemma312.lean`, then compiled the new module against the
resulting artifact rather than the member's objects. It used Lean 4.36.0
(commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and the Lake-derived
`LEAN_PATH` of `.scratch/dk-sw-layer-36/source`; the script checks Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`. Repository revisions are recorded
in `build/revisions.txt` (`39925d1fef3fb9e4e1b21bce0aba6fee4bdd1eaf`).
Toolchain and library paths are also retained under `build/`.

The compile waited for other members' work through the shared compile lock;
those jobs were not stopped or changed.

## Statement and proof review

The coordinator read all three new declarations and checked them against DKSW
v1 §3.3, including Lemma 3.11's unramified branch and the R29 Lemma 3.12
statement. The residue-cardinality conversion supplies the precise
`denseRange_frob_pow_mul_inertia` premise. The lower-triangular set is genuinely
closed and the continuous extension is to the true decomposition group.
Diagonal-entry homomorphisms become continuous unit-valued characters through
continuity of each value and its inverse. The ordinary theorem's basis swap
changes the upper-left unramified eigenvalue into the lower-right quotient
character; the inertia-coset argument proves the prescribed value at every
arithmetic Frobenius. The general commutative coefficient algebra, original
representation, root, continuity and unramifiedness hypotheses remain visible.

All four principal declarations have only `propext`, `Classical.choice`, and
`Quot.sound`. There is no `sorry`, `admit`, custom axiom, `opaque`, `unsafe`, or
`native_decide`. Two old Lemma312 tactic-linter warnings and one style warning
about `letI` in a proof are nonfatal; they were not edited, so the reviewed
bytes remain unchanged.

This verifies one local component only. No ramified Steinberg filtration,
global Hida-Wiles auxiliary point, cusp congruence, `ConeArithmetic`, fully
marked Fitting member, full-dual input or `DKSWDyadicUnits` theorem follows.
