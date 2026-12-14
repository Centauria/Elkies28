# RESULT — K28 AB1 retained/hidden rank component

Status: **bounded component complete; parent arithmetic task remains PARTIAL.**
This is not an exact class-number, numerical global-index, complete odd-primary,
or unconditional ordinary-exactness certificate.

## Public results

All names below are in the indicated `Elkies28` namespaces.

- `K28JointIndependence.twentytwo_add_hiddenDim_le_twoRank_add_two` and
  `twenty_add_hiddenDim_le_twoRank` prove the actual joint square-family bound
  `20 + hiddenDim ≤ ClassCount.twoRank OrdinaryClassGroup28`.
- `K28HiddenDimension.hiddenDim_add_range_finrank` proves
  `hiddenDim + finrank(range (ordinaryPiModTwo ordinaryPrime)) = twoRank`.
  The identification is a genuine linear equivalence with the dual annihilator,
  not a new arithmetic premise.
- `K28AB1Final.ordinary_range_finrank_eq_twenty_of_raw_relations` has exactly
  the actual all-row premise
  `(∀ i, ordinaryPi (FullData.A i) = 0)` and concludes that the actual retained
  mod-two range has dimension 20. It does not assume `hpi`.
- `K28AB1Final.ordinary_twoRank_eq_twenty_of_raw_relations_and_surjective` has
  exactly the existing all-row and integral-surjectivity premises and concludes
  `ClassCount.twoRank OrdinaryClassGroup = 20` for the real class group. It is
  not called ordinary exactness and does not compute class number.
- `K28JointIdealDimension.two_pow_twenty_add_hiddenDim_dvd_classNumber` proves
  `2^(20 + hiddenDim) ∣ NumberField.classNumber K28Cubic.K`; the corresponding
  `≤` theorem is unconditional. The strict `<` theorem explicitly requires
  `20 + hiddenDim < twoRank`; no unsupported strict inequality is claimed.

The hidden Kummer data include actual totally positive radicands, retained local
square proofs, Galois/Artin compatibility, and fractional-ideal square roots.
The zero character uses `a=1,J=1`. No `Fact`/`Datum` field is used to hide a
class-number or generation target.

## Source and dependency scope

Main new sources:

- `proof/K28HiddenCharacterBasis.lean`
- `proof/K28HiddenKummerData.lean`
- `proof/K28HiddenProduct.lean`
- `proof/K28ResidueLocalBridge.lean`
- `proof/K28RetainedLocalRank.lean`
- `proof/K28SquareProduct.lean`
- `proof/K28HiddenDimension.lean`
- `proof/K28JointIndependence.lean`
- `proof/K28JointIdealDimension.lean`
- `proof/K28AB1Final.lean`

The Kummer support chain included in this component is
`K28OrdinaryKummerRecovery.lean`, `K28QuadraticIdealCorrection.lean`,
`K28QuadraticSplitting.lean`, `K28QuadraticSupport.lean`,
`K28QuadraticRepresentation.lean`, and `K28QuadraticPositivity.lean`.
Their own source-level axiom assertions run during the build. The separate
retained numeric source and its independently generated matrix/left inverse
are in `K28RetainedQuadratic` and its existing replay component; this AB1
component reuses those actual 22 retained primes and does not create a new
factor base.

All new modules are registered in `lakefile.toml`. The fixed Lean/Mathlib
versions and manifest are unchanged.

## Independent replay receipt

Entry point: `research/elkies28-rank/checks/K28ActualClassNumber/AB1Rank/replay.py`.
It uses native unoptimized Python 3.12 and only the standard library. It creates
a new private output directory, builds both terminal consumers, directly
elaborates every main source, and runs a separately generated audit of
`#print sig`, raw `#print axioms`, and `assert_axioms_only`.

Actual command:

```text
C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe \
  research/elkies28-rank/checks/K28ActualClassNumber/AB1Rank/replay.py \
  --out .scratch/k28-ab1-rank-public-replay-01
```

Host UTC: `2026-12-14T07:42:59.5035419Z` to
`2026-12-14T07:46:21.7625008Z`; exit code `0`.
The individual receipts and raw outputs are retained privately under
`.scratch/k28-ab1-rank-public-replay-01` (not committed). The replay reported
`RAW_AXIOMS_OK: 58 public declarations; allowed axioms only`, with exactly
`propext`, `Classical.choice`, and `Quot.sound` permitted.

The build receipt covers the fixed local dependency oleans and fresh builds of
changed modules; it is not a claim of a cold whole-repository rebuild. Direct
Lean steps elaborate the listed sources independently of their build artifacts.
Peak RSS was not measured by this entry; no timeout or memory-killed process is
being presented as a successful arithmetic certificate.

Earlier failed implementation attempts (ambiguous class-group aliases,
`Module.finrank_top`, map/negative-square coercions, and an initial replay
parser issue) were corrected before the successful receipt. Their logs are not
success receipts and are not committed.

## NOT YET / separate parent goals

1. `hrows` and `hpi` are still explicit premises of the respective terminal
   theorems; the 133,640 non-scalar-row and ordinary-generation workflows are
   not redone here.
2. The exact ordinary class number `n` is not determined. The divisor and
   lower-bound results above are not an exact value.
3. The numerical `Nat.card (V ⧸ R)` global-index theorem and complete
   odd-primary/Smith presentation in Lean remain open. Existing external
   modular/determinant data are not silently promoted to that theorem.
4. Consequently `Nat.card (V ⧸ R) = Nat.card C` and the final conditional
   integer-kernel connector are not claimed by this component. The parent
   `hrows/hpi` interface remains the only acceptable shape for that connector.
5. No `rank_elkies28` claim is made, and proof-flow red nodes are not changed.
