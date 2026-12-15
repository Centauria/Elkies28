# Direction A status (local/k28-odd-primary-index)

HEAD during this record: `fe373a34` (latest code commits include AB14
`b09ebcf1`, AB15 `a88749a2`, `0273321d`, AB16 `0a375812`, AB17
`ae3f9f41`, AB18 `bd170189`, AB19 `7c253b88`, AB20 `e8680a67`, and AB21
`6fbdddec`, AB22 `2c23b8fd`, AB23 `b590f88d`, AB24 `b1f7345f`, AB25
`7bd8c002`, AB26 `fff9e396`, and extensions `e83b64f2`, `eaf3cf0e`,
`fbfe2633`;
documentation commits `44e644a3`, `72156973`, `0b1576ff`, `3d606ea4`,
`e988f98b`, `0aa3f7c6`, `b4a53040`, `a77ae161`, `94caa989`, and
`58dc34b4` are also present).

## Completed Lean components

### A1 / AB3: actual mod-two relation kernel

`proof/K28AB3ModTwoExact.lean` proves, from the actual all-row relation
`hrows` alone:

- `fullDataModTwoRelations_le_ker_of_raw_relations`
- `ordinary_modTwo_range_finrank_eq_twenty_of_raw_relations`
- `ordinary_modTwo_kernel_finrank_eq_92618_of_raw_relations`
- `fullDataModTwoRelations_eq_ker_of_raw_relations`
- `modTwoQuotientEquivRange_of_raw_relations`

The proof combines `hrows`, the actual mod-two rank lower bound
`Elkies28.FinalProof.rank_ge_92618`, AB1's range dimension `20`, and
rank-nullity.  No `hpi`, `hgen`, integral kernel exactness, class number, or
global-index input is used.  Audit: `AB3ModTwoExact/Audit.lean`.

### A2 / AB4: actual two-primary splitting

`proof/K28AB4TwoPrimarySplit.lean` proves, from `hrows` alone:

- `range_twoPrimaryModTwo_eq_range_ordinaryPiModTwo_of_raw_relations`
- `twoPrimaryModTwo_injective`
- `twoPrimaryToOrdinary_injective`
- `ordinaryTwoPrimaryMap_injective`
- `exists_leftInverse_twoPrimaryToOrdinary`
- `twoPrimaryRetraction` and `twoPrimaryRetraction_leftInverse`
- `twoPrimarySplit : OrdinaryClassGroup28 ≃+ P_(2) × ker(retraction)`
- `ordinaryTwoPrimarySplit : OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) × ker(retraction)`

Audit: `AB4TwoPrimarySplit/Audit.lean`.

### A3 / AB5: ordinary two-primary structure under mod-two generation

`proof/K28AB5ModTwoGeneration.lean` proves, from `hrows` and
`hgen : Surjective (ordinaryPiModTwo ordinaryPrime)`:

- `ordinary_twoRank_eq_twenty_of_raw_relations_and_modTwo_surjective`
- `hiddenDim_eq_zero_of_raw_relations_and_modTwo_surjective`
- `ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective`
- `ordinary_twoPrimary_exp_two_of_raw_relations_and_modTwo_surjective`
- `ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective`
- `ordinary_twoPrimary_equiv_of_raw_relations_and_modTwo_surjective`
- `ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective`
- `ordinary_classNumber_two_pow_dvd_of_raw_relations_and_modTwo_surjective`
- `ordinary_classNumber_not_two_pow_succ_dvd_of_raw_relations_and_modTwo_surjective`

No `hpi` is used.  Audit: `AB5ModTwoGeneration/Audit.lean`.

### A4 / AB6: integral kernel from the presented cardinality

`proof/K28AB6IntegralKernel.lean` proves, from `hrows` and
`hcard : Nat.card Presented = 2 ^ 20`:

- `fullMatrixRelations_eq_ker_of_raw_relations_and_presented_card`
- `exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker` (with
  `d = ordCompl[2] (Nat.card Presented)`)

No `hpi`, `hgen`, or class-number equality is used.  Audit:
`AB6IntegralKernel/Audit.lean`.

### A5 / AB7–AB9: bridge to the accepted non-scalar aggregate

- `proof/K28AB7AggregateRows.lean` is verified: it imports
  `NonScalar.OrdinaryPiOn` and `K28ScalarAllIntervals` and proves
  `ordinaryRows_all_of_aggregate (hfull) : ∀ i, ordinaryPi (FullData.A i) = 0`.
  This source was elaborated fresh and independently audited.
- `proof/K28AB8AggregateConsumer.lean` is verified as a parameterized
  consumer: every public theorem takes
  `(hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)` explicitly; 22 raw
  axiom checks are all standard.
- `proof/K28AB9AggregateTerminal.lean` is written as the minimal terminal
  consumer importing
  `NonScalar.GeneratedAggregates.R000000R133640` and aliasing the
  unconditional versions of AB3–AB6 and AB5.  It is **not yet verified**
  because no `NonScalar.GeneratedAggregates.R000000R133640.olean` exists
  under `D:\Spaces\Lean`; B had active Lean shard build processes and, at the
  last check, 570 generated-shard oleans with no GeneratedAggregates olean.
  The terminal file must
  be elaborated and raw-audited only after that real olean exists.  No hrows
  or aggregate theorem is postulated.

### A6: global index and odd-primary interfaces

- `proof/K28PresentedIntegerCard.lean` (committed `99df8398`) proves the
  generic kernel bridge from an actual `IntegerColumnEvidence` and supplies
  sharded sparse-column/`SumPage` checking lemmas.
- `proof/K28SelectedMinorCard.lean` (committed `240e8eeb`) proves
  `presented_card_of_selected_minor_lt_two_pow_21` and the exact-cardinality
  variant; caveat: full unit-pivot reduction produces unimodular row
  combinations, not necessarily an original selected minor.
- `proof/K28AB11ExponentTwo.lean` characterizes
  `Nat.card Presented = 2^20` by every double lying in `fullMatrixRelations`,
  and gives a right-inverse interface.
- `proof/K28AB12PowerAnnihilator.lean` proves
  `Nat.card Presented = 2^20 * m` with `m` odd, power-of-two right-inverse
  equivalences, and the `hrows + hcard` equivalence between class number
  `2^20` and integral ordinary generation.
- `proof/K28AB16PresentationValuation.lean` proves unconditionally
  `(Nat.card Presented).factorization 2 = 20`,
  `2^20 ∣ Nat.card Presented`,
  `¬ 2^21 ∣ Nat.card Presented`, and
  `Nat.card Presented < 2^21 ↔ Nat.card Presented = 2^20`.
- External exploration of the 9,954-square implicit core generated by
  lifting `v2minor-inact.ops` is recorded in
  `K28GlobalIndex/ImplicitCore/STATUS.md`; it is not a Lean proof.  The
  dense 64-bit replay overflowed, but a completed 128-bit replay reached
  `nnz=98953980`, `abs1=25054`, `max_abs_bits=81`; the older 15,746 core,
  exact CRT receipts, and strict-bound receipts remain external.
- `proof/K28AB18KernelAndEquiv.lean` proves, from `hrows` alone, that the
  kernel of the actual presented map `Presented →+ OrdinaryClassGroup28` has
  odd cardinality.  Under `hrows` and `classNumber < 2^21`, it further proves
  surjectivity of the actual presented map, identifies the actual presented
  two-primary component with the whole ordinary class group, and gives the
  conditional cardinality decomposition
  `Nat.card Presented = 2^20 * Nat.card (ker presentedToOrdinary)`.
  It does not prove that the odd kernel is trivial.
- `proof/K28AB19ConditionalEquiv.lean` proves, under `hrows` and
  `classNumber < 2^21`, that the actual presented map is bijective iff
  `Nat.card Presented = 2^20`, that `Presented ≃+ OrdinaryClassGroup28` when
  the presented cardinality is `2^20`, that injectivity of the actual
  presented map is equivalent to `Nat.card Presented = 2^20`, that its kernel
  is trivial under the same condition, and that the actual two-primary
  retraction has trivial kernel.
- `proof/K28AB20OddCokernel.lean` proves, under `hrows` and `hgen`, that the
  quotient of `OrdinaryClassGroup28` by the range of the actual presented map
  has odd cardinality; under `hrows` alone it proves the exact identity
  `Nat.card Presented * Nat.card (C ⧸ range f) =
    Nat.card C * Nat.card (ker f)`; combining with AB18 gives that both the
  kernel and range quotient have odd cardinality under `hrows + hgen`.
  Audit: `AB20OddCokernel/Audit.lean`; all three public declarations use only
  `propext`, `Classical.choice`, `Quot.sound`.
- `proof/K28AB21ModTwoGenerationIff.lean` proves under `hrows` alone that
  actual `ordinaryPiModTwo` generation is equivalent to the actual presented
  map's range quotient having odd cardinality.  Audit:
  `AB21ModTwoGenerationIff/Audit.lean`; the public declaration uses only
  `propext`, `Classical.choice`, `Quot.sound`.
- `proof/K28AB22ClassNumberValuation.lean` proves under `hrows` alone the
  exact valuation identity
  `(Nat.card OrdinaryClassGroup28).factorization 2 =
    20 + (Nat.card (C ⧸ range presentedToOrdinary)).factorization 2`, and
  shows actual mod-two generation is equivalent to the real ordinary class
  number having exact `2`-adic valuation twenty.  Audit:
  `AB22ClassNumberValuation/Audit.lean`; all three declarations use only
  standard axioms.
- `proof/K28AB23ModTwoEquivalents.lean` proves under `hrows` alone that actual
  mod-two generation, `ClassCount.twoRank OrdinaryClassGroup28 = 20`,
  `hiddenDim = 0`, class-number valuation `20`, and
  `¬ 2^21 ∣ classNumber` are all equivalent; the
  `factorization 2 = 20 ↔ ¬ 2^21 ∣ classNumber` step is unconditional using
  the existing lower bound `2^20 ∣ classNumber`.  Audit:
  `AB23ModTwoEquivalents/Audit.lean`; all six declarations use only standard
  axioms.
- `proof/K28AB24RetractionKernel.lean` proves under `hrows` alone that
  `NumberField.classNumber K28Cubic.K =
    2^20 * Nat.card (twoPrimaryRetraction hrows).ker`, gives the exact
  factorization identity
  `(classNumber).factorization 2 =
    20 + (Nat.card (twoPrimaryRetraction hrows).ker).factorization 2`, and
  shows actual mod-two generation is equivalent to oddness of that actual
  retraction kernel.  Audit: `AB24RetractionKernel/Audit.lean`; all three
  declarations use only standard axioms.
- `proof/K28AB25ClassNumberStructure.lean` proves with **no**
  `hrows`/`hgen`/`hpi`/`hcard` hypothesis that
  `NumberField.classNumber K28Cubic.K = 2^20` alone forces `hiddenDim = 0`,
  `ClassCount.twoRank OrdinaryClassGroup28 = 20`, surjectivity of the actual
  `ordinaryPiModTwo`, exponent two in the actual ordinary class group,
  `OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2)`, and
  `Nat.card OrdinaryClassGroup28 = 2^20`.  The same six conclusions follow
  from `classNumber < 2^21` via AB14.  Audit:
  `AB25ClassNumberStructure/Audit.lean`; all twelve declarations use only
  standard axioms.
- `proof/K28AB26RowCombination.lean` extends the selected-minor interface to
  arbitrary integral row combinations.  It proves the quotient cardinal
  `Nat.card (OrdinaryCoordinates ⧸ relationsMatrix H) = H.det.natAbs`, gives
  row-membership/index criteria for a square matrix `H` and for any submodule
  `S ≤ fullMatrixRelations` with finite quotient of cardinal below `2^21`, and
  concludes `Nat.card Presented = 2^20`.  The exact-cardinality version is also
  proved.  The later extensions also produce the actual equivalence
  `Presented ≃+ (Fin 20 → ZMod 2)` from the same submodule or row-combination
  hypotheses.  All commits `fff9e396`, `e83b64f2`, `eaf3cf0e`, `fbfe2633`
  have independent audits; all audited declarations use only standard
  axioms.  No numerical `U` or `H` is supplied, so this is a target interface
  for a future unit-tape or Hermite-normal-form certificate, not a solution
  of A6.

Remaining A6 gap: a Lean-checkable integer certificate for the odd factor,
equivalently `Nat.card Presented < 2^21` (or an actual primitive relation plus
a strict selected-minor determinant bound).  External arithmetic reports
contain the numerical evidence (840 MB primitive q table, selected 92,638
square minor with 76,892 unit pivots, 15,746 core, external strict bound
`0 < |det B|/d < 2^21`, modular determinant receipts), but none of these is
formalized in Lean.  Full unit-pivot probes on the full/augmented matrix did
not produce a practical small certificate; do not claim A6.

### A7: conditional ordinary class number and generation

- `proof/K28AB10ClassNumber.lean`:
  - under `hrows + hcard + hpi`: `Presented ≃+ (Fin 20 → ZMod 2)`,
    `OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2)`,
    `Nat.card OrdinaryClassGroup28 = 2^20`, and
    `NumberField.classNumber K28Cubic.K = 2^20`;
  - under `hrows + hgen`: the actual retraction kernel has odd order and
    `classNumber = 2^20 * m` with `m` odd.
- `proof/K28AB13ClassNumberGeneration.lean`:
  `hrows + hgen + classNumber = 2^20` implies actual integral generation
  `Function.Surjective ordinaryPi`.
- `proof/K28AB14ClassNumberUpper.lean`:
  `classNumber < 2^21` implies `classNumber = 2^20` (unconditional lower bound
  `2^20 ∣ classNumber`), and under `hrows + hgen` implies integral
  generation.
- `proof/K28AB15ClassGroupStructure.lean`:
  `hrows + classNumber = 2^20` already yields
  `OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2)`; combined with AB14 this also
  holds under `hrows + hgen + classNumber < 2^21`.
  The latest extension `0273321d` further derives, from `hrows` and
  `classNumber = 2^20` (or `classNumber < 2^21`) alone, surjectivity of
  `twoPrimaryToOrdinary`, `ordinaryPiModTwo`, and then actual
  `ordinaryPi`; thus `hgen` is a consequence of the class-number upper
  bound rather than an extra assumption.
- `proof/K28AB17UpperBoundEndpoint.lean` packages the unified conditional
  endpoint under `hrows` and `classNumber < 2^21`: class number `2^20`,
  actual mod-two and ordinary generation, `OrdinaryClassGroup28 ≃+
  (Fin 20 → ZMod 2)`, two-rank twenty, `hiddenDim = 0`, and the actual
  two-primary surjectivity/exponent-two/cardinality/equivalence results.
  Audit: `AB17UpperBoundEndpoint/Audit.lean`; all eleven declarations use
  only `propext`, `Classical.choice`, `Quot.sound`.

Audit files for AB10–AB26 are in their respective research directories.
Every listed terminal declaration was checked with `#print sig`,
`#print axioms`, and `assert_axioms_only`; all show only
`propext`, `Classical.choice`, `Quot.sound`.

### Cross-branch check AB27: unconditional hiddenDim from E

`research/.../AB27EHiddenDim/Integration.lean` combines E's
`Elkies28.RouteE.hgen_routeE_unconditional` (E HEAD
`17065de78a56ba0d20a7b5306f5c1b124f4c0e58`, `RouteE/OAIERH.olean`) with
the A-side `K28HiddenDimension.hiddenDim_eq_zero_of_surjective` and proves

```lean
theorem k28_hiddenDim_eq_zero_unconditional :
    Elkies28.K28HiddenCharacterBasis.hiddenDim = 0
```

using no `hrows` and no residual `hgen` hypothesis.  The scratch audit
`.scratch/k28-e-hgen-02/audit2.log` returned RC 0 and both
`hgen_routeE_unconditional` and `k28_hiddenDim_eq_zero_unconditional` show
only `[propext, Classical.choice, Quot.sound]`.  The check is deliberately
not in `lakefile.toml` yet because `RouteE.OAIERH` is not part of A's
public dependency closure; the four core definitions used by E match A's
git blobs (`K28OrdinarySemanticCompat`, `K28OrdinaryPresentation`,
`K28Cubic`, and the audit module).  This gives `hiddenDim = 0`
unconditionally once E is publicly integrated; it does not solve the
remaining A5/A6/A7 inputs.

## Coordination update (2026-12-15)

- B (read-only) is at HEAD `52319183`; its
  `NonScalar/GeneratedShards` olean count was observed fluctuating during
  rebuilds and reached 1202 with 8 active shard-build processes at the last
  check.  There is still no `NonScalar/GeneratedAggregates` olean, so the A5
  terminal AB9 still cannot be elaborated.  Do not duplicate B's shard closure
  or compete for memory.
- E (read-only) is at HEAD `17065de78a56ba0d20a7b5306f5c1b124f4c0e58` and
  reports an unconditional mod-two generation theorem
  `Elkies28.RouteE.hgen_routeE_unconditional` (all six declarations reported
  standard-axiom audited in E's tree).  This result is not merged into A and
  no E source was modified or imported by committed A modules.  The AB27
  scratch check above verifies `hiddenDim = 0` from it using only the three
  standard axioms; it is not part of A's normal `lake build` until E is
  publicly integrated.  It does **not** supply A5's `hrows` or A7's numerical
  `classNumber < 2^21` (or `hcard`/`hpi`), so A6/A7 remain open.

## Remaining global gaps

1. A5 terminal: verify AB9 after the accepted aggregate olean and its closure
   exist; do not fake the aggregate theorem.
2. A6: produce a kernel-checkable global-index certificate (or equivalent
   right-inverse/selected-minor/submodule bound) proving
   `Nat.card Presented = 2^20`.
3. A7: obtain the class-number upper bound `classNumber < 2^21` (or `hpi` and
   `hcard`) and the still-unmerged `hrows` public integration; with the new
   AB15 theorems `hgen` is derived from `classNumber < 2^21`, and AB14/AB15
   turn `hrows + classNumber < 2^21` into the ordinary class number and
   structure.
   AB25 additionally shows that `classNumber < 2^21` alone, without `hrows`,
   determines `hiddenDim`, the two-rank, mod-two generation, exponent two,
   and the actual ordinary class group as `(Fin 20 → ZMod 2)`.

All source updates from this work are local commits on
`local/k28-odd-primary-index`; no remote push was made.
