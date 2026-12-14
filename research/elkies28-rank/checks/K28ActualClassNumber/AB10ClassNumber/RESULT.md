# AB10: conditional ordinary class number and the odd retraction kernel

## 1. Mathematical statements

All declarations are in namespace `Elkies28.K28AB10ClassNumber` in
`proof/K28AB10ClassNumber.lean`. They concern the actual objects
`FullData.A`, `K28OrdinaryPresentation.ordinaryPi`,
`K28AB2TwoPrimary.presentedToOrdinary`, `OrdinaryClassGroup28`,
`K28AB4TwoPrimarySplit.twoPrimaryRetraction`, and
`NumberField.classNumber K28Cubic.K`.

```lean
(hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
(hcard : Nat.card Presented = 2 ^ 20)
(hpi   : Function.Surjective K28OrdinaryPresentation.ordinaryPi)
(hgen  : Function.Surjective
          (K28OrdinarySemanticCompat.ordinaryPiModTwo
            K28OrdinaryPresentation.ordinaryPrime))
```

Under `hrows` and `hcard` alone:

1. `presentedEquivTwoPowOfCard`:
   ```lean
   Presented ≃+ (Fin 20 → ZMod 2)
   ```
2. `presentedToOrdinary_injective_of_raw_relations_and_presented_card`:
   ```lean
   Function.Injective (K28AB2TwoPrimary.presentedToOrdinary hrows)
   ```

Under `hrows`, `hcard`, and `hpi`:

3. `presentedEquivOrdinaryOfRawRelationsCardSurjective`:
   ```lean
   Presented ≃+ OrdinaryClassGroup28
   ```
4. `ordinaryClassGroup_equiv_twoPow_of_raw_relations_card_surjective`:
   ```lean
   OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2)
   ```
5. `ordinaryClassGroup_card_eq_two_pow_twenty_of_raw_relations_card_surjective`:
   ```lean
   Nat.card OrdinaryClassGroup28 = 2 ^ 20
   ```
6. `ordinary_classNumber_eq_two_pow_twenty_of_raw_relations_card_surjective`:
   ```lean
   NumberField.classNumber K28Cubic.K = 2 ^ 20
   ```

Under `hrows` and `hgen` only (without `hpi` or `hcard`):

7. `ordinaryTwoPrimaryRetraction_ker_odd_of_raw_relations_and_modTwo_surjective`:
   ```lean
   Odd (Nat.card (K28AB4TwoPrimarySplit.twoPrimaryRetraction hrows).ker)
   ```
8. `ordinary_classNumber_eq_two_pow_twenty_mul_odd_of_raw_relations_and_modTwo_surjective`:
   ```lean
   ∃ m : ℕ, Odd m ∧ NumberField.classNumber K28Cubic.K = 2 ^ 20 * m
   ```

The last theorem is a conditional exact 2-adic valuation statement with an
explicit odd cofactor; it does not prove `m = 1`.

## 2. Proof mechanism

* `presentedEquivTwoPowOfCard` uses
  `K28ActualModFourMath.literal_twoPrimary_card`,
  `AddSubgroup.eq_top_of_card_eq`, and
  `K28ActualModFourMath.literal_twoPrimary_equiv`. With `hcard`, the
  two-primary component of `Presented` is the whole group.
* `presentedToOrdinary_injective_of_raw_relations_and_presented_card` applies
  AB6's `fullMatrixRelations_eq_ker_of_raw_relations_and_presented_card` to
  its kernel characterization. Concretely, if `presentedToOrdinary hrows x =
  presentedToOrdinary hrows y`, the difference lifts to a coordinate vector
  `v`; AB4's `presentedToOrdinary_mkQ` turns the kernel membership of `v`
  into AB6 exactness, and `Submodule.Quotient.mk_eq_zero` yields `x = y`.
* The four class-group statements under `hpi` use
  `AddEquiv.ofBijective` with injectivity from the previous theorem and
  surjectivity from `hpi` through AB2's presentation comparison. The class
  number statements then rewrite with
  `K28AnalyticClassNumber.natCard_ordinaryClassGroup` and use
  `K28AB4TwoPrimarySplit.ordinaryTwoPrimarySplit`.
* For the odd retraction kernel, suppose `2` divided
  `Nat.card (twoPrimaryRetraction hrows).ker`. Cauchy's theorem and
  `exists_prime_addOrderOf_dvd_card` produce a nonzero element `x` of order
  two in the retraction kernel. Its image `xC` lies in the actual two-primary
  component `primaryComponent OrdinaryClassGroup28 2` (indeed `2 • xC = 0`).
  AB5's `ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective`
  lifts `xC` to `y` in `primaryComponent Presented 2`. Applying the actual
  retraction gives `r xC = y` while `x` lies in `r.ker`, so `y = 0` and
  therefore `xC = 0`, contradicting `x ≠ 0`. Hence the kernel order is odd.
* The final odd-cofactor theorem rewrites
  `K28AB4TwoPrimarySplit.ordinaryTwoPrimarySplit hrows` as
  `OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) × D`, where
  `D = (twoPrimaryRetraction hrows).ker`, and computes the cardinality of a
  product. The `Fin 20 → ZMod 2` cardinality is `2^20`.

## 3. Files and verification

New proof module:

* `proof/K28AB10ClassNumber.lean`

Independent audit:

* `research/elkies28-rank/checks/K28ActualClassNumber/AB10ClassNumber/Audit.lean`

Fresh source build:

```text
.scratch/k28-ab10-build-02/build.log
RETURN_CODE=0
PEAK_JOB_BYTES=15343853568
ELAPSED_SECONDS=38.833
```

Command shape:

```text
python .../RunLimited.py --limit-mib 24576 --cpu-rate 20 \
  --log .scratch/k28-ab10-build-02/build.log -- \
  lean -j1 -s65536 -M14000 --root proof \
    -o .scratch/k28-ab10-build-02/K28AB10ClassNumber.olean \
    proof/K28AB10ClassNumber.lean
```

The LEAN_PATH began with the fresh output directory and then loaded the
pre-existing AB2--AB6 olean caches
(`.scratch/k28-ab2-public-replay-01/build`,
`k28-ab3-build-05`, `k28-ab4-build-08`, `k28-ab5-build-03`,
`k28-ab6-build-02`), the historical literal and four-assembly caches
(`k28-odd-primary-index/literal-fresh-20261211-021215-611/build`,
`k28-odd-primary-index/four-assembly-20261211-014326-441/split`), and the
`lake env` base path.

Independent audit:

```text
.scratch/k28-ab10-audit-01/audit.log
RETURN_CODE=0
PEAK_JOB_BYTES=14706102272
ELAPSED_SECONDS=19.431
```

The audit imports `K28AB10ClassNumber` and `K28Audit.AxiomCheck`, prints all
eight signatures and `#print axioms` outputs, and runs
`assert_axioms_only` on all eight declarations. Every printed dependency list
is exactly

```text
propext, Classical.choice, Quot.sound
```

No `sorry`, `admit`, `sorryAx`, `native_decide`, new axiom, or external oracle
is used. The first failed build `.scratch/k28-ab10-build-01` had only
transitive `sorryAx` pollution from failed proof terms; after correcting the
four proof steps and removing the extra `norm_num`, the fresh build has no
`sorryAx`.

## 4. Cache boundary and limitations

The AB10 source was elaborated fresh in a new private output directory. Its
imports were loaded from existing oleans (AB2--AB6, the historical literal and
four-assembly caches, and `.lake`); this is not a cold build. The independent
audit imports the newly produced AB10 olean but reuses the same pre-built
dependency tree.

The class-number equality `2^20` is conditional on all three of `hrows`,
`hcard`, and `hpi`. The stronger odd-cofactor form uses only `hrows` and
`hgen`, but leaves the odd factor `m` undetermined. Neither the presented
cardinality nor integral surjectivity `hpi` is proved here; A6 remains open.
The last theorem in particular does not imply that the odd factor is trivial
and must not be quoted as an unconditional class-number computation.

## 5. Impact

AB10 packages the A7 endpoint as a clean conditional theorem: once the
all-row relation theorem, the presentation cardinality, and integral
generation are available, the actual ordinary class number is `2^20`.
Separately, it shows from the currently targeted mod-two generation
hypothesis alone that the actual retraction kernel is odd, giving the honest
decomposition

```text
OrdinaryClassGroup28 ≃+ (Fin 20 → ZMod 2) × D,   Odd (Nat.card D).
```

Thus the remaining class-number uncertainty is isolated in the odd factor
`D`, and the exact 2-adic valuation is already controlled by AB5/AB10. The
module also closes the A7 conditional deliverables without weakening any
hypothesis or postulating an odd-primary bound.
