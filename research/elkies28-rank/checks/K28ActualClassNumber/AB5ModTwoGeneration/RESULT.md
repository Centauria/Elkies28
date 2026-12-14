# AB5: real mod-two generation and the ordinary two-primary component

## 1. Mathematical statements

All declarations below are in namespace
`Elkies28.K28AB5ModTwoGeneration` in `proof/K28AB5ModTwoGeneration.lean`.
They use the actual objects `FullData.A`, `K28OrdinaryPresentation.ordinaryPi`,
`K28OrdinarySemanticCompat.ordinaryPiModTwo`,
`K28OrdinaryPresentation.ordinaryPrime`, and
`K28IntegralKernelObstruction.OrdinaryClassGroup28`.

The two hypotheses are:

```lean
(hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
(hgen  : Function.Surjective
  (K28OrdinarySemanticCompat.ordinaryPiModTwo
    K28OrdinaryPresentation.ordinaryPrime))
```

No `hpi` (integral surjectivity), presentation cardinality, integral kernel
exactness, class-number value, global index, odd-primary conclusion, hidden
dimension assumption, or GRH/ERH premise is used.

The module proves:

1. `ordinary_twoRank_eq_twenty_of_raw_relations_and_modTwo_surjective`:
   `ClassCount.twoRank OrdinaryClassGroup28 = 20`.
2. `hiddenDim_eq_zero_of_raw_relations_and_modTwo_surjective`:
   `K28HiddenCharacterBasis.hiddenDim = 0`.
3. `ordinaryTwoPrimaryMap_surjective_of_raw_relations_and_modTwo_surjective`:
   `Function.Surjective (K28AB2TwoPrimary.ordinaryTwoPrimaryMap hrows)`.
4. `ordinary_twoPrimary_exp_two_of_raw_relations_and_modTwo_surjective`:
   every element of `AddCommGroup.primaryComponent OrdinaryClassGroup28 2`
   is killed by `2`.
5. `ordinary_twoPrimary_card_of_raw_relations_and_modTwo_surjective`:
   `Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) = 2 ^ 20`.
6. `ordinary_twoPrimary_equiv_of_raw_relations_and_modTwo_surjective`:
   `AddCommGroup.primaryComponent OrdinaryClassGroup28 2 ≃+ (Fin 20 → ZMod 2)`.
7. `ordinary_classNumber_factorization_two_of_raw_relations_and_modTwo_surjective`:
   `(NumberField.classNumber K28Cubic.K).factorization 2 = 20`.
8. `ordinary_classNumber_two_pow_dvd_of_raw_relations_and_modTwo_surjective`:
   `2 ^ 20 ∣ NumberField.classNumber K28Cubic.K`.
9. `ordinary_classNumber_not_two_pow_succ_dvd_of_raw_relations_and_modTwo_surjective`:
   `¬ 2 ^ 21 ∣ NumberField.classNumber K28Cubic.K`.

Together (7)--(9) state the exact `2`-adic valuation of the real ordinary class
number: its factorization at `2` is exactly `20`. They do **not** claim that
the class number is a power of two or that the odd factor is one.

## 2. Proof mechanism

* (1) uses AB3's range-dimension theorem, `hgen` to replace the range by the
  top, and `TwoRankQuotient.finrank_quotient_range_eq_twoRank`.
* (2) is `K28HiddenDimension.hiddenDim_eq_zero_of_surjective hgen`.
* (3) first uses AB4's range identification to turn `hgen` into surjectivity of
  the actual presented mod-two map `twoPrimaryModTwo`. A private finite-group
  lemma shows that for an exponent-two source `P` and an additive map `i : P →+ C`
  whose mod-two reduction is surjective, every element of the two-primary
  component of `C` lies in the range of `i`. The proof sets `S = range i` and
  `T = 2C`; the surjectivity gives `C = S + T`, hence `2C = 2T` and, since
  `T` is finite, doubling on `T` is injective. Therefore `T` has no nonzero
  element killed by a power of two, so `T ∩ C₂ = 0`; writing `c = s + t` with
  `c ∈ C₂` and `t ∈ T` gives `t = 0`. This avoids any classification of finite
  abelian groups and uses `K28ActualModFourMath.literal_twoPrimary_card`.
* (4) follows from (3) and the already proved
  `K28AB2TwoPrimary.presented_twoPrimary_exp_two`.
* (5) combines (3) with AB4's injectivity `ordinaryTwoPrimaryMap_injective`
  and `literal_twoPrimary_card`: surjectivity gives the upper bound and
  injectivity the lower bound.
* (6) is `K28OddPrimaryClosure.elementaryAddEquivOfCard` applied to (4) and (5).
* (7) uses a private general finite-group lemma: the quotient of a finite
  additive group by its two-primary component has odd order. If `2` divided
  that order, Cauchy's theorem would give an element of order two in the
  quotient; lifting it to `c ∈ G` gives `2c` in the two-primary component,
  hence a power of two kills `c`, so `c` itself lies in that component, a
  contradiction. The factorization of the quotient order at `2` is therefore
  zero, and the factorization of `Nat.card G = Nat.card quotient * 2^n` gives
  `n`.
* (8) and (9) translate (7) through
  `Nat.prime_two.pow_dvd_iff_le_factorization` and
  `NumberField.classNumber_ne_zero`.

## 3. Files and verification

New proof module:

* `proof/K28AB5ModTwoGeneration.lean`

Independent audit:

* `research/elkies28-rank/checks/K28ActualClassNumber/AB5ModTwoGeneration/Audit.lean`

Build of the new module (fresh elaboration of the AB5 source, using existing
dependency oleans):

```text
.scratch/k28-ab5-build-03/build.log
RETURN_CODE=0
PEAK_JOB_BYTES=15349608448
ELAPSED_SECONDS=23.729
```

Command shape:

```text
python .../RunLimited.py --limit-mib 24576 --cpu-rate 20 --timeout-seconds 1800 \
  --log .scratch/k28-ab5-build-03/build.log -- \
  lean -j1 -s65536 -M14000 --root proof \
    -o .scratch/k28-ab5-build-03/K28AB5ModTwoGeneration.olean \
    proof/K28AB5ModTwoGeneration.lean
```

with `LEAN_PATH` containing, in order, the new output directory followed by
`.scratch/k28-ab4-build-08`, `.scratch/k28-ab3-build-05`,
`.scratch/k28-ab2-public-replay-01/build`, the historical literal and
four-assembly caches, and the `lake env` path.

The audit was compiled independently in a new directory:

```text
.scratch/k28-ab5-audit-01/audit.log
RETURN_CODE=0
PEAK_JOB_BYTES=14705713152
ELAPSED_SECONDS=19.585
```

It imports `K28AB5ModTwoGeneration` and `K28Audit.AxiomCheck`, then prints
signatures and raw `#print axioms` and runs `assert_axioms_only` for all nine
public declarations. Every printed dependency list contains only

```text
propext, Classical.choice, Quot.sound
```

No `sorry`, `admit`, `sorryAx`, `native_decide`, new axiom, or external oracle
is used.

## 4. Cache boundary and limitations

AB5 itself was elaborated from source in a fresh private output directory; its
dependencies were loaded from pre-existing oleans (AB4, AB3, AB2, the historical
literal/four-assembly caches, and `.lake`). This is therefore **not** a cold
build of the dependency tree. The audit independently imports the newly
produced AB5 olean but likewise reuses the compiled dependencies.

The results are conditional on the real all-row relation hypothesis `hrows`
and real mod-two generation `hgen`. They do not prove `hrows`, `hgen`, `hpi`,
`Nat.card Presented = 2^20`, integer kernel exactness, odd-primary triviality,
or the complete ordinary class number. In particular, `2^20` is the full
two-primary part of the real class number under these hypotheses, not the
whole class number.

## 5. Impact

This upgrades AB2's conditional two-primary structure so that its integer
surjectivity premise `hpi` is replaced by the genuine mod-two generation
premise `hgen`. It also supplies the exact `2`-adic valuation of the real
ordinary class number under the same two hypotheses, while leaving the odd
part and the integral presentation index completely open.
