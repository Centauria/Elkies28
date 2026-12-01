# DKSW semantic and non-vacuity audit (m11)

This is a bounded audit, **not** a proof of `DKSWDyadicUnits`, Theorem 2.4,
Fitting annihilation, or the existence of a Brumer–Stark unit.

## New checked conclusions

### 1. The literal endpoint has no live `n = 1` branch

`BaseCaseVacuity.lean` proves, for every number field `E` with `IsCMField E`
and `New.HasUnitSubStar E`,

```lean
2 ≤ Module.finrank ℚ (NumberField.maximalRealSubfield E)
```

and consequently that this finrank is not one.  The proof uses the existing
standard-axiom theorem `New.HasUnitSubStar.two_le_numInfPlaces` (whose proof in
`LatticeCovolumes.lean` uses the discriminant calculation and Minkowski bound),
the quadratic tower formula for `E / E⁺`, and
`finrank_eq_two_mul_card_infinitePlace`.

Therefore DKSW's cited classical `n = 1, F = Q` case cannot occur after the
literal endpoint's `HasUnitSubStar E →` premise is introduced.  This does not
change the paper's more general Theorem 1.1 and does not make a standalone
classical Stickelberger formalization less valid; it means that classical input
is not necessary for this stronger endpoint statement.

### 2. The actual layer group and prime orbit are not trivial

`LayerNonVacuity.lean` proves on the realized layer Galois group:

* `layerConjugation p E b ≠ 1`, also for `b = 0`;
* its square is one;
* the native sign map gives an explicit complex character whose value at
  complex conjugation is `-1`;
* if `P` has trivial stabilizer, then `layerConjugation p E b • P ≠ P`.

Thus trivial-group, empty-odd-character-family, and one-point-orbit shortcuts
are not valid models of the endpoint.

### 3. The smoothing-prime hypotheses are inhabited

`SmoothingNonVacuity.lean` proves for every number field `F` and bound `N` that
some finite place `q` lies above a rational prime `r > N`, with `r ∈ q` and
`2 ∉ q`.  For `N = [F:Q] + 1`, it derives exactly

```lean
∃ q : FinPlace F, (2 : 𝓞 F) ∉ q.asIdeal ∧
  ∀ r : ℕ, r.Prime → (r : 𝓞 F) ∈ q.asIdeal →
    Module.finrank ℚ F + 1 < r
```

using Euclid's theorem and `FinPlace.natCast_mem_iff_dvd`.  This is independent
of any DKSW or class-field hypothesis.

### 4. Complete-splitting Frobenius data are also inhabited

`SplitPremiseNonVacuity.lean` uses the already-proved existence form of
Chebotarev to construct, for every actual layer and every `q`, a finite place
`p ≠ q` with `2 ∉ p`, a closure place `A` over `p`, and

```lean
∃ σ ∈ layerKer 2 E b, IsFrob A p.q σ
```

These are the original complete-splitting data consumed by
`DyadicSplitStabilizer.layerQuotient_eq_one_of_smul_eq_of_isFrob_layerKer`.
The selected open set is the image of the cyclotomic kernel under the open
embedding `toGalPlus`, and the avoided finite set is `{q}` together with all
primes above two.  No annihilation or unit statement is used.

Together, items 3 and 4 rule out introduction-order vacuity in the `q,p`
premises.  They do not construct the unit.

## Trust and replay

All eleven new theorem declarations print only `propext`,
`Classical.choice`, and `Quot.sound` in their corresponding `.log` files.  The
first failed attempts are not retained as successful artifacts; final logs
contain no `sorryAx` or elaboration errors.

`replay.sh` uses only Lean 4.36.0, rebuilds the four audit files, and compiles
the sole previously missing source dependency
`Lib.General.NumberTheory.LatticeCovolumes`.  Its 66 other project dependencies
were already built.  A symlink overlay in m11 merges that one new artifact with
the existing project artifacts; no shared source/build file is changed and no
Lake closure build is run.  Compilation is serialized with the swarm lock.

The analytic endpoint modules `RibetLayerEuler`, `DyadicUnitStatement`, and
`DyadicLValueDictionary` remain outside this replay: compiling their recursive
closure would require 23 previously unbuilt internal modules.  The results
above use the same actual underlying layer, prime, and unit-hypothesis objects,
not redeclared versions of the endpoint.
