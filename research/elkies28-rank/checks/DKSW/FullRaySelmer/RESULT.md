# Full-ray dual Fitting transfer from the actual Selmer module (R49 candidate)

## Outcome

This direction gives an arithmetic replacement for R48's square-presentation
premise.  It constructs, on the actual integral Selmer module, a projection to
the literal full `Q/Z` contragredient of `fullRayClassRepresentation`, proves
that its Away(2) minus-ring base change is surjective, and transfers normalized
Fitting membership to that exact full-dual module.  It also identifies the
integral minus quotient with the actual `Sel.Minus` module underlying the
cyclic-layer `D.selmer`, including its generator action.

No square presentation of the ray-class group is asserted or used.

Let `G = RibetLayerGroup ℓ E b`, let `c` be its conjugation, and let
`R = Localization.Away 2[G]/(1+c)`.  The main theorem
`DKSW.FullRaySelmer.fitt_selmer_le_fullRayDual` proves

```text
Fitt_R (R ⊗[Z[G]] SelRep.asModule) ≤
  Fitt_R (R ⊗[Z[G]] fullRayClassRepresentation.contragredient.asModule).
```

Here `SelRep` is the genuine raw `Sel H (placesDividing H ℓ)
(layerPlacesAbove ℓ E b q)` with its full layer-group representation through
`layerPrimeStab`.  The full-dual target is exactly the AwayTwo/R48 object,
not a bounded character module or a replacement module.

Consequently,
`mem_fitt_fullRayDual_of_normalized_selmer` takes the premise

```lean
algebraMap ℤ[G] R (groupRingInvolution ℤ G θ) ∈
  New.Selmer.fitt R (R ⊗[ℤ[G]] (SelRep q).asModule)
```

to exactly the same member in the literal full-dual Fitting ideal.  The
inverse-Stickelberger representative is not silently changed.  Its companion
`one_tmul_fullRayClass_of_normalized_selmer` applies the unchanged R23 consumer
and proves the exact existing AwayTwo tensor-zero relation on original full
ray classes.

## New arithmetic and proof components

1. **Actual layer-group Selmer representation.** `layerPrimeStab` embeds the
   realized layer automorphisms into the prime stabilizer already used by the
   Selmer library. `selmerRepresentation` is the induced full-group raw Selmer
   representation.
2. **Finite-modulus/full-dual character dictionary.** A positive modulus from
   the real `exists_exponent` theorem is used to descend finite ray characters
   through principal divisors and identify them with the full `Q/Z` dual via
   the accepted R48 comparison. `rayClassCharacterToDualQZ_surjective` proves
   this dictionary is onto.
3. **Group-ring linear class projection.** `fullRayClassProjLinear` is a genuine
   `Z[G]`-linear map from the actual raw Selmer module to the full ray dual.
   Its basis compatibility is computed on representatives of the actual ray
   quotient, using `classProj_smul` and the literal full-ray action.
4. **The key `(1-c)` preimage formula.** For every full-dual character `f`,
   `exists_fullRayClassProj_sub_conj` constructs `x` in the actual raw Selmer
   module with
   `fullRayClassProjLinear q x = f - (MonoidAlgebra.of ℤ G c) • f`.
   The proof uses the existing class projection identity
   `χ ↦ χ - charAct(c) χ`, not an odd-prime assumption.
5. **Surjectivity at every layer prime, including two.** In the minus dual,
   `[f-cf] = 2[f]`.  Since two is a unit in `Localization.Away 2`, the genuine
   coefficient comparison `fullRayClassProjCompare_surjective` is surjective.
   `fullRayClassProjBaseChange_surjective` gives the same conclusion over the
   full minus coefficient ring. This removes the old `ℓ ≠ 2` obstruction to
   this transfer, rather than bypassing it with a formal declaration.
6. **Fitting transfer and finite generation.** The Fitting inclusion is the
   direct surjection theorem, not an inference from annihilation to Fitting
   membership. `selmer_moduleFinite_int` uses the actual arithmetic `Sel.finite`
   theorem and supplies the source finite-generation instance.
7. **Literal `D.selmer` underlying-module identification.**
   `selmer_normImage_eq_plusRange` identifies the representation norm image
   with the real Selmer plus range. `selmerMinusEquiv` is the induced integral
   equivalence with the actual `Sel.Minus`. `selmerMinusEquiv_generator` shows
   that the layer generator action becomes precisely the endomorphism used in
   `LayerRibetDatum.selmer`.

## Scope: what this does not prove

- The normalized Fitting member on `SelRep` remains a premise. This work does
  **not** produce the fully marked generalized-Ribet element, `ConeArithmetic`,
  a cusp congruence, or a compact Hida–Wiles family.
- It does not construct the full-ray class square presentation required by R48;
  it gives a different, proved Selmer-to-full-dual route.
- `selmerMinusEquiv` is an integral underlying-module/action identification. It
  does not identify the source with R32's one-real `AssembledModule`, normalized
  dyadic lift, or a covariant cone, and it does not perform marked-place
  deletion or the second norm-weighted Euler factor.
- No `h₂`, selected-prime normalized `haw`, normalized selected-prime unit, or
  `ERHLiteratureInputs.DKSWDyadicUnits` conclusion is claimed. The AwayTwo
  consequence is conditional on the displayed Selmer Fitting premise.
- It does not prove R38-style annihilation, a covariant full-ring ray-class
  Fitting member, an ERH statement, or an Elkies28/rank conclusion.

## Verification

Run `bash replay.sh` from this directory. The successful clean replay rebuilt
all seven retained dependency modules from source into `replay-build/olean`,
then rebuilt `FullRaySelmer` and `Inspect`; no retained `.olean` cache was used.
The replay completed in 68 seconds and finished with:

```text
M8_FULL_RAY_SELMER_REPLAY_OK: 14 principal reports, standard axioms only.
```

Every one of the 14 `#print axioms` reports contains exactly
`propext`, `Classical.choice`, and `Quot.sound`. The expanded signatures are in
`replay-build/logs/Inspect.log`. No `sorry`, `admit`, custom axiom,
`native_decide`, `opaque`, or `unsafe` occurs in the new sources. Every source
root was compiled with `-R`; every compilation used the shared
`.scratch/dk-sw-layer-36/compile.lock`, Lean 4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`.

Files:

- `FullRaySelmer.lean`: the complete construction and proofs;
- `Inspect.lean`: expanded signatures and 14 axiom reports;
- `replay.sh`, `replay.log`, `replay-full.stdout.log`: clean replay and receipt;
- `replay-build/logs/`: all accepted/new compilation logs and timings;
- `sources.sha256`, `replay-lean-path.txt`: hashes and exact search path.
