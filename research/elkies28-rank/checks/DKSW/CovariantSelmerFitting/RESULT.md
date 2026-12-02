# Covariant full-layer Selmer Fitting member (m6)

## Result

This is a new conditional generalized-Ribet producer on the **actual**
`LayerRibetDatum.selmer`, not a replacement ray-class module. It is not a
proof of `DKSWDyadicUnits`, a normalized `hfit`, `h₂`/`haw`, a full-dual
member, or a unit construction.

The accepted R44 theorem ends with

```
D.polynomial ∈ Fitt(Zp[X], D.selmer) ⊔ (X ^ D.order - 1).
```

The new file `sources/CovariantSelmerFitting.lean` turns that quotient statement
into covariant group-ring Fitting membership by actual base change. There is
no flatness, determinant cancellation, split-layer, or odd-prime hypothesis.

### New declarations

1. `DKSW.CovariantFitting.mem_fitt_baseChange_of_mem_sup_ker` is the general
   kernel/base-change lemma: if `f : R →+* R'`, then membership in
   `Fitt_R(M) ⊔ ker f` maps to membership in `Fitt_R'(R' ⊗[R] M)`.
   The proof uses only `fitt_baseChange`, additivity, and the definition of
   the kernel.

2. `LayerRibetDatum.thetaSharp_mem_fitt_groupRing_baseChange_of_classical`
   proves, at every coefficient prime `p`, including `2`,
   ```
   D.thetaSharp ∈ Fitt_B(B ⊗[Zp[X]] D.selmer)
   ```
   where `B = Zp[(cyclotomicCharMod Ω (p^b)).range]` and the polynomial
   algebra structure sends `X` to `D.generator`.

3. `selmerCoefficientMap` composes that evaluation with the inverse of the
   established full-layer minus-ring/cyclic-group-ring equivalence. Its
   kernel is exactly the displayed cyclicity ideal.

4. `selmerCoefficientMap_polynomial_eq_inv_dkClassWord` pins the orientation:
   the mapped polynomial is the **involuted** integral class word
   `groupRingInvolution ℤ G (dkClassWord D)`, not the uninvoluted one.

5. `minusEquiv_inverseClassTheta_two` is a separate dyadic orientation check:
   the raw `inverseClassTheta b D.coeff` maps to
   `groupRingInvolution D.thetaSharp`, not to `D.thetaSharp`. This is an
   explicit obstruction to substituting the new member for R40/R47's word.

6. `inv_dkClassWord_mem_fitt_fullMinusRing_baseChange_of_classical` concludes
   ```
   algebraMap ℤ[G] Rminus (groupRingInvolution ℤ G (dkClassWord D))
     ∈ Fitt_Rminus(Rminus ⊗[Zp[X]] D.selmer)
   ```
   with `Rminus = minusGroupRing Zp G c`. This is the desired kind of genuine
   covariant full-layer arithmetic element on a literal base-changed Selmer
   module. The additional `HasUnitSubStar E` hypothesis is used only for the
   existing analytic class-word/sharp-element dictionary.

The deep generalized-Ribet inputs are unchanged and explicit in both main
signatures: `ConeArithmetic`, cofinal tame cusp congruences, and
`StabilizedClassicalInput`. The proof constructs neither those inputs nor the
ordinary Hida families they abstract. Nonsplit layers are not excluded.

## Deliberate boundary

The output module is still the actual **Selmer** base change. It is not
identified with R32's one-real `AssembledModule` or with R48's
`fullRayClassRepresentation`. No square presentation is manufactured. The
involuted `dkClassWord` is not silently replaced by the uninvoluted
`inverseClassTheta` used in R40/R47, and no `2^(n-1)` normalization is asserted.
Thus this result cannot yet instantiate R47/R48 or produce `haw`.

## Reuse and replay

Run `bash replay.sh` from this directory.

The script pins and checks Lean `4.36.0` (`611c117b`), Mathlib `fc4f59e5`,
DedekindZeta `15f9d0d3`, uses the retained
`.scratch/dk-sw-layer-36/source` environment, passes `-R` for both source
roots, and serializes all Lean invocations with the shared `compile.lock`.
It rebuilds the two byte-identical R44 sources, the new implementation, and
an expanded-signature inspection module. The pinned
`New.LiteratureInputs.BrumerStarkTheta` orientation dictionary and other
upstream `.olean` files are reused from the layer-36 cache; they are not
claimed to have been rebuilt in this run. (A partial locally rebuilt `New/`
directory would also interfere with Lean's namespace lookup.)

`logs/CovariantSelmerFitting.log` and `logs/Inspect.log` contain eight principal
axiom reports each. Every report is restricted to `propext`,
`Classical.choice`, and `Quot.sound`. `logs/sources.sha256` records the new
sources, the rebuilt R44 sources, and the cached retained orientation source.
