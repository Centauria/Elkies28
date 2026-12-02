# Multiple-orbit dyadic-minus deletion and exact one-real residual transport

This direction produced two independent, genuinely new checked components. It
**does not** identify `selRep` with the covariant Ritter–Weiss cone, complete the
fully-marked to one-real bridge, produce the general `hfit`, normalize `haw`, or
construct a DKSW unit.

## A. Finite-chain Selmer deletion after dyadic-minus base change

`DyadicMinusMultipleOrbitDeletion.lean` imports freshly rebuilt exact copies of
accepted R39/R41/R43 from `deps/`.

The lemma
`DKSW.SelmerDeletion.span_prod_sub_one_eq_span_prod_one_sub_inv`
proves, for every commutative `ℤ[G]`-algebra `R'`,

```text
span {∏ k, algebraMap ([σ k] - 1)}
  = span {∏ k, (1 - algebraMap [(σ k)⁻¹])}.
```

The proof is by induction on the finite chain. Each step uses the explicit
unit multiplier from R43 and `Ideal.span_singleton_mul_span_singleton`; it
performs no division or cancellation.

The main ideal identity
`fitt_baseChange_initialSel_eq_terminalSel_mul_span_inverseEulerProd`
combines R41's genuine finite linked-orbit integral Fitting identity with
`New.Selmer.fitt_baseChange` on every actual Selmer module. It proves

```text
Fitt_R' (R' ⊗ Sel(S 0,T))
  = Fitt_R' (R' ⊗ Sel(S n,T)) * span {∏ k, (1 - algebraMap [(σ k)⁻¹])}.
```

The same genuine square presentation of each smaller Integral Selmer module,
stability, transitivity, cyclic-stabilizer, and finiteness hypotheses remain
visible. No short exact sequence is tensored and no flatness is asserted.

The member theorem
`exists_mem_fitt_baseChange_terminalSel_of_mem_fitt_initialSel`
takes **any** `θ : R'` in the initial base-changed Fitting ideal and returns a
genuine terminal member `δ` with

```text
δ * ∏ k, (1 - algebraMap [(σ k)⁻¹]) = θ.
```

It therefore does not require an integral lift of `θ`.
`exists_mem_fitt_dyadicMinus_terminalSel_of_algebraMap_mem_fitt_initialSel`
specializes this to the actual `minusGroupRing ℤ_[2] G c` and to the normalized
R32-style `algebraMap` input shape. The output remains a terminal Fitting
member on the actual dyadic-minus tensor Selmer module, with the entire
Frobenius/sign product and all linked-orbit hypotheses intact.

## B. Roster reindexing and exact residual replacement on one-real local data

`OneRealPlaceReindex.lean` develops a separate exact module-comparison package.

* `localGlobalNablaReindexEquiv` transports a genuine `Nabla
  (localGlobalSquare ...)` along an equivalence of local rosters. The proof
  explicitly supplies the induced Tate-square maps to `nablaReindexEquiv`; it
  does not infer an equivalence from a determinant.
* `oneRealOrbit_unique` proves every exceptional orbit in the empty-finite,
  `archFiber F w` roster is the distinguished orbit.
  `oneRealIndexEquiv` gives its equivalence with `Unit`.
  `markedArchPlace_oneRealOrbit` proves that the restricted roster's chosen
  representative is literally `.inr w`, not merely a conjugate with an
  unidentified local module.
* `range_localizedResidualCoefficient_ray` proves that the native localized
  residual coefficient and R32's one-real ray coefficient have exactly the
  same range. After applying `residualCoefficient_range` to both sides, the
  only remaining modulus conversion is the true empty-Finset/empty-Set input.

The central residual theorem `oneRealResidualNablaEquiv` is an actual
`ℤ[G]`-linear equivalence

```text
Nabla (oneRealNativeSquare w q) ≃ₗ[ℤ[G]]
  Nabla (oneRealFundamentalSquare w q).
```

Both squares use the genuine global/local fundamental cocycles and unit
roster. The source has `localizedResidualCoefficient`; the target is literally
the R32-style `AssembledModule` with `rayResidualCoefficient w q`. The proof
uses `assembledEquivOfResidualRange` and the preceding exact range equality,
not a module manufactured from a matrix and not a heterogeneous assertion
about unrelated residual coefficient maps.

Consequently,
`fitt_oneRealNative_eq_fitt_oneRealFundamental`
proves equality of the corresponding integral Fitting ideals under explicit
commutativity and finiteness hypotheses.
`fitt_baseChange_oneRealNative_eq_fitt_oneRealFundamental`
gives the equality again over an arbitrary commutative `ℤ[G]`-algebra using
`New.Selmer.fitt_baseChange` on both sides. `Inspect.lean` contains their fully
expanded signatures.

### Precise residual boundary of this component

This is an exact **residual-replacement** equivalence on the same Unit-indexed
local arithmetic data. The attempted stronger transport from a marked chosen
representative to the canonical Unit square encountered genuinely dependent
roster/Fintype data and was not retained. In particular, this result does not
claim that R25's marked cone is the canonical one-real module, nor that R39's
`selRep` is an `AssembledModule`. It joins the deletion component only at the
level of common goals, not by asserting an unproved arithmetic identification.

Accordingly, this checkpoint produces no nonsplit covariant Fitting source,
no fully-signed normalized selected-prime `haw`, no full-dual member and no
unit. It is not a proof of `DKSWDyadicUnits`, Strong Brumer–Stark, or ERH.

## Verification and source policy

`replay.sh` pins Lean `4.36.0`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`. It uses the locked source root
`.scratch/dk-sw-layer-36/source`, `-R` on each actual Lean source root, and
`flock` on `.scratch/dk-sw-layer-36/compile.lock`.

Accepted `.olean` files were not present in the coordinator directories. The
replay therefore freshly recompiles exact source copies of R39, R41, R43 from
`deps/`, then the two new modules and `Inspect.lean`. This is fresh source
verification, not reuse of accepted caches.

The audit checks 39 axiom reports: 15 from the three accepted dependency
sources, 12 in the two new source builds, and the 12 new declarations repeated
in `Inspect.lean`. Every report must be contained in `{propext,
Classical.choice, Quot.sound}`. The script rejects compilation failures,
`sorryAx`, placeholders, custom axioms, `native_decide`, `opaque`, and `unsafe`.
`Sources.sha256` records all new and reused sources, and
`build/compile-times.log` and `build/source-revision.txt` give the complete
replay metadata.
