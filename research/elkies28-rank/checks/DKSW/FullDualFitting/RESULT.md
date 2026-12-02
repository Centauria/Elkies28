# Full-dual Fitting transfer through a genuine square presentation

## Outcome

This direction proves a new, axiom-clean connection between covariant Fitting
members on the actual integral DKSW ray-class module and the **full**
`Q/Z`-contragredient Fitting premise used by R23/AwayTwo. It is a conditional
interface reduction, not a construction of the Brumer–Stark element and not a
proof of `DKSWDyadicUnits`.

For the actual module
`DKSW.AwayTwo.Layer.fullRayClassRepresentation`, let `M` be its representation
as a `Z[G]`-module, `V = M →+ Q/Z` with the genuine contragredient action,
`R = Z[1/2][G]/(1+c)`, and suppose given a square presentation

```lean
A : Matrix ι ι ℤ[G]
e : M ≃ₗ[ℤ[G]] ((ι → ℤ[G]) ⧸ LinearMap.range A.toLin')
```

and a covariant member `algebraMap θ ∈ fitt R (R ⊗[Z[G]] M)`. The theorem
`DKSW.FullDualFitting.Layer.mem_fitt_fullRayDual_of_mem_fitt_fullRayClass_of_square`
proves

```lean
algebraMap ℤ[G] R (groupRingInvolution ℤ G θ) ∈
  New.Selmer.fitt R (R ⊗[ℤ[G]] V).
```

The companion
`one_tmul_fullRayClass_of_covariant_fitt_square` passes that exact premise to
the unchanged R23 consumer and proves, for every `x : M`,

```lean
(1 : Z[1/2]) ⊗ₜ[ℤ]
  (Submodule.Quotient.mk (θ • x) : M ⧸ normImage c M) = 0.
```

The exponent used for finite duality is the genuine `AddMonoid.exponent M`;
there is no bounded-depth character condition. Tensor-finiteness instances,
the square presentation, and the covariant member are all visible hypotheses.

## New mathematical/proof components

1. **Finite `ZMod d` versus full `Q/Z` duality.** `FullDualFitting.lean`
   constructs `linearDualQZEquiv` from the `d`-torsion condition and then
   `pontryaginDualEquivQZ`, a `Z[G]`-linear equivalence between the transpose
   library's `PontryaginDual` and AwayTwo's literal `Q/Z` contragredient.
   Basis scalars are checked explicitly: the twist by group-ring inversion is
   inverse precomposition.
2. **Inversion on the minus ring.** `MinusInvolution.lean` descends the
   group-ring inversion to `Z[1/2][G]/(1+c)` (in fact to the same quotient over
   any commutative coefficient ring) and proves compatibility with the
   integral scalar map. This retains the required `#` sign.
3. **Actual full-dual Fitting membership.** The existing transpose theorem is
   transported through the new `Q/Z` equivalence and Fitting base change.
   This is stronger than annihilation: its conclusion is membership in the
   exact full-dual Fitting ideal consumed by AwayTwo.
4. **Literal ray-class specialization and consumer check.**
   `LayerFullDualFitting.lean` uses the actual finite divisor ray-class module,
   not an abstract replacement or bounded quotient, and closes the existing
   AwayTwo tensor-zero consequence.

## Precise scope and remaining work

- No square presentation is constructed for the general ray class group, and
  no Stickelberger/covariant Fitting member is constructed. Supplying these
  for the normalized analytic element remains the new residual input.
- R38 is not invoked. Nothing here upgrades its characterwise annihilation to
  Fitting membership, and nothing identifies annihilation with a full-dual or
  an `F_p`-localized Fitting ideal.
- No `DK13LayerStatement` is asserted globally. The result produces its exact
  local analogue only after the explicit covariant/square data are supplied.
- The result does not prove the nonsplit covariant cone theorem, base-change
  deletion, selected-prime `h₂`/`haw`, the classical `F = Q, n = 1` theorem,
  ERH, an Elkies28/rank result, or `ERHLiteratureInputs.DKSWDyadicUnits`.

## Verification

Run `./replay.sh` from this directory. It rebuilds the six retained R23
AwayTwo sources (not claimed as new) and the three new source modules, then
recompiles expanded signatures and 19 axiom reports. The terminal receipt is

```text
M4_FULL_DUAL_FITTING_REPLAY_OK: 26 retained + 19 inspected reports; standard axioms only.
```

The reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
The final signatures contain no `sorry` placeholder and no `sorryAx`.
The candidate sources contain no `sorry`, `admit`, custom `axiom`, `opaque`,
`unsafe`, or `native_decide`. All compilations use the shared
`.scratch/dk-sw-layer-36/compile.lock`, `-R` on each source root, Lean 4.36.0,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`.

Files:

- `FullDualFitting.lean` — full `Q/Z` dual comparison and equivariance;
- `MinusInvolution.lean` — minus-ring inversion and general Fitting transfer;
- `LayerFullDualFitting.lean` — actual ray-class producer and AwayTwo use;
- `Inspect.lean` — expanded main signatures and axiom reports;
- `replay-build/logs/` — clean build logs, including the inspected signatures;
- `replay.log`, `sources.sha256`, `replay-lean-path.txt` — replay receipts.

During development, one rejected notation experiment inserted `sorryAx` into
implicit `q` arguments. It was discarded. The retained sources use explicit
`q` binders and parameterized notations, and the fresh signature/axiom audit
checks specifically that the problem is absent.
