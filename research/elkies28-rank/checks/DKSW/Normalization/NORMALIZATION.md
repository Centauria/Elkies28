# DKSW direction B: checked normalization on the actual dyadic layer

## Result

Two Lean 4.36 files in this directory prove the archimedean/base-change
normalization component of DKSW (arXiv:2310.16399v1, Lemma 2.5, Theorem 2.4,
and the proof of Theorem 1.1, equations (10)--(11)) on the project's real
Ritter--Weiss cones.

`work/DyadicNormalization.lean` proves six declarations:

1. `exists_normalized_of_fitt_mul_two_pow`: if
   `Fitt M = Fitt N * (2)^k` and `θ ∈ Fitt M`, then there is an actual
   `δ ∈ Fitt N` with `δ * 2^k = θ`.
2. `normalized_smul_eq_zero_of_fitt_mul_two_pow`: the same `δ` annihilates
   every element of `N`.
3. `algebraMap_layerConjugation_eq_neg`: the native layer complex conjugation
   is `-1` in `minusGroupRing ℤ_[2] G c`.
4. `one_sub_conj_mul_eq_two_mul`: `(1-c)δ = 2δ` for every element of that
   native minus ring, not only for a class-label word.
5. `map_one_sub_conj_mul_inverseClassTheta`: the literal
   `inverseClassTheta θ` satisfies DKSW's `(1-c)Θ = 2Θ` after base change.
6. `one_sub_conj_normalized_eq_raw_of_two_le`: for `n ≥ 2`,
   `δ * 2^(n-1) = Θ` implies `((1-c)δ) * 2^(n-2) = Θ`.

`work/ArchimedeanNormalization.lean` proves six more declarations on genuine
`Nabla (markedArchSquare …)` modules:

* `fitt_marked_eq_unmarked_mul_two_pow` gives the all-real-place product after
  base change to the dyadic minus ring.
* `exists_unmarked_normalized_of_mem_marked` and
  `exists_unmarked_normalized_annihilator_of_mem_marked` extract the actual
  normalized factor/annihilator on the unmarked cone.
* `fitt_marked_eq_oneMarked_mul_two_pow_of_cover` gives the exact
  one-real-fibre product with exponent `n-1`.
* `exists_oneMarked_normalized_of_mem_marked_of_cover` extracts the factor for
  a specified covering list, and `exists_oneMarked_normalized_of_mem_marked`
  packages the list using the source's `exists_fiber_list`. The latter returns
  a finite-module instance and an actual `δ` in the one-marked Fitting ideal
  satisfying `δ * 2^(n-1) = algebraMap (inverseClassTheta θ)` in the native
  dyadic minus ring.

The raw input to the last four declarations is explicitly a raw fully marked
Fitting member `hθ`; these theorems do not assert or manufacture that member.

## Why the exponent is `n-1`

Let `v` be an infinite place of the layer and `A = archFiber F v`. The source
lemma `exists_fiber_list` supplies `vs` with disjoint fibers covering the
complement of `A`, and `fitt_markedArchSquare_archUnion` gives

`Fitt(all) = Fitt(A) * ([c]-1)^vs.length`.

Adding `v` to the list produces `FibersDisjoint F ∅ (v :: vs)` and
`archUnion F ∅ (v :: vs) = univ`. The existing theorem
`length_eq_card_of_archUnion_eq_univ` then yields `vs.length + 1 = n`, hence
`vs.length = n-1` by integer arithmetic. There is no guessed truncated
subtraction and no ideal cancellation. The separate `(10) → (11)` identity
uses the paper's additional guard `n ≥ 2`; the `n=1,F=ℚ` case is not claimed.

The Fitting-product extraction itself uses only
`Ideal.mem_mul_span_singleton` and `Ideal.span_singleton_pow`: a member of
`I * (2)^k` can be written as `δ * 2^k` with `δ ∈ I`. No nonzerodivisor or
cancellation hypothesis is needed, and no integer coefficient is divided.

## Reading and dependency checks

The retained paper was read in PDF text and in the original TeX downloaded
from arXiv. The TeX explicitly confirms source (10) with `Θ/2^(n-1)`, source
(11) with `Θ/2^(n-2)`, and the statement `(1-c)Θ = 2Θ`. The work does not
silently identify the raw `layerEulerReading` with either normalized value.
The complementary final `2^(n-2)` powering of the refined unit is outside this
file and is being handled by the endpoint direction.

The narrowly required fitting modules were compiled under true Lean 4.36 into
`oleans/`, followed by the reduced `RitterWeissArchJoinLayer` closure needed
for the real product theorem. No full Axiom rebuild, `lake update`, alternate
toolchain, publication, or external write was performed. Build records are
`work/build-fitting.log`, `work/build-arch.log`, and `work/arch-logs/`.

The final clean replay is

```sh
work/replay-normalization.sh
```

It verifies Lean 4.36.0 commit `611c117b`, the pinned Mathlib and DedekindZeta
revisions, rebuilds both files with project options, and ends with
`NORMALIZATION_REPLAY_OK`. Logs are
`work/DyadicNormalization.log` and `work/ArchimedeanNormalization.log`; hashes
are `work/normalization-sources.sha256`.

All **12** principal declarations print exactly the permitted axioms
`propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, `admit`, new
`axiom`, `opaque`, `unsafe`, or `native_decide` occurs. The only retained
warnings are two stylistic `letI` suggestions.

## Boundary

This is a completed normalization component, not a proof of Theorem 1.1,
Theorem 2.4, or `DKSWDyadicUnits`. The source-general Ribet/Fitting inclusion
that supplies the raw fully marked member is still the first deep input.
Away-from-two on the same class, ideal/idelic transport, the divisor-to-Euler
identity, construction of the unit, and the classical `n=1,F=ℚ` case remain
separate directions.
