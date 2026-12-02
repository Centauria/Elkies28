# Selected-prime dyadic annihilation from the one-real cone

## Outcome

`SelectedPrimeDyadic.lean` proves the literal R40 selected-prime **dyadic**
hypothesis from the same one-real-place, empty-finite-set covariant Fitting
member used in R32. It then removes R40's `h₂` argument from the conditional
selected-prime unit producer. This is a new transport/principal-correction
component, not a paper-wide DKSW theorem and not an ERH or rank result.

The main declarations are in namespace `DKSW.SelectedPrimeDyadic`.

### 1. The exact full-ray source annihilation

`idelic_annihilation_of_mem_fitt` applies
`minus_tmul_eq_zero_of_mem_fitt` to the actual one-real `AssembledModule` and
then the accepted `layer_idelic_annihilation_of_realPlace`. Its conclusion is
the literal `S = ∅` finite-ray projection statement required by
`exists_not_two_dvd_smooth_principal_correction_of_groupRing`.

`fractionalIdealClass_of_smul` and
`fractionalIdealClass_groupRing_smul` prove that R40's transported
fractional-ideal group-ring action has the same signed native divisor-twist
expansion as the full-ray transport. The finite sum is over the actual Galois
group. `fractionalIdealClass_conj` identifies the complex-conjugation action
with the divisor-star map.

The two different `Fintype` paths are kept explicit where needed:
`AlgEquiv.fintype` is used for the covariant assembled module and
`Fintype.ofFinite` for the older full-ray divisor correction. This preserves
both actual interfaces rather than forcing unrelated instances to coincide.

### 2. Selected-prime correction in genuine fractional ideals

`exists_not_two_dvd_selectedPrime_correction_of_groupRing` applies the
accepted full-ray correction at
`DKSW.NormalizedBridge.selectedPrimeDivisor`, then pulls it back along
`idealDivisorOffEquiv`. Let `x = selectedPrimeIdeal b q P hP`, let `P₀` be the
ray-principal submodule and `cR = of ℤ GAL cG`. The theorem constructs an odd
integer `m`, an ideal `z ∈ P₀`, and an ideal `a` such that

```lean
m • (θ • x) = z + (1 + cR) • a.
```

The proof does not cancel group-ring elements or invent Fitting members. It
uses the class equality of the transported divisor representative, principality
of the two quotient differences, and the precisely identified star correction.
Thus the right-hand side has exactly R40's two-stage quotient form.

### 3. Literal normalized `h₂`

`selectedPrime_one_tmul_eq_zero_of_mem_fitt` converts the odd-scalar correction
to

```lean
(1 : ℤ_[2]) ⊗ₜ[ℤ]
  ((Ideal.Quotient.mk (minusIdeal cR) θ) •
    Submodule.Quotient.mk (Submodule.Quotient.mk x)) = 0
```

using the accepted exact `ℤ₂` tensor-kernel lemma. This is the actual R40
fractional-ideal minus class, not a bounded character, a full-dual word, or a
replacement additive group.

`normalizedIntegralLift_one_tmul_eq_zero_of_mem_fitt` specializes that theorem
to R40's fixed `normalizedIntegralLift`. The same `hδ` and representative occur
in its covariant Fitting premise and its selected-prime conclusion.

### 4. Selected-prime unit with `h₂` removed

`exists_unit_of_normalized_realPlace_fitt_and_awayTwo` supplies the preceding
normalized `h₂` to the accepted R40 producer. Its conclusion retains all four
literal selected-prime unit clauses: off-prime valuations, complex norms, all
complex-character Euler readings, and the smoothing congruence.

The expanded signature in `Inspect.log` shows that `h₂` is a local proof in the
theorem body, not a hypothesis. The following inputs remain visible and are
not produced here:

- the one-real, empty-finite-set covariant Fitting member `hfit`;
- `hδ`, integral oddness `hθodd`, and the same-representative `haw`;
- `New.HasUnitSubStar`, complete splitting, and the original Dirichlet values
  and normalization.

## Scope and non-claims

The remaining `hfit` is exactly the deep nonsplit normalized covariant input;
this component does not produce it or the fully marked/finite-place deletion
member. It does not produce `haw`, genuine full-dual Fitting/Strong
Brumer--Stark membership, or any `Localization.Away 2` annihilation. R38's
unbounded full-dual word is not silently interchanged with Fitting membership.
There is no general `ERHLiteratureInputs.DKSWDyadicUnits` proof, no classical
`F = ℚ, n = 1` completion, no ERH claim, and no Elkies28/rank claim.

## Verification

Run `./replay.sh` in this member directory. The script:

1. checks Lean 4.36.0, Mathlib `fc4f59e5`, DedekindZeta `15f9d0d3`, and rejects
   inherited `/opt` Lean 4.33 paths;
2. compares the retained accepted R32/R40/ray-transport dependency sources
   byte-for-byte with the reviewed cached inputs;
3. recompiles `SelectedPrimeDyadic.lean` and `Inspect.lean` with `-R` under the
   shared `.scratch/dk-sw-layer-36/compile.lock`;
4. checks eight principal axiom reports in `SelectedPrimeDyadic.log` and four
   repeated reports in `Inspect.log`, all with standard axioms only; and
5. rejects `sorry`, `admit`, custom axioms, `native_decide`, `opaque`, and
   `unsafe`, and checks the expanded selected-prime signature.

`Inspect.log` also records the actual four-clause conclusion and the remaining
`hfit haw` arguments. Source hashes are in `Sources.sha256`; accepted dependency
hashes are in `DependencySources.sha256`. No other member files, coordinator
checkpoints, git history, commits, pushes, or publications are touched.

The completed replay ends with:

```text
M5_SELECTED_PRIME_DYADIC_OK: literal normalized h₂ supplied; selected-prime unit requires only the one-real Fitting dyadic member plus haw and the retained data; 12 standard-axiom reports.
```
