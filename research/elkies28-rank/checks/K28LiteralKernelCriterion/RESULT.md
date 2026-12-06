# Integral-kernel criterion and a sharp mod-two no-go

## Scope

This is **not** a proof of ordinary K28 generation, of all-row K28 relation
semantics, or of integral kernel exactness.  It is the exact finite-index
mechanism needed for the stronger kernel statement, specialized to the
literal retained matrix, together with a formal counterexample showing why
the available mod-two information cannot supply that mechanism.

No class number, Smith normal form, full rational rank, prime family,
integral surjectivity, or all-row principal relation is asserted for K28.
In particular, the accepted mod-two rank lower bound is not promoted to an
exact rank, and the external nullity calculation is not treated as a new Lean
certificate.

## Literal 149,155-row statement

Let

* `V = OrdinaryCoordinates`, definitionally `Fin 92638 → ℤ`;
* `C = OrdinaryClassGroup28`, definitionally
  `Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))`;
* `A = FullData.A`, checked in the raw log to have type
  `Matrix (Fin 149155) (Fin 92638) ℤ`;
* `L = fullMatrixRelations = Submodule.span ℤ (Set.range A)`.

The theorem `literal_fullMatrix_kernel_eq_ker_iff_class_card` proves that for
**any** `ordinaryPi : V →ₗ[ℤ] C`, if

1. `∀ i, ordinaryPi (A i) = 0`, and
2. `Function.Surjective ordinaryPi`,

then

```
L = LinearMap.ker ordinaryPi ↔
  Nat.card (V ⧸ L) = Nat.card C.
```

The two premises are deliberately explicit inputs, not results claimed for
the actual 92,638-column family.  Once they are available, integral
exactness is *equivalent* to equality between the presented quotient's finite
index and the true ordinary class number.  There is no separate finiteness
premise: the class group is finite and nonempty, so equality of `Nat.card`
with its positive cardinality forces `V ⧸ L` to be finite.

### Proof checked in `K28IntegralKernelObstruction.lean`

The relation inclusion defines the quotient lift
`q : V ⧸ L →ₗ[ℤ] C`.  Surjectivity of `ordinaryPi` gives surjectivity of `q`.

* If `L = ker ordinaryPi`, then `ker q = ⊥` by
  `Submodule.ker_liftQ_eq_bot'`.  Hence `q` is bijective and the two
  cardinalities agree.
* Conversely, the displayed cardinality equality supplies finiteness of
  `V ⧸ L`.  A surjective map between finite types of equal cardinality is
  bijective.  If `ordinaryPi x = 0`, injectivity of `q` gives
  `Submodule.Quotient.mk x = 0`, and therefore `x ∈ L`.  Together with the
  original relation inclusion, this is integral kernel equality.

The specialization in `K28LiteralRowKernelCriterion.lean` uses the actual
`FullData.A`; it is not a replacement matrix or a normalized datum.

## Why mod-two certificates cannot prove integral exactness

`K28IntegralKernelObstruction.lean` also proves a complete one-coordinate
pair of countermodels.  Let `π : ℤ → ℤ/2ℤ` be reduction, implemented on
`Fin 1 → ℤ`, and consider the relation row `[a]` for `a = 2` and `a = 4`.
Both rows are in `ker π`.  Moreover:

* `π` is integrally surjective (stronger than mod-square generation);
* the reduced matrices `[2]` and `[4]` over `F₂` are literally equal (both
  are `[0]`), so their row spaces, ranks and nullities are identical;
* `span([2]) = 2ℤ = ker π`, so the first presentation is integrally exact;
* `span([4]) = 4ℤ ⊊ 2ℤ = ker π`, with explicit witness `[2]`, so the second
  is not exact.

The packaged theorem
`modTwo_certificates_do_not_imply_integral_kernel_exactness` contains all of
these facts.  Thus even integral surjectivity, a fixed finite target, all-row
kernel containment, and complete identical mod-two rank/nullity information
are insufficient to decide integral kernel equality.  The distinction is
precisely the presented indices `2` and `4`.

This counterexample does not say that the actual K28 rows fail to be exact.
It proves that their mod-two certificates alone cannot settle the question.

## Exact objects still missing for K28

To use the criterion one must independently produce:

1. the literal ordinary prime family and its `ordinaryPi`;
2. all `149155` actual class relations `ordinaryPi (A i) = 0`;
3. **integral** surjectivity of `ordinaryPi`, not merely generation of
   `C/2C` (or else a version formulated using the generated subgroup);
4. the true presented cardinality `Nat.card (V ⧸ L)`, for example from a
   proved Smith-normal-form/index certificate; and
5. the true ordinary class number `Nat.card C`, from an independent exact
   class-group/class-number computation.

Items 4 and 5 must then be equal.  A two-rank bound, an `F₂` kernel, or
nullity `20` supplies neither item 3 nor this equality.  No item above is
silently renamed into a completed result in these sources.

## Sources and replay

* `src/K28IntegralKernelObstruction.lean`: general actual-class-group
  criterion and formal countermodels.
* `src/K28LiteralRowKernelCriterion.lean`: specialization to all literal
  `FullData.A` rows and its exact expanded signatures.
* `deps/`: byte-for-byte copied accepted sources from
  `checks/RawMatrixCertificate/src` and
  `checks/K28MaximalOrder/src/K28Cubic.lean`; hashes are in `SOURCE.sha256`.
* `replay.sh`: private-output, serial `-j1`, external-flock replay using elan
  Lean 4.36.0 and exactly 14 pinned `LEAN_PATH` entries, including vendored
  class-field theory.  It rebuilds 11 modules without adopting any
  Elkies-specific olean cache.

From this directory, use a new output path:

```bash
REPLAY_OUT="$PWD/fresh-build-v3" bash replay.sh
```

The final completed replay ran from `2026-12-06T03:46:22Z` to
`2026-12-06T03:58:29Z` on commit `6722cdc97b9e89b6d520b5f957f4a023fa3c4641`
(`local/elkies28-arithmetic`).  `verification/final/status.tsv` records all
11 raw compiler exit codes, each `0`, with individual UTC timestamps.
`verification/final/environment.txt` records Lean commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, the full 14-entry path, and
source/dependency SHA-256 values.  All 42 parsed original `#print axioms`
reports, including all nine principal reports, are subsets of
`{propext, Classical.choice, Quot.sound}`; see
`verification/final/axioms.json` and the untouched logs under
`verification/final/logs/`.
