# Finite multiple-orbit deletion on actual Selmer modules

## Main new result

`SelmerMultipleOrbitDeletion.lean` extends the accepted R39 one-orbit deletion
to an arbitrary finite chain, in both Fitting-ideal and member-deletion forms.
The two new declarations are

* `DKSW.SelmerDeletion.fitt_initialSel_eq_terminalSel_mul_span_prod`;
* `DKSW.SelmerDeletion.exists_mem_fitt_terminalSel_of_mem_fitt_initialSel`.

Let `S : ℕ → Set places`, and let the first `n` stages satisfy
`S (k+1) ⊆ S k`.  For each `k : Fin n`, assume that
`S k \ (S (k+1) ∪ T)` is one transitive `G`-orbit, based at `v k`, with
stabilizer `Subgroup.zpowers (σ k)`.  The set `T` is finite.  Stability of all
sets used and `Module.Finite` for all Selmer modules used remain explicit
hypotheses.

Most importantly, for **every** `k : Fin n`, the theorem accepts an arbitrary
square presentation of the actual smaller module
`Sel H (S (k+1)) T`: its index type `ι k`, generators `φ k`, spanning proof
`hφ k`, relation matrix `A k`, and exact-relations proof `hA k` are all
visible inputs.  The index types can vary from stage to stage.  There is no
assumption that a terminal Fitting member already exists.

Write

```text
E = ∏ k : Fin n, (MonoidAlgebra.of ℤ G (σ k) - 1).
```

The first theorem proves the genuine integral identity

```text
Fitt ℤ[G] (Sel H (S 0) T) = Fitt ℤ[G] (Sel H (S n) T) * Ideal.span {E}.
```

Given only `θ ∈ Fitt ℤ[G] (Sel H (S 0) T)`, the second produces an actual
integral element `δ` satisfying

```text
δ ∈ Fitt ℤ[G] (Sel H (S n) T)  ∧  δ * E = θ.
```

Thus the Euler factors accumulate exactly, including their order and signs;
no division or cancellation in the group ring is performed.  The successive
removed sets are disjoint by the chain inclusions, so this is deletion of `n`
distinct one-orbit stages rather than repetition of one stage under a new
name.  The empty chain recovers `E = 1` and `δ = θ`.

## Why the finite interface matters

An initial development used total functions `v, φ, A : ℕ → ...`.  Although its
transitivity and relation hypotheses were bounded by `k < n`, those total
functions demanded unused representatives and presentations at every later
stage.  In particular, extending a finite chain by a constant terminal set
would make the removed subtypes empty and leave no such `v`.  The final
interface repairs this nonvacuity defect: **all orbit representatives,
stabilizer generators, and square-presentation data are indexed only by
`Fin n`**.  The set sequence can be extended constantly after `S n`, since its
remaining stability and finiteness data are the only tail inputs.

## Proof structure

The induction applies R39's actual removed-place/shrink short exact sequence
at the first link.  Its quotient is presented by the independently supplied
`(φ 0, A 0)`.  The induction hypothesis is then applied to the shifted chain
and its shifted presentations.  The two ideal identities are composed using
associativity and

```lean
Ideal.span_singleton_mul_span_singleton
```

with `Fin.prod_univ_succ` (and commutativity of `ℤ[G]`).  Consequently no
intermediate presentation is reconstructed from a determinant and no ideal
cancellation is invoked.  Member deletion rewrites by the proved ideal
identity and applies `Ideal.mem_mul_span_singleton.mp`; it does not divide by
an Euler factor.

`SelmerOrbitDeletion.lean` is a byte-identical private replay copy of accepted
R39 (SHA-256
`e85d344ccfe4a1fe9eec4417ef43b16a9964174a1190b385ec46756cb7d36a97`).
It is a dependency, not a second claim of new work.  Its actual Fitting
permutation-module computation and coset/function representation equivalence
are what make each induction step apply to `New.BrumerStark.Sel`, rather than
to an invented abstract module or to a covariant cone.

## Verification

Run `./replay.sh` in this directory.  It rebuilds R39, both new finite-chain
theorems, and `Inspect.lean`'s expanded signatures under Lean 4.36.0, with
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, using
`.scratch/dk-sw-layer-36/source`, `-R` on this source root, and the shared
compile lock.

The replay requires 8 reports for R39, 2 in the new implementation, and 2 in
the signature inspection.  All 12 may contain only `propext`,
`Classical.choice`, and `Quot.sound`; it rejects any extra axiom, placeholder,
or compilation error.  `Sources.sha256` records the retained and upstream
inputs and both the fixed source-tree and coordinator revisions.

## Exact scope limitation

This is a finite multiple-orbit **integral Selmer** component.  It does not
construct the square presentations, choose an orbit partition from a DKSW
package, extend the exact sequence to `minusGroupRing ℤ_[2] G c`, or transport
the factors through dyadic-minus base change.  It does not yet identify the
terminal Selmer module with R32's one-real/empty-finite-set covariant cone and
does not change Frob/sign conventions beyond R39's `σ - 1` factors.

Accordingly this is not a full-dual Fitting or Strong-Brumer–Stark input, an
`AwayTwo` result, a normalized selected-prime `h₂`/`haw`, a general
`DKSWDyadicUnits` theorem, a classical `F = Q, n = 1` theorem, ERH, or an
Elkies28/rank result.  Those residual inputs remain open and are not hidden
in the theorem parameters.
