# Direction B: CM-subfield norm descent and surviving constants

## Outcome and scope

This continuation proves a general relative-norm valuation theorem and applies
it to the **actual unit** produced by m6's
`New.OddPart.exists_cyclotomic_smoothed_unit_orbit_endpoint`.
It also gives an exact nonvanishing criterion for the surviving analytic
prefix.  This is a bounded CM-subextension descent result, not a proof of
classical Brumer--Stark, DKSW, ERH, or an Elkies rank statement.

The new implementation is `CyclotomicNormDescent.lean`; all expanded
signatures are printed by `Inspect.lean`.

## 1. Relative norms at finite places, with ramification/inertia bookkeeping

Let `L/K` be number fields and `x : L` be nonzero.  The theorem

```
New.OddPart.NormDescent.valuation_norm_eq_prod_pow_inertiaDeg
```

proves, at every `v : FinPlace K`,

$$
 v(N_{L/K}x)=\prod_{w\mid v} w(x)^{f_{w/v}},
 \qquad f_{w/v}=w.asIdeal.inertiaDeg(\mathcal O_K).
$$

No complete-splitting or unramified hypothesis is imposed.  Ramification is
not omitted: the normalized valuations on `K` and `L` already satisfy the
usual restriction formula involving the ramification index, while the norm
carries the displayed inertia-degree powers.  The additive version

```
New.OddPart.NormDescent.neg_log_valuation_norm_eq_sum_inertiaDeg
```

states

$$
-\log v(N_{L/K}x)=\sum_{w\mid v}f_{w/v}\,(-\log w(x)).
$$

The proof has three actual steps.

1. `locMap_eq_completionMap` identifies the two pinned extension maps on
   completions by continuity and agreement on the dense image of `K`.
   `algebra_locMap_eq_completionMap` then identifies their algebra structures;
   no definitional equality of these structures was assumed.
2. `valuation_algebraNorm_completionMap` combines the pinned identification
   of the adelic local norm with the completion algebra norm and
   `New.v_localNorm`, using `Ideal.absNorm_pow_inertiaDeg` to obtain exactly
   the inertia exponent.
3. `SemiLocal.algebraMap_norm_eq_prod` turns these local formulas into the
   displayed fibre product.  Taking logarithms uses nonzero valuations of the
   nonzero input and `WithZero.log_pow`.

For the archimedean companion,
`complexNorm_algebraNorm_eq_one` extends an arbitrary complex embedding of `K`
to `L` by `IsAlgClosed.lift` and applies the relative embedding product
formula.  Thus if every complex embedding of `x` has norm one, every complex
embedding of `N_{L/K}x` also has norm one.

## 2. Descent of m6's constructed unit to every CM intermediate field

Write `K_M = rationalCyclotomicField M`.  The new theorem

```
New.OddPart.exists_cyclotomic_smoothed_unit_norm_descent
```

retains all of m6's substantive finite inputs:

* `M ≠ 1`, `NeZero M`, `NeZero q`, `p` prime and `q` prime;
* a real closure place `B` over `ratPlace p`;
* `p ≡ 1 [MOD q*M]`;
* `c.Coprime q`, `q.Coprime M`, and `c.Coprime M`.

It invokes the old endpoint once, obtaining one actual `u : K_Mˣ`.  For every
`k : IntermediateField ℚ K_M` with `[IsCMField k]`, it considers the descended
unit `Units.map (Algebra.norm k) u : kˣ`, using the canonical simultaneous
embeddings `k ↪ K_M ↪ Ω`.  On that same descended unit it proves three clauses:

1. every complex embedding into `ℂ` has norm one;
2. at **every** finite place `v` of `k`, the additive normalized order is
   exactly the inertia-weighted fibre sum over `K_M`, as displayed above;
3. if `v.below ℚ ≠ ratPlace p`, then the descended unit has valuation one at
   `v`.

The third clause uses `below_below_of_tower` and m6's off-`p` valuation on the
original unit.  The selected support prime `p` and smoothing prime `q` are not
identified.  No `hJ`, `hfit`, `haw`, `ConeArithmetic`, abstract valuation
witness, or new norm axiom appears in the signature.

This is a genuine relative norm/valuation result on the constructed orbit,
rather than a renaming of m6's roster dictionary or endpoint.

## 3. Exact treatment of the surviving analytic constants

The old reading contains

$$
2\,\chi(q)^{-1}\,(c-\chi(c)^{-1}).
$$

Two new lemmas prove that this cannot simply be normalized away.

* `cyclotomicDirichletCharacter_natCast_ne_zero`: if `c.Coprime M`, then
  `χ(c) ≠ 0`, using `ZMod.unitOfCoprime` and the value through
  `cyclotomicDirichletCharacter_apply_unit`.
* `cyclotomic_smoothing_prefix_ne_zero_iff`: if `q.Coprime M` and
  `c.Coprime M`, then the entire displayed prefix is nonzero **iff** `c ≠ 1`.

The second proof reduces nonvanishing to `c - χ(c)⁻¹` and takes complex
norms.  A putative equality `c = χ(c)⁻¹` forces `c = 1`, since the character
value has complex norm one.  Thus `c = 1` is a genuine degeneracy, not an
unnoticed division by zero.  No nonzero normalizer is postulated and no
normalization by this prefix is claimed.

## 4. Precisely what remains unproved

The present theorem does **not** establish the full CM-subfield analytic
roster or classical Stickelberger assembly.

### 4.1 First analytic obstruction: weighted roster and conductor/depletion

The fibre formula is proved place by place.  To invoke m6's analytic formula
on an arbitrary CM `k`, one must still prove, for every subfield character
`ρ` and its inflation `ψ = ρ ∘ res` to `K_M`, the character-weighted roster
identity

$$
\sum_{v\mid p}\rho(v)\,(-\log v(N_{K_M/k}u))
\;\longleftrightarrow\;
\sum_{w\mid p} f_{w/v}\,\psi(w)\,(-\log w(u)),
$$

with the same inverse-orbit convention as `cyclotomicFinitePlace`, and then
identify the inflated old Artin reading with the **k-based** primitive
Artin/Hecke reading.  In particular, the old product over `modulusPlaces M`
must be compared with the actual conductor/depletion set of `(k,ρ)`, including
ramification and the independent `q` Euler factor.  Neither that global
character/depletion equality nor its necessary conductor-index bookkeeping is
asserted here.  The finite-place norm equation required as its input is the
part now closed.

### 4.2 Smoothing congruence after descent

For every `v` of `k` above `q`, classical assembly still needs

$$
 v(N_{K_M/k}u-1)<1.
$$

This does **not** follow by substituting `u-1` into the norm valuation
formula, because `N(u)-1 ≠ N(u-1)`.  A separate local congruence/product
argument is required and has not been supplied.

### 4.3 Integral Stickelberger normalization

Even when `c ≠ 1` makes the retained prefix nonzero, one must still absorb
that prefix and the depletion factors into the precise integral
Stickelberger/Brumer--Stark group-ring statement, with the required signs and
exponents.  This has not been done.  Mathlib PR 46022 was not installed,
imported, or used as a theorem.  No full `F = ℚ`, `n = 1` classical
Brumer--Stark claim follows from this component.

These boundaries agree with DKSW Theorem 1.1: its character equation,
off-selected-prime unit condition, and all smoothing-prime congruences must
hold simultaneously for the final unit.

## 5. Verification and provenance

Run `bash replay.sh` from this member directory.  The successful receipt in
`Replay.log` is

```
M2_NORM_REPLAY_OK: implementation + inspector rebuilt; 11 standard-only axiom reports; 11 expanded signatures.
```

The replay:

* checks m6's source hashes, dependency object hashes, dependency source
  hashes, and previous `M6_REPLAY_OK` receipt;
* rebuilds `CyclotomicNormDescent.lean` and `Inspect.lean` from source under
  pinned Lean 4.36.0, Mathlib `fc4f59e5`, and the shared compile lock;
* checks all 11 axiom reports against exactly
  `propext`, `Classical.choice`, and `Quot.sound`;
* checks for `sorry`, `admit`, `native_decide`, custom axioms, `opaque`,
  `unsafe`, errors, and `sorryAx`;
* records expanded signatures and source/log hashes in `NewResults.sha256`;
* records the old endpoint, local Artin, and semilocal norm object hashes in
  `DependencyObjects.sha256`.

`Toolchain.log` and `SourceRevisions.log` record the actual compiler and source
revisions.  Dependency reuse is explicitly incremental; this replay is not
represented as a fresh full rebuild of the old endpoint or the entire pinned
library.
