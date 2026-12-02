# Task 5: actual general-\(F\) cyclotomic-layer characters and dyadic reading

## Outcome and scope

Two new modules prove the character dictionary left open by the earlier
`smx6716l4/m1` general-\(F\) attempt, expand the literal
`layerEulerReading` over the real base, and rewrite old m5's complete orbit
sum with that same literal quotient character.  This is a bounded
place/norm/depletion and analytic comparison result.  It is **not** a proof of
DKSW, Strong/ordinary Brumer--Stark, ES/ERH, an Elkies rank assertion, or the
full general-\(F\) Artin base-change problem.

The retained DKSW source is arXiv:2310.16399v1.  Its PDF has SHA-256
`e32514db92247fb0a9b4e3fa120161df4ceaf88f5b1339144f26f996662cb6b0`;
the retained text has SHA-256
`3df95e20d43aa055377078f294bca97650d220cb603287d5caf25601a30a94c0`.
The analytic normalization is the paper's equation (1)--(3), not a claim of
Theorem 1.1/1.2.

## 1. The actual quotient pullback, without surjectivity

`LayerPullbackComparison.lean` defines
`layerCyclotomicQuotientCharacter ℓ E b ψ` by composing `ψ` with the first
coordinate of the genuine `New.BrumerStark.layerPlusEmb`.  The theorem

```lean
pullbackQZChar_layerCyclotomicQuotientCharacter
```

proves, for every prime `ℓ` and depth `b`,

```text
pullbackQZChar (layerPlusSubgroup ℓ E b)
    (layerCyclotomicQuotientCharacter ℓ E b ψ)
  = restrictQZChar ℚ (maximalRealSubfield E) (cyclotomicQZChar ψ).
```

The proof uses the actual definition of `layerPlusHom`: its first coordinate is
`cyclotomicCharMod`.  Cyclotomic equivariance for the restriction
`Gal(Ω/E⁺) → Gal(Ω/ℚ)` finishes the pointwise equality.  **No full
cyclotomic-surjectivity premise occurs in this dictionary.**

The companion results identify the Artin--Hecke character and primitive Artin
`L`-function after this equality.  They do not equate the restricted value over
`E⁺` with the original value over `ℚ`.  The family is precisely the
residue-projection characters used by old m5, not an assertion that every
character of an arbitrary layer has this form.

At the distinguished complex conjugation,
`layerCyclotomicQuotientCharacter_conj` gives the value `ψ(-1)`.  Thus R46's
Dirichlet oddness condition proves oddness of the literal quotient character,
by `layerCyclotomicQuotientCharacter_odd`.

## 2. Exact norm, place roster, and literal reading

The theorem `layerCyclotomic_smoothingFactor_above_ratPlace` specializes the
compiled general restriction formula to the new pullback.  At `w` above a
rational prime `q` coprime to `ℓ^b`, with
`f_w = w.asIdeal.inertiaDeg (𝓞 ℚ)`, the literal smoothing factor is

```text
1 - χ(q)^f_w * q^f_w.
```

No complete splitting or global `f_w = 1` assumption is made.

`dyadicDepletion_layerCyclotomic_eq_full_fibre` identifies the product on the
literal `(finite_natCast_mem (K := E⁺) 2).toFinset` with the product over the
**full finite fibre** of `ratPlace 2`.  This uses the unchanged, rebuilt
`GeneralFComparison` roster theorem.  For `b > 0`, that fibre is also the fibre
of rational `modulusPlaces (2^b)`; at `b = 0` the modulus roster is empty and
must not be identified with the dyadic roster.

Consequently `layerEulerReading_two_dyadic_layerCyclotomic` expands the literal
reading as

```text
(1 - χ(q)^f_w * q^f_w)
  * (full-fibre dyadic depletion product for the restricted character)
  * L(restrictQZChar ℚ E⁺ (cyclotomicQZChar ψ), 0).
```

The depletion factors are not silently replaced by the one-factor rational
product.  `layerEulerReading_two_dyadic_layerCyclotomic_of_ramified` gives the
simplification exactly when the restricted character is ramified at every
place above two, so every local depletion factor is `1`.  This inertia
hypothesis is explicit in the expanded signature.

## 3. Old m5's unit and constants are retained

`LayerOrbitCharacterReading.lean` proves

```lean
sum_layerCharacter_orbit_eq_two_mul_normalized_cyclotomic_reading
```

by converting old m5's residue weight with the proved identity
`qzToComplex_layerCyclotomicQuotientCharacter`.  The sum is therefore weighted
by the actual quotient character from §1.  Its right-hand side remains old
m5's **rational** normalized reading, with:

* the outer factor `2` from the two sign sheets;
* `2 * χ(q)⁻¹`;
* the Jacobi parameter `c - χ(c)⁻¹`;
* the rational smoothing and complete modulus-depletion factors.

The constructive unit and its local hypotheses are unchanged.  In particular,
full cyclotomic surjectivity is still a premise of this old full-roster
formula, even though it is not needed for the new character dictionary.  No
new even/trivial-character theorem is claimed, and no Jacobi-word
identification with `DyadicEvenVanishing` is inserted.

## Exact remaining obstruction

The following equality is **not** asserted:

```text
old m5 orbit sum = 2 * prefix * layerEulerReading-on-E⁺.
```

To derive it from the two proved formulas one still needs the genuine Artin
base-change/induction comparison for the restricted primitive `L`-value and
the ramified local depletion factors.  A one-character identification with the
rational depletion product is not generally valid: restriction can change
ramification, and other character twists (or a nonnormal Galois-closure
calculation) can enter.  The new theorems leave exactly those factors visible.
No full cyclotomic `L`-value comparison, complete general-\(F\) character
roster, final Brumer--Stark unit theorem, or Fitting consequence follows by
relabeling.

## Sources and replay

New sources:

* `LayerPullbackComparison.lean`
* `LayerOrbitCharacterReading.lean`
* `Inspect.lean`

Unchanged dependency rebuilt from a private byte-identical copy:

* `deps/GeneralFComparison.lean` (source `smx6716l4/m1`; its previously proved
  results are not counted as new here).

The much larger accepted old-m5/m6/R51 orbit and analytic objects are reused,
with their source hashes and replay receipt checked, rather than rebuilt as a
blanket closure.

Run from this directory:

```sh
bash replay.sh
```

The clean replay exited zero and printed:

```text
M5_GENERAL_F_REPLAY_OK: 4 modules; 16 new standard-only axiom reports; 32 reports including the unchanged dependency; seven expanded signatures.
```

The final successful serial compilation times under the shared
`.scratch/dk-sw-layer-36/compile.lock` were 31.03 s for the unchanged
`GeneralFComparison`, 3.30 s for `LayerPullbackComparison`, 2.98 s for
`LayerOrbitCharacterReading`, and 3.58 s for `Inspect`.  These exclude lock
waiting.  The exact timings are recorded in `logs/*.time` and `Replay.log`.

The toolchain is Lean 4.36.0 (`leanprover/lean4:v4.36.0`), with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`.  `Replay.log`,
`logs/*.replay.log`, `logs/*.time`, `logs/revisions.log`, and
`logs/toolchain.log` retain the run.

Every new axiom report contains only `propext`, `Classical.choice`, and
`Quot.sound`.  The replay rejects proof holes, custom axioms, `sorryAx`,
`native_decide`, `opaque`, and `unsafe`.  `Inspect.replay.log` contains seven
expanded signatures, including the literal pullback, norm-powered smoothing,
full dyadic reading, explicit ramified hypothesis, and complete orbit formula.
`NewResults.sha256` records source, log, and object hashes;
`DependencySources.sha256` records the unchanged earlier source comparison.
