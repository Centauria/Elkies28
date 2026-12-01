# Checked source-first result: DKSW Lemma 2.9 core

## Result and boundary

Compiled `DKSW.SourceDAG.span_singleton_eq_of_components` and its one-sided membership form in `DKSWLemma29Core.lean`. The statement is the ring-theoretic core of DKSW Lemma 2.9 (arXiv:2310.16399v1, printed p.13, source text lines 631–643): if `R → R₁` is surjective, `R → R₁ × R₂` is injective, both elements vanish in `R₂`, and their spans agree in `R₁`, then their spans agree in `R`.

Proof: lift the displayed multiplier using surjectivity; the desired equality holds after both maps, hence by joint injectivity. The second theorem retains this as the useful one-sided divisibility statement. Build evidence is in `DKSWLemma29Core.Build.log`: both declarations use only `propext`, `Classical.choice`, and `Quot.sound`. No sorry/admit/new axiom/opaque/native_decide is used.

This is an isolated Lean 4.33.1 replay, **not** a build of the whole `New` tree and not the full Fitting-ideal Lemma 2.9. It proves no annihilation, constructs no unit, and does not prove Theorem 1.1/1.2.

## Why this component, and what is already present

* The source p.9 `(10) ⇒ (11)` is retained separately in `research/elkies28-rank/checks/DKSW/DKSWP9MinusPart.lean`.
* The p.10 Lemma 2.5 Euler-factor identities already have exact group-ring implementations: `New.OddPart.stickelbergerElemR_sub_mul_eq` and `stickelbergerElemSharpR_sub_mul_eq`, with integral depletion/smoothing specializations, in `.scratch/literature/erh-totally-real/lean/New/Congruences/FirstOrder/StickelbergerDepletion.lean`, lines 151–197. Do not duplicate them.
* The pp.11–13 character-ring code is in `.scratch/literature/erh-totally-real/lean/New/Congruences/BrumerStark/CharacterGroupRing.lean`. It includes character evaluation, orthogonality, the character-order index formula, and covering restriction maps.
* The exact integrated form of this compiled core is already `New.Selmer.span_singleton_eq_of_components` in `.scratch/literature/erh-totally-real/lean/Lib/General/Algebra/FittingIdealComponents.lean`, lines 22–43. Lines 47–62 derive `New.Selmer.fitt_eq_span_of_components` using `fitt_baseChange`. The new reusable conclusion here is therefore verification of the retained core against the active compiler, not a claim of new mathematics.
* Fourier inversion is already implemented as `ERH.LiteratureInputs.eq_of_character_sums` in `.scratch/literature/erh-totally-real/lean/New/LiteratureInputs/DyadicLiterature.lean`, lines 23–54. It uses all complex characters and cancels `Nat.card Q` in characteristic zero. No new Fourier development is needed.

## Exact literal-unit obstruction

`ERHLiteratureInputs.DKSWDyadicUnits` (`.scratch/literature/erh-totally-real/lean/New/LiteratureInputs/DyadicUnitStatement.lean`, lines 45–60) requires an actual `u : Hˣ`, off-orbit valuations, archimedean norms, the inverse-orbit character identity, and the `T`-congruence. A repository-wide search in `research` and this `New` tree found only consumers of `DKSWDyadicUnits`, in `DyadicUnitCoefficients.lean` and `DyadicUnitAdapter.lean`; there is no producer. The adapter (`DyadicUnitAdapter.lean`, lines 26–41) is post-axiom and cannot close this gap.

The retained p9 theorem has conclusion in an arbitrary module over a `ℚ`-algebra; it neither produces an `Hˣ` nor supplies a divisor/principal-ideal map. Thus the first unconnected literal-unit input is the genuine class-group/divisor annihilation behind source equation (10), including the denominator-at-2 realization. Character inversion and Lemma 2.9 do not fill it. The next faithful interface should consume an actual (10)-shaped divisor equation with `z : Hˣ`, its `T`-congruence, and the conjugation action, and then apply the retained p9 step and valuation/character dictionaries. Producing that (10) from Theorem 2.4 remains a separate arithmetic theorem, not discharged by this report.

## Reproduction

From `.ultramath/smx4jco4v/m2/`:

```bash
lean DKSWLemma29Core.lean 2>&1 | tee DKSWLemma29Core.Build.log
```
