# DKSW next stage, direction B (member m2)

**Bounded result.**  `RayClassObjectInterface.lean` compiles against the actual
repository divisor definitions and proves the exact kernel and principal-generator
criterion for the ray-class quotient.  It does not assume equation (9), DKSW
annihilation, a Stickelberger element, or any global algebraic-unit hypothesis.

## Checked mathematical content

For a number field `H` and `T : Set (HeightOneSpectrum (𝓞 H))`, put

```
D = New.BrumerStark.divisorsOff H T
P = New.BrumerStark.principalDivisors H T
```

`DivisorRayClass H T` is the literal quotient `D ⧸ P`, hence is definitionally
the type used by `ERH.LiteratureInputs.DKRayClass` when
`T = layerPlacesAbove ℓ E b q`.  The canonical surjection is named
`divisorClass`.  The new theorems give, for `d,e : D`,

* `divisorClass_surjective`: every class has a `D`-representative;
* `divisorClass_eq_zero_iff`: `divisorClass d = 0 ↔ d ∈ P`;
* `divisorClass_eq_zero_iff_exists_smoothUnit`: zero class is equivalent to
  `∃ α : Additive (smoothUnits H T), divD H T α = d`;
* `zero_class_smoothUnit_spec`: the same witness carries both
  `valuation_w(α - 1) < 1` for every `w ∈ T` and `d_w = 0` for every `w ∈ T`;
* `divisorClass_eq_iff_sub_mem` and
  `divisorClass_eq_iff_exists_smoothUnit`: two classes agree exactly when their
  difference has such a smooth-unit generator.

Here `α` comes from `Hˣ`, so it is a nonzero field element, **not** an assumed
member of `(𝓞 H)ˣ`.  The proof uses only the definitions of the range and the
quotient; it does not claim that an arbitrary divisor is principal.  The
positive control maps an explicitly generated principal divisor to zero.  The
negative control checks that `1` is nonzero in `ℤ ⧸ ⊥`; it is explicitly only
a quotient sanity check, not a number-field example.

## Source fidelity audit

All paths below are relative to the project repository root.

* `.scratch/literature/erh-totally-real/lean/New/LiteratureInputs/DasguptaKakdeLiteral.lean`,
  lines 30–35: `DKRayClass` is `divisorsOff / principalDivisors` and
  `DKRayDual` is its additive `Q/Z`-dual.  Lines 42–75 construct the integral
  contragredient action.  Lines 153–163 use
  `R ⊗[ℤ[G]] dkRayDualRepresentation.asModule`, with `R` the minus scalar ring;
  this is not a direct action of the minus ring on fractional ideals.
* `.scratch/literature/erh-totally-real/lean/New/Congruences/BrumerStark/SelmerModule.lean`,
  lines 83–112: `smoothUnits H T` consists of field units with
  `valuation_w(x-1)<1` at every `w ∈ T`.
* `RayClassDivisors.lean`, lines 29–68: `divMap` records the integer `ordAt`
  coefficients; `divisorsOff` imposes exactly coefficient zero on `T`.
  `BurnsSequence.lean`, lines 35–54: `divD` is `divMap` restricted to `D`, and
  `principalDivisors` is its range.  These are the definitions used in the new
  kernel/generator theorem, without a substitute ray-class object.
* `.scratch/literature/erh-totally-real/lean/New/Congruences/FirstOrder/LayerClassDuality.lean`,
  lines 410–473: an automorphism acts on the ray quotient only with the explicit
  stability proof `∀ w, w ∈ T ↔ w.comap σ.toRingHom ∈ T`.
  `DasguptaKakdeLiteral.lean`, lines 37–43, supplies this for the layer action.
  `LayerClassDuality.lean`, lines 1662–1675, defines the minus **characters** by
  `χ (c • q) = -χ q`; this is separate from the principal-divisor quotient.
* `.scratch/literature/erh-totally-real/lean/New/Congruences/BrumerStark/CharacterGroupRing.lean`,
  lines 46–48: the true scalar minus quotient is
  `MonoidAlgebra O G ⧸ Ideal.span {MonoidAlgebra.single c 1 + 1}`.
  This is where `1+c` is killed.  It is not the quotient `D/P` above.
  At the additive class-group level, the paper separately writes
  `Cl^T(H)^- = Cl^T(H)/(1+c)Cl^T(H)`.  The literal file forms the corresponding
  module by tensoring its dual with the scalar minus ring; it does not let that
  scalar quotient act directly on `D/P`.  Thus the principal kernel `P`, the
  class-group minus relation, and the scalar ideal `(1+c)` are three distinct
  pieces of the interface.
* A search of the retained `lean` tree found no declaration named
  `DKLayerDual`.  The present names are `DKRayDual`,
  `dkRayDualRepresentation`, and the layer/minus-dual constructors in
  `LayerClassDuality.lean`; no `DKLayerDual` placeholder was introduced.

The retained paper `.ultramath/smx4g9qm5/m4/sources/dksw.txt`, pp. 8–9,
distinguishes exactly these steps: (9) is annihilation in the minus class group,
whereas (10) is a full ideal equation containing `a^(1+c)` and `z ≡ 1 (mod T)`.

## Exact remaining boundary

This stage proves a membership/generator fact, **not** (9)⇒(10).  A consumer
must still supply an actual class-level candidate for (10), including the
minus-tensor annihilation and the `T`-stable full-group action.  After choosing
its divisor representative, the new equivalence yields the smooth field element
behind the principal correction.  The accepted
`DKSW.P9.Audit.p9_main_integral` can only be applied later to a genuine full-ring
module equation; it was neither needed nor invoked here.

There is also a concrete object-transport gap before calling this a fractional
ideal equation.  One needs a coprime-to-`T` fractional-ideal/divisor equivalence
with computation rules identifying the divisor of a principal fractional ideal
with `divD`, and with the `T`-stable Galois action.  The type
`D = divisorsOff H T` is a finitely supported integer divisor group, not a
fractional-ideal type.  No such conversion, ideal-span comparison, off-orbit
valuation, unit archimedean statement, Fitting-to-annihilation deduction, ERH,
or rank result is claimed in this directory.

## Reproduction and verification

From `.ultramath/smx4k3onp/m2/`, run `./replay.sh`.  It compiles only the four
unchanged source dependencies

```
SelmerModule -> ExtDual -> RayClassDivisors -> BurnsSequence
```

into this directory's `build/New/Congruences/BrumerStark/`, then compiles the new
source with Lean 4.33.1.  It performs no full-tree build and writes nothing to
the source tree.  `logs/Replay.log` is the successful final replay;
`logs/NarrowDependencies.log` records the same dependency build separately.

All seven `#print axioms` reports for the principal new theorems contain exactly
`[propext, Classical.choice, Quot.sound]`.  There is no `sorry`, new axiom,
`native_decide`, unsafe declaration, or elliptic-curve reuse.  No Git commit,
public note, branch, or push was made.
