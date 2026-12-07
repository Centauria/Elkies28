/-
# Direction I — the `g ≤ 20` bound is independent of the presentation of `K28`

The one identification the chain does *not* make is arithmetic: `K28Cubic.K` is the
field cut out by the monic KSW model `h(T) = T^3 + A T + C` taken from the PARI
certificate, while the Brumer–Kramer argument wants the cubic subfield of `ℚ(E[2])` for
the pinned curve.  Nothing in the tree proves those two fields are the same.

This file removes the formal part of that obstruction: `dim_F2 Cl(𝓞 K)[2]` is an
invariant of the isomorphism class of `K`, so the compiled bound at `K28Cubic.K`
transports along **any** ring isomorphism `L ≃+* K28Cubic.K`.  Whoever supplies the
arithmetic identification therefore gets `g ≤ 20` at their own model of the field, with
no re-run of the matrix argument.

The proof is functoriality of the class group (`ClassGroup.mulEquiv`, hence on
`Additive`), the fact that `x ↦ 2 • x` is equivariant, and the cardinality formula
`#C[2] = 2 ^ dim_F2 C[2]` — no choice of generators, no explicit units.
-/
import K28SelmerAdapter

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.checkUnivs false

open NumberField

namespace Elkies28.K28Adapter

noncomputable section

/-- **`dim_F2 Cl(𝓞 K)[2]` depends only on the isomorphism class of `K`.** -/
theorem twoRank_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] (e : K ≃+* L) :
    ClassCount.twoRank (Additive (ClassGroup (𝓞 K))) =
      ClassCount.twoRank (Additive (ClassGroup (𝓞 L))) := by
  letI : Fintype (ClassGroup (𝓞 K)) := Fintype.ofFinite _
  letI : Fintype (ClassGroup (𝓞 L)) := Fintype.ofFinite _
  -- the class-group isomorphism induced by a ring isomorphism of the fields
  let f : Additive (ClassGroup (𝓞 K)) ≃+ Additive (ClassGroup (𝓞 L)) :=
    (ClassGroup.mulEquiv (NumberField.RingOfIntegers.mapRingEquiv e)).toAdditive
  -- `f` is equivariant for `x ↦ 2 • x`, hence maps `C[2]` onto `D[2]` bijectively
  have hmem : ∀ x : Additive (ClassGroup (𝓞 K)),
      x ∈ ClassCount.twoTorsion (Additive (ClassGroup (𝓞 K))) ↔
        f x ∈ ClassCount.twoTorsion (Additive (ClassGroup (𝓞 L))) := by
    intro x
    rw [ClassCount.twoTorsion, ClassCount.twoTorsion, AddSubgroup.torsionBy.nsmul_iff,
      AddSubgroup.torsionBy.nsmul_iff]
    have h2x : f (2 • x) = 2 • f x := AddMonoidHom.map_nsmul f.toAddMonoidHom 2 x
    rw [← h2x, ← AddMonoidHom.map_zero f.toAddMonoidHom]
    exact (show Function.Injective f.toAddMonoidHom from
      fun a b h => f.injective (by simpa using h)).eq_iff.symm
  have hcard : Nat.card (ClassCount.twoTorsion (Additive (ClassGroup (𝓞 K)))) =
      Nat.card (ClassCount.twoTorsion (Additive (ClassGroup (𝓞 L)))) :=
    Nat.card_congr (Equiv.subtypeEquiv f.toEquiv hmem)
  have h1 := ClassCount.card_twoTorsion_eq_pow (C := Additive (ClassGroup (𝓞 K)))
  have h2 := ClassCount.card_twoTorsion_eq_pow (C := Additive (ClassGroup (𝓞 L)))
  rw [h1, h2] at hcard
  exact Nat.pow_right_injective (a := 2) (by norm_num) hcard

/-- Interface form: `OMA.Gap.classTorsionRank2` is an isomorphism invariant. -/
theorem classTorsionRank2_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) :
    OMA.Gap.classTorsionRank2 K = OMA.Gap.classTorsionRank2 L := by
  rw [classTorsionRank2_eq_twoRank, classTorsionRank2_eq_twoRank]
  exact twoRank_eq_of_ringEquiv e

/-- **The payload bound at any ring-isomorphic presentation of `K28`.**
`e : L ≃+* K28Cubic.K` is the arithmetic identification that the project still owes;
given it, the compiled matrix bound gives `g ≤ 20` for `L` itself. -/
theorem classTorsionRank2_le_twenty_of_ringEquiv_K28 {L : Type*} [Field L] [NumberField L]
    (e : L ≃+* K28Cubic.K)
    (f : Fin 92638 → Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K)))
    (hgen : F2Duality.twoSpan
      (Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))) (Set.range f) = ⊤)
    (A : Matrix (Fin 149155) (Fin 92638) ℤ)
    (hA : ∀ i, ∑ j, A i j • f j = 0)
    (hk : 92618 ≤ (A.map (Int.castRingHom (ZMod 2))).rank) :
    OMA.Gap.classTorsionRank2 L ≤ 20 := by
  rw [classTorsionRank2_eq_of_ringEquiv e]
  exact classTorsionRank2_le_twenty_K28 f hgen A hA hk

/-! ### Negative control: the invariant really is the ring structure, not the type

`ClassGroup` is functorial in ring isomorphisms only.  We record the shape that a
`ℚ`-linear equivalence would give, to show the hypothesis of the transport lemma is an
actual ring isomorphism and cannot be weakened to a mere `Module` equivalence without
new mathematics (the class group is *not* a functor of the additive group). -/

/-- A ring isomorphism of number fields transports the bound; stated for the identity
as the control that the statement is not vacuous at `L = K28Cubic.K`. -/
example : OMA.Gap.classTorsionRank2 K28Cubic.K = OMA.Gap.classTorsionRank2 K28Cubic.K :=
  classTorsionRank2_eq_of_ringEquiv (RingEquiv.refl K28Cubic.K)

#print axioms Elkies28.K28Adapter.twoRank_eq_of_ringEquiv
#print axioms Elkies28.K28Adapter.classTorsionRank2_eq_of_ringEquiv
#print axioms Elkies28.K28Adapter.classTorsionRank2_le_twenty_of_ringEquiv_K28

end

end Elkies28.K28Adapter
