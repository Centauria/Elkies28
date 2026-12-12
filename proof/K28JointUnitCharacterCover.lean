import K28ConcreteUnitSquareCover
import K28Audit.AxiomCheck
import K28UnitCharacterCover

/-!
# Joint quadratic-character covers from unit square covers

A square-class cover of the algebraic units gives a joint character cover by
using the SAME binary coefficients at every local character.  The unknown unit
's coefficients are selected once, before any character is selected.  This is a
transport lemma, not a claim of fundamentality or saturation of literal units.
-/

open NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28JointUnitCharacterCover

noncomputable section

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28ClassTwoTorsionCharacters
open Elkies28.K28UnitCharacterCover
open Elkies28.K28UnitSquareCover
open Elkies28.K28RealUnitSquareCover
open Elkies28.K28ConcreteUnitSquareCover

local instance primeFact (L : PrimeLocalCharacter (R := 𝓞 K28Cubic.K)
    (K := K28Cubic.K)) : Fact L.p.Prime := L.prime

private lemma integralUnitEval_dichotomy (L : PrimeLocalCharacter
    (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)) (v : (𝓞 K28Cubic.K)ˣ) :
    integralUnitEval L v = 1 ∨ integralUnitEval L v = -1 := by
  unfold integralUnitEval LocalResidueCharacter.eval
  exact quadraticChar_dichotomy (Units.ne_zero _)

/-- Transport a unit square-class cover to a joint local-character cover.
The arbitrary ring unit is included in each local carrier before the field
square equation is used; it is never confused with a raw fractional element. -/
theorem k28_jointUnitCharacterCover_of_unitSquareCover
    {α ι : Type*} [Fintype α] [Fintype ι]
    (L : α → PrimeLocalCharacter (R := 𝓞 K28Cubic.K) (K := K28Cubic.K))
    {u : ι → (𝓞 K28Cubic.K)ˣ}
    (h : binaryUnitSquareCover (R := 𝓞 K28Cubic.K) (K := K28Cubic.K) u) :
    jointUnitCharacterCover L u := by
  intro v
  obtain ⟨e, z, hz⟩ := h v
  refine ⟨e, fun i => ?_⟩
  change integralUnitEval (L i) v =
    integralUnitEval (L i) (unitRepresentativeProduct u (binaryExponent e))
  let V : (L i).residue.carrier :=
    ⟨fieldUnitOfAlgebraUnit v, (L i).residue.integral_unit_mem v⟩
  let U : (L i).residue.carrier :=
    ⟨fieldUnitOfAlgebraUnit (unitRepresentativeProduct u (binaryExponent e)),
      (L i).residue.integral_unit_mem _⟩
  have hzmem : z ∈ (L i).residue.carrier :=
    (L i).residue.square_root_mem z (by
      rw [← hz]
      exact mul_mem ((L i).residue.integral_unit_mem v)
        ((L i).residue.integral_unit_mem _))
  let Z : (L i).residue.carrier := ⟨z, hzmem⟩
  have hprod : V * U = Z ^ 2 := by
    apply Subtype.ext
    exact hz
  have hone : integralUnitEval (L i) v *
      integralUnitEval (L i) (unitRepresentativeProduct u (binaryExponent e)) = 1 := by
    calc
      _ = (L i).residue.eval V * (L i).residue.eval U := rfl
      _ = 1 := by rw [← (L i).residue.eval_mul, hprod, (L i).residue.eval_square]
  rcases integralUnitEval_dichotomy (L i) v with hv | hv <;>
    rcases integralUnitEval_dichotomy (L i)
      (unitRepresentativeProduct u (binaryExponent e)) with hu | hu
  · simp [hv, hu]
  · rw [hv, hu] at hone; norm_num at hone
  · rw [hv, hu] at hone; norm_num at hone
  · simp [hv, hu]

/-- Dirichlet's genuine fundamental system supplies an unconditional joint
cover for the actual K28 field; no numerical unit basis is claimed here. -/
theorem k28_jointUnitCharacterCover_rankTwoSignedFundSystem
    (L : Fin 3 → PrimeLocalCharacter (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)) :
    jointUnitCharacterCover L
      (rankTwoSignedFundSystem K28Cubic.K K28_units_rank_eq_two) :=
  k28_jointUnitCharacterCover_of_unitSquareCover
    L binaryUnitSquareCover_K28_rankTwoFundSystem

/-- Conditional instantiation for an explicit pair of algebraic units and all
four nonzero signed cross-products.  Those inputs are still required verbatim;
the theorem does not extract their non-square evidence or ring-unit status. -/
theorem k28_jointUnitCharacterCover_signedUnitFamily_of_pair_and_cross
    (L : Fin 3 → PrimeLocalCharacter (R := 𝓞 K28Cubic.K) (K := K28Cubic.K))
    (u : Fin 2 → (𝓞 K28Cubic.K)ˣ)
    (hpair : binaryFieldSquareIndependent (R := 𝓞 K28Cubic.K)
      (K := K28Cubic.K) u)
    (hcross : ∀ e : Fin 2 → ZMod 2, e ≠ 0 →
      ¬ ∃ z : K28Cubic.Kˣ, (-1 : K28Cubic.Kˣ) *
        fieldUnitOfAlgebraUnit (R := 𝓞 K28Cubic.K) (K := K28Cubic.K)
          (unitRepresentativeProduct u (binaryExponent e)) = z ^ 2) :
    jointUnitCharacterCover L (signedUnitFamily u) :=
  k28_jointUnitCharacterCover_of_unitSquareCover L
    (binaryUnitSquareCover_signedUnitFamily_of_pair_and_cross u hpair hcross)

end

#print sig k28_jointUnitCharacterCover_of_unitSquareCover
#print sig k28_jointUnitCharacterCover_rankTwoSignedFundSystem
#print sig k28_jointUnitCharacterCover_signedUnitFamily_of_pair_and_cross
#print axioms k28_jointUnitCharacterCover_of_unitSquareCover
#print axioms k28_jointUnitCharacterCover_rankTwoSignedFundSystem
#print axioms k28_jointUnitCharacterCover_signedUnitFamily_of_pair_and_cross
assert_axioms_only k28_jointUnitCharacterCover_of_unitSquareCover
assert_axioms_only k28_jointUnitCharacterCover_rankTwoSignedFundSystem
assert_axioms_only k28_jointUnitCharacterCover_signedUnitFamily_of_pair_and_cross

end Elkies28.K28JointUnitCharacterCover
