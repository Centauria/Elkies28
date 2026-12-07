import BKUnits
import SelmerUnitClass
import TotalRealK28

open NumberField

namespace Elkies28.UnitSquares

noncomputable abbrev SquareClasses (K : Type*) [Field K] [NumberField K] :=
  ModN (Additive (𝓞 K)ˣ) 2

section Generic

variable (K : Type*) [Field K] [NumberField K]

lemma sq_of_mem_twoTorsion {x : (𝓞 K)ˣ}
    (hx : Additive.ofMul x ∈ Submodule.torsionBy ℤ (Additive (𝓞 K)ˣ) 2) : x ^ 2 = 1 := by
  have h : (2 : ℕ) • Additive.ofMul x = 0 := AddSubgroup.torsionBy.nsmul_iff.mp hx
  simpa [pow_two, two_nsmul] using congrArg Additive.toMul h

lemma twoTorsion_of_sq {x : (𝓞 K)ˣ} (hx : x ^ 2 = 1) :
    Additive.ofMul x ∈ Submodule.torsionBy ℤ (Additive (𝓞 K)ˣ) 2 := by
  have h : (2 : ℕ) • Additive.ofMul x = 0 := by
    simpa [pow_two, two_nsmul] using congrArg Additive.ofMul hx
  exact AddSubgroup.torsionBy.nsmul_iff.mpr h

lemma sq_of_unit_torsion [IsTotallyReal K] (hdeg : Module.finrank ℚ K = 3)
    {x : (𝓞 K)ˣ} (hx : x ∈ NumberField.Units.torsion K) : x ^ 2 = 1 := by
  have horder := Elkies28.BKUnits.orderOf_le_two_of_mem_torsion (K := K) hdeg x hx
  have hfin : IsOfFinOrder x := hx
  have hpos := hfin.orderOf_pos
  have hdvd : orderOf x ∣ 2 := by
    have h : orderOf x = 1 ∨ orderOf x = 2 := by omega
    rcases h with h | h <;> rw [h] <;> norm_num
  exact @orderOf_dvd_iff_pow_eq_one ((𝓞 K)ˣ) _ x 2 |>.mp hdvd

private noncomputable def unitTwoTorsionEquiv [IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 3) :
    Submodule.torsionBy ℤ (Additive (𝓞 K)ˣ) 2 ≃ NumberField.Units.torsion K :=
  (Equiv.subtypeEquiv (Additive.ofMul : (𝓞 K)ˣ ≃ Additive (𝓞 K)ˣ)
    (fun x => ⟨twoTorsion_of_sq K ∘ sq_of_unit_torsion K hdeg,
      fun h => isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num,
        sq_of_mem_twoTorsion K h⟩⟩)).symm

lemma natCard_twoTorsion_units [IsTotallyReal K] (hdeg : Module.finrank ℚ K = 3) :
    Nat.card (Submodule.torsionBy ℤ (Additive (𝓞 K)ˣ) 2) = 2 := by
  rw [Nat.card_congr (unitTwoTorsionEquiv K hdeg)]
  exact Elkies28.BKUnits.torsionOrder_eq_two hdeg

/-- No explicit unit generators needed: the quotient of the integral unit group by
squares has order `2^(Units.rank K + 1)` for a totally real cubic field. -/
theorem natCard_unit_modPow_squares [IsTotallyReal K] (hdeg : Module.finrank ℚ K = 3) :
    Nat.card ((𝓞 K)ˣ ⧸ (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) =
      2 ^ (NumberField.Units.rank K + 1) := by
  have ht : Nat.card (Submodule.torsionBy ℤ (Additive (𝓞 K)ˣ) (((2 : ℕ) : ℤ))) = 2 := by
    simpa using natCard_twoTorsion_units K hdeg
  rw [SelmerUnitClass.natCard_quotPow_eq_natCard_modN (n := 2),
    ModN.natCard_modN, NumberField.Units.finrank_eq, ht, pow_succ]

theorem finrank_unitSquareClasses [IsTotallyReal K] (hdeg : Module.finrank ℚ K = 3) :
    Module.finrank (ZMod 2) (SquareClasses K) = NumberField.Units.rank K + 1 := by
  letI : Module.Finite (ZMod 2) (SquareClasses K) := modN_finite_fix _ 2
  letI : Finite (SquareClasses K) := Module.finite_of_finite (ZMod 2)
  have hc := natCard_unit_modPow_squares K hdeg
  rw [SelmerUnitClass.natCard_quotPow_eq_natCard_modN (n := 2),
    Module.natCard_eq_pow_finrank (K := ZMod 2)] at hc
  exact (Nat.pow_right_injective (a := 2) (by norm_num)) (by simpa using hc)

end Generic

/-- Concrete Elkies K28 unit square-class dimension. -/
theorem finrank_K28_squareClasses :
    Module.finrank (ZMod 2) (SquareClasses K28Cubic.K) = 3 := by
  rw [finrank_unitSquareClasses K28Cubic.K K28Cubic.finrank_K,
    Elkies28.BKUnits.units_rank_eq_two K28Cubic.finrank_K]

/-- Concrete Elkies K28 unit square-class cardinality. -/
theorem natCard_K28_modPow_squares :
    Nat.card ((𝓞 K28Cubic.K)ˣ ⧸
      (powMonoidHom 2 : (𝓞 K28Cubic.K)ˣ →* (𝓞 K28Cubic.K)ˣ).range) = 8 := by
  rw [natCard_unit_modPow_squares K28Cubic.K K28Cubic.finrank_K,
    Elkies28.BKUnits.units_rank_eq_two K28Cubic.finrank_K]
  norm_num

#print axioms Elkies28.UnitSquares.natCard_twoTorsion_units
#print axioms Elkies28.UnitSquares.natCard_unit_modPow_squares
#print axioms Elkies28.UnitSquares.finrank_unitSquareClasses
#print axioms Elkies28.UnitSquares.finrank_K28_squareClasses
#print axioms Elkies28.UnitSquares.natCard_K28_modPow_squares

end Elkies28.UnitSquares
