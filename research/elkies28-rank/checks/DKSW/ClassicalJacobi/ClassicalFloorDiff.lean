import Lib.Cyclotomic.Stickelberger
import Lib.Cyclotomic.Voronoi

/-!
# Finite Fourier formulas for the classical Stickelberger coefficients

This file proves the arithmetic part of the dictionary between the Jacobi-unit
valuations (`floorDiff`) and Dirichlet `L`-values. No class-group or unit
hypothesis is introduced. The remaining special-value identification at zero
is kept separate from the finite sum identities.
-/

noncomputable section

namespace New.OddPart

open Int Finset DirichletCharacter ZMod QZ

variable {N c : ℕ} [NeZero N]

/-- The canonical representative of a residue class in `ℚ/ℤ`. -/
lemma fracRep_ofZMod (a : ZMod N) :
    (ofZMod N a).fracRep = (a.val : ℚ) / N := by
  rw [ofZMod_apply, QZ.fracRep_mk, Int.fract_eq_self]
  exact ⟨by positivity, (div_lt_one (by exact_mod_cast NeZero.pos N)).mpr
    (by exact_mod_cast a.val_lt)⟩

/-- `floorDiff` is odd as a function on `ℚ/ℤ`. -/
lemma floorDiff_neg (c : ℕ) (x : QZ) : floorDiff c (-x) = -floorDiff c x := by
  simp [floorDiff]

/-- The floor of a natural multiple is the corresponding carry in `ℚ/ℤ`. -/
lemma floor_nsmul_fracRep (c : ℕ) (x : QZ) :
    (⌊(c : ℚ) * x.fracRep⌋ : ℚ) = c * x.fracRep - (c • x).fracRep := by
  have hfr : (c • x).fracRep = Int.fract ((c : ℚ) * x.fracRep) := by
    calc
      (c • x).fracRep = (c • QZ.mk x.fracRep).fracRep := by rw [QZ.mk_fracRep]
      _ = (QZ.mk ((c : ℚ) * x.fracRep)).fracRep := by
        congr 2
      _ = Int.fract ((c : ℚ) * x.fracRep) := QZ.fracRep_mk _
  rw [← Int.self_sub_fract ((c : ℚ) * x.fracRep), ← hfr]

#print axioms New.OddPart.fracRep_ofZMod
#print axioms New.OddPart.floorDiff_neg
#print axioms New.OddPart.floor_nsmul_fracRep

end New.OddPart

namespace New.OddPart

open Int Finset DirichletCharacter ZMod QZ

variable {N c : ℕ} [NeZero N]

lemma floor_nsmul_fracRep_complex (c : ℕ) (x : QZ) :
    (⌊(c : ℚ) * x.fracRep⌋ : ℂ) =
      (c : ℂ) * (x.fracRep : ℂ) - ((c • x).fracRep : ℂ) := by
  exact_mod_cast floor_nsmul_fracRep c x

/-- Oddness lets the two floor sums in `floorDiff` be identified. -/
lemma sum_mul_floorDiff_eq_two_mul_sum_floor (χ : DirichletCharacter ℂ N)
    (hχ : χ.Odd) (c : ℕ) :
    (∑ a : ZMod N, χ a * (floorDiff c (ofZMod N a) : ℂ)) =
      2 * ∑ a : ZMod N, χ a * (⌊(c : ℚ) * (ofZMod N a).fracRep⌋ : ℂ) := by
  have hneg :
      (∑ a : ZMod N, χ a * (⌊(c : ℚ) * (-ofZMod N a).fracRep⌋ : ℂ)) =
        -∑ a : ZMod N, χ a * (⌊(c : ℚ) * (ofZMod N a).fracRep⌋ : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun a ↦ ?_)
    simp [hχ.eval_neg]
  simp only [floorDiff, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hneg]
  ring

/-- Multiplication by a coprime residue contributes the inverse character value. -/
lemma sum_mul_nsmul_fracRep (χ : DirichletCharacter ℂ N) (hc : c.Coprime N) :
    (∑ a : ZMod N, χ a * ((c • ofZMod N a).fracRep : ℂ)) =
      (χ c)⁻¹ * ∑ a : ZMod N, χ a * ((ofZMod N a).fracRep : ℂ) := by
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime c hc
  have hu : (u : ZMod N) = (c : ZMod N) := ZMod.coe_unitOfCoprime c hc
  have hcunit : IsUnit (c : ZMod N) := ⟨u, hu⟩
  have hchar : χ (c : ZMod N) ≠ 0 := (hcunit.map χ).ne_zero
  have hmap (a : ZMod N) : c • ofZMod N a = ofZMod N ((u : ZMod N) * a) := by
    calc
      c • ofZMod N a = ofZMod N (c • a) := (map_nsmul (ofZMod N) c a).symm
      _ = ofZMod N ((c : ZMod N) * a) := by rw [nsmul_eq_mul]
      _ = ofZMod N ((u : ZMod N) * a) := by rw [hu]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv u.mulLeft _ _ (fun a ↦ ?_)
  rw [hmap]
  change χ a * ((ofZMod N ((u : ZMod N) * a)).fracRep : ℂ) =
    (χ c)⁻¹ * (χ ((u : ZMod N) * a) * ((ofZMod N ((u : ZMod N) * a)).fracRep : ℂ))
  rw [show χ ((u : ZMod N) * a) = χ (u : ZMod N) * χ a from map_mul χ _ _, hu]
  field_simp

lemma sum_fracRep_ofZMod (χ : DirichletCharacter ℂ N) :
    (∑ a : ZMod N, χ a * ((ofZMod N a).fracRep : ℂ)) =
      (∑ a : ZMod N, χ a * (a.val : ℂ)) / N := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ ↦ ?_)
  rw [fracRep_ofZMod]
  push_cast
  ring

/-- The finite arithmetic Fourier transform of the Jacobi valuation word. -/
theorem sum_mul_floorDiff_eq_bernoulli_sum (χ : DirichletCharacter ℂ N)
    (hχ : χ.Odd) (hc : c.Coprime N) :
    (∑ a : ZMod N, χ a * (floorDiff c (ofZMod N a) : ℂ)) =
      2 * ((c : ℂ) - (χ c)⁻¹) * (∑ a : ZMod N, χ a * (a.val : ℂ)) / N := by
  rw [sum_mul_floorDiff_eq_two_mul_sum_floor χ hχ c]
  simp_rw [floor_nsmul_fracRep_complex, mul_sub, Finset.sum_sub_distrib]
  have hfirst :
      (∑ a : ZMod N, χ a * ((c : ℂ) * ((ofZMod N a).fracRep : ℂ))) =
        (c : ℂ) * ∑ a : ZMod N, χ a * ((ofZMod N a).fracRep : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [hfirst, sum_mul_nsmul_fracRep χ hc, sum_fracRep_ofZMod]
  ring

#print axioms New.OddPart.floor_nsmul_fracRep_complex
#print axioms New.OddPart.sum_mul_floorDiff_eq_two_mul_sum_floor
#print axioms New.OddPart.sum_mul_nsmul_fracRep
#print axioms New.OddPart.sum_fracRep_ofZMod
#print axioms New.OddPart.sum_mul_floorDiff_eq_bernoulli_sum

end New.OddPart
