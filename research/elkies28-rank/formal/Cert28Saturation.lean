/-
Actual mod-two saturation of the 28-point certificate in `LowerBoundLocal`.

The old lower-bound proof only retains `28 ≤ finrank`.  Here the same checked
local characters are used through the general half-saturation lemmas to retain
an explicit saturated free lattice.  No new arithmetic data are assumed.
-/
import LowerBoundLocal
import Elkies28F2HalfSaturation_M3
set_option maxHeartbeats 1000000

open WeierstrassCurve
open ECCompute

namespace Elkies28.Cert28Saturation

/-- The 28 certified points on the short model generate a saturated free
lattice: they are integrally independent, their span satisfies `L ∩ 2E = 2L`,
and absence of rational 2-torsion prevents a point outside `L` from having its
double in `L`. -/
theorem cert28_saturated_free :
    ∃ q : Fin cert28.ρ → (curveQ cert28.a₂ cert28.a₄ cert28.a₆).toAffine.Point,
      LinearIndependent ℤ q ∧
      Elkies28HalfSat.lat q ⊓
          Elkies28HalfSat.doubleTop (curveQ cert28.a₂ cert28.a₄ cert28.a₆).toAffine.Point =
        Elkies28HalfSat.doubleSub (Elkies28HalfSat.lat q) ∧
      ∀ {R : (curveQ cert28.a₂ cert28.a₄ cert28.a₆).toAffine.Point},
        R + R ∈ Elkies28HalfSat.lat q → R ∈ Elkies28HalfSat.lat q := by
  classical
  obtain ⟨hlenP, hlenL, hlenB, hlenM, hlenQ, hpt, hlsP, hlsC, hB, hinv, htors⟩ :=
    cert28_valid
  set pt : Fin cert28.ρ → ℚ × ℚ := fun i ↦ cert28.points[i]
  set ls : Fin cert28.ρ → ℕ × ℤ := fun j ↦ cert28.labels[j]
  replace hlsP (j : Fin cert28.ρ) : (ls j).1.Prime :=
    checkPrimes_true hlsP _ (List.getElem_mem _)
  replace hlsC (j : Fin cert28.ρ) :
      DescentHyp cert28.a₂ cert28.a₄ cert28.a₆ (ls j).1 (ls j).2 :=
    descentHyp_of_checkLabels hlsC (List.getElem_mem _) (hlsP j)
  replace hpt (i : Fin cert28.ρ) :
      (curveQ cert28.a₂ cert28.a₄ cert28.a₆).toAffine.Equation (pt i).1 (pt i).2 :=
    checkPoints_iff.mp hpt _ (List.getElem_mem _)
  have hBmat : ∀ i j, F2Invert.toMat cert28.B cert28.ρ i j =
      (lambdaBitK cert28.a₂ cert28.a₄ (ls j).1 (qrMask (ls j).1)
        ((ls j).2 % (ls j).1).toNat (pt i).1.num.toNat
        (-(pt i).1.num).toNat (pt i).1.den : ZMod 2) :=
    checkB_true hlenB hlenP hlenL hlenQ hB
  let E : Type := (curveQ cert28.a₂ cert28.a₄ cert28.a₆).toAffine.Point
  have hρpos : 0 < cert28.ρ := by norm_num [cert28]
  have hΔ : (curveQ cert28.a₂ cert28.a₄ cert28.a₆).Δ ≠ 0 :=
    fun hΔ0 ↦ (hlsC ⟨0, hρpos⟩).discr (by simp [hΔ0])
  have hns (i : Fin cert28.ρ) :
      (curveQ cert28.a₂ cert28.a₄ cert28.a₆).toAffine.Nonsingular (pt i).1 (pt i).2 :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (hpt i)
  let g : Fin cert28.ρ → E := fun i ↦ .some (pt i).1 (pt i).2 (hns i)
  set φ : E →+ (Fin cert28.ρ → ZMod 2) :=
    AddMonoidHom.pi (fun j ↦ lambdaHom (hlsC j)) with hφ
  have hrow : (fun i ↦ φ (g i)) = (F2Invert.toMat cert28.B cert28.ρ).row := by
    ext i j
    rw [hφ, AddMonoidHom.pi_apply, lambdaHom_apply, ← lambdaBitK_eq (hlsC j) (hns i)
      (intResNat_cast (hlsC j).prime.ne_zero)
      (Int.toNat_sub_toNat_neg (pt i).1.num).symm rfl]
    simp [hBmat, g]
  have hindep : LinearIndependent (ZMod 2) (fun i ↦ φ (g i)) := by
    rw [hrow]
    exact Matrix.linearIndependent_rows_of_isUnit (F2Invert.checkInv_isUnit hlenB hlenM hinv)
  rw [hrow] at hindep
  have hker : ∀ x : Fin cert28.ρ → ZMod 2,
      (∀ j, ∑ i, x i * F2Invert.toMat cert28.B cert28.ρ i j = 0) → x = 0 := by
    intro x hx
    have hzero : ∑ i, x i • (F2Invert.toMat cert28.B cert28.ρ).row i = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      exact hx j
    have hxi := (Fintype.linearIndependent_iff.mp hindep) x hzero
    funext i
    exact hxi i
  have hM : ∀ i j, lambdaHom (hlsC j) (g i) =
      F2Invert.toMat cert28.B cert28.ρ i j := by
    intro i j
    have hij := congrFun (congrFun hrow i) j
    simpa only [hφ, AddMonoidHom.pi_apply, Matrix.row_apply] using hij
  have hcard : (curveQ cert28.a₂ cert28.a₄ cert28.a₆).twoTorsionPoints.ncard ≤ 1 := by
    simpa only [cert28, pow_zero] using htors
  have h2 : Elkies28HalfSat.NoTwoTorsion E := by
    intro P hP
    exact ((Set.ncard_le_one).mp hcard) P hP 0
      (by simp [WeierstrassCurve.twoTorsionPoints])
  refine ⟨g, ?_, ?_, ?_⟩
  · exact Elkies28HalfSat.linearIndependent_of_noTwoTorsion g
      (fun j ↦ lambdaHom (hlsC j)) _ hM hker h2
  · exact Elkies28HalfSat.inf_double_eq_double g
      (fun j ↦ lambdaHom (hlsC j)) _ hM hker
  · intro R hR
    exact Elkies28HalfSat.no_half_outside g
      (fun j ↦ lambdaHom (hlsC j)) _ hM hker h2 hR

#print axioms Elkies28.Cert28Saturation.cert28_saturated_free

end Elkies28.Cert28Saturation

namespace Elkies28.Cert28Saturation

/-- The full long-model curve underlying the pinned affine `elkies28`. -/
abbrev originalCurve : WeierstrassCurve ℚ :=
  ⟨1, -1, 1, -20067762415575526585033208209338542750930230312178956502,
    34481611795030556467032985690390720374855944359319180361266008296291939448732243429⟩

/-- The same change of variables used in the original lower-bound certificate. -/
def toShortChange : VariableChange ℚ :=
  ⟨(Units.mk0 2 two_ne_zero)⁻¹, 0, 0, 0⟩ * originalCurve.toCharNeTwoNF

theorem toShortChange_spec :
    toShortChange • originalCurve = curveQ cert28.a₂ cert28.a₄ cert28.a₆ := by
  have h₂ : (1 : ℤ) ^ 2 + 4 * (-1) = cert28.a₂ := rfl
  have h₄ : 16 * (-20067762415575526585033208209338542750930230312178956502) +
      8 * 1 * 1 = cert28.a₄ := rfl
  have h₆ : 64 * 34481611795030556467032985690390720374855944359319180361266008296291939448732243429 +
      16 * 1 ^ 2 = cert28.a₆ := rfl
  rw [toShortChange, mul_smul, ← h₂, ← h₄, ← h₆]
  ext <;> simp [originalCurve, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, curve] <;> grind

/-- On the original long model, the 28 transported certified points are
integrally independent and their lattice has no outside halves. -/
theorem cert28_original_half_saturated_free :
    ∃ q : Fin cert28.ρ → originalCurve.toAffine.Point,
      LinearIndependent ℤ q ∧
      ∀ {R : originalCurve.toAffine.Point},
        R + R ∈ Elkies28HalfSat.lat q → R ∈ Elkies28HalfSat.lat q := by
  classical
  let e : originalCurve.toAffine.Point ≃+
      (curveQ cert28.a₂ cert28.a₄ cert28.a₆).toAffine.Point :=
    toShortChange_spec ▸ toShortChange.pointAddEquiv
  obtain ⟨q, hqi, -, hqhalf⟩ := cert28_saturated_free
  let q' : Fin cert28.ρ → originalCurve.toAffine.Point := fun i ↦ e.symm (q i)
  refine ⟨q', ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff] at hqi ⊢
    intro c hc i
    apply hqi c _ i
    simpa only [q', map_sum, map_zsmul, map_zero, e.apply_symm_apply] using congrArg e hc
  · intro R hR
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hR
    have heR : e R + e R ∈ Elkies28HalfSat.lat q := by
      rw [Elkies28HalfSat.lat, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨c, ?_⟩
      simpa only [q', map_add, map_sum, map_zsmul, e.apply_symm_apply] using congrArg e hc
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hqhalf heR)
    rw [Elkies28HalfSat.lat, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨d, ?_⟩
    apply e.injective
    simpa only [q', map_sum, map_zsmul, e.apply_symm_apply] using hd

/-- The transported family is literally on the pinned affine curve. -/
example : originalCurve.toAffine = EllipticCurveRank.WeierstrassCurve.elkies28 := rfl

/-- Literal pinned-type form of `cert28_original_half_saturated_free`. -/
theorem cert28_elkies28_half_saturated_free :
    ∃ q : Fin 28 → EllipticCurveRank.WeierstrassCurve.elkies28.Point,
      LinearIndependent ℤ q ∧
      ∀ {R : EllipticCurveRank.WeierstrassCurve.elkies28.Point},
        R + R ∈ Elkies28HalfSat.lat q → R ∈ Elkies28HalfSat.lat q :=
  cert28_original_half_saturated_free

#print axioms Elkies28.Cert28Saturation.toShortChange_spec
#print axioms Elkies28.Cert28Saturation.cert28_original_half_saturated_free
#print axioms Elkies28.Cert28Saturation.cert28_elkies28_half_saturated_free

end Elkies28.Cert28Saturation
