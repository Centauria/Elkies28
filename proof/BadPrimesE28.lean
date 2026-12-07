/-
Copyright: draft contributed to the Elkies-28 rank project.

# The literal bad-prime set of the normalized Elkies-28 model

`ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)` is the place-set that the closed
Selmer/Kummer descent theorem `rank_elkies28_le_normalSelmer` is stated over.  By
definition (descent API in `LowerBoundLocal.lean`) it is

  `{v | v(2) ≠ 1} ∪ {v | v(Δ) ≠ 1} ∪ Supp(a₂) ∪ Supp(a₄) ∪ Supp(a₆)`

with `Supp(x) = {v | 1 < v(x)}`.

This file proves that for the *normalized* model the three coefficient supports are
**redundant**: they are already contained in `{v | v(2) ≠ 1}`.  The reason is purely
arithmetic: the normalized coefficients have denominators only powers of two,

  `a₂ = -3/4`,  `2 a₄ = A₄`,  `4 a₆ = A₆`

with `A₄ = 2 a₄^{raw} + 1`, `A₆ = 4 a₆^{raw} + 1` integers (and odd), so at any place
`v` with `v(2) = 1` all three coefficients are integral at `v`.

Consequently the literal bad set is exactly

  `{v | v(2) ≠ 1} ∪ {v | v(Δ) ≠ 1}`,

and since `Δ(e28Normal) = ΔZ` (the integer discriminant of the pinned model),

  `badPrimes = {v | v(2) ≠ 1} ∪ {v | v(ΔZ) ≠ 1}`.

So no numerator prime of `a₄` or `a₆` can enter the bad set, and every bad place is a
place of `ℚ` above the integer `2 * ΔZ` (`natGenerator_dvd_two_mul_ΔZ`).  Combined with
the completeness of the factorisation of `ΔZ` in `BKLocalConstants.lean`
(`ElkiesBK.prime_dvd_ΔZ`), every bad place is one of the twelve listed primes; the only
non-kernel input there is primality of the two large factors `P₁`, `P₂`
(`natGenerator_mem_badList`).
-/
import DescentToSelmer
import BKLocalConstants
import NormalFieldModels

open WeierstrassCurve NumberField

namespace ElkiesBadPrimes

noncomputable section

open IsDedekindDomain

variable {v : HeightOneSpectrum (𝓞 ℚ)}

/-! ## 1. The discriminant of the normalized model -/

/-- The discriminant of the normalized model is the integer discriminant `ΔZ` of the
pinned model: the normalization `toCharNeTwoNF` has scaling factor `u = 1`. -/
theorem Δ_e28Normal : ElkiesDescent.e28Normal.Δ = (ElkiesBK.ΔZ : ℚ) := by
  unfold ElkiesDescent.e28Normal
  rw [WeierstrassCurve.variableChange_Δ, EllipticCurveRank.WeierstrassCurve.Δ_elkies28]
  simp [WeierstrassCurve.toCharNeTwoNF, ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2]
  ring

/-! ## 2. Clearing denominators of the three coefficients -/

/-- `A₄ = 2 a₄ + 1` as an integer (denominator cleared). -/
def A4Z : ℤ := 2 * ElkiesBK.a4 + 1

/-- `A₆ = 4 a₆ + 1` as an integer (denominator cleared). -/
def A6Z : ℤ := 4 * ElkiesBK.a6 + 1

theorem four_mul_a₂ : (4 : ℚ) * ElkiesDescent.e28Normal.a₂ = (-3 : ℚ) := by
  rw [Elkies28.NormalFieldModels.e28Normal_a₂]; norm_num

theorem two_mul_a₄ : (2 : ℚ) * ElkiesDescent.e28Normal.a₄ = (A4Z : ℚ) := by
  rw [Elkies28.NormalFieldModels.e28Normal_a₄]
  unfold A4Z ElkiesBK.a4
  norm_num

theorem four_mul_a₆ : (4 : ℚ) * ElkiesDescent.e28Normal.a₆ = (A6Z : ℚ) := by
  rw [Elkies28.NormalFieldModels.e28Normal_a₆]
  unfold A6Z ElkiesBK.a6
  norm_num

/-! ## 3. Integrality of the three coefficients at places with `v(2) = 1` -/

theorem valuation_four (hv : v.valuation ℚ 2 = 1) : v.valuation ℚ (4 : ℚ) = 1 := by
  have h : (4 : ℚ) = 2 * 2 := by norm_num
  rw [h, map_mul, hv, mul_one]

theorem valuation_intCast_le_one (z : ℤ) : v.valuation ℚ (z : ℚ) ≤ 1 := by
  have h : (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ) := (map_intCast _ z).symm
  rw [h]
  exact v.valuation_le_one _

theorem valuation_two_le_one : v.valuation ℚ (2 : ℚ) ≤ 1 := by
  have h : (2 : ℚ) = algebraMap (𝓞 ℚ) ℚ (2 : 𝓞 ℚ) := (map_natCast _ 2).symm
  rw [h]
  exact v.valuation_le_one _

theorem valuation_ΔZ_le_one : v.valuation ℚ (ElkiesBK.ΔZ : ℚ) ≤ 1 := by
  have h : (ElkiesBK.ΔZ : ℚ) = algebraMap (𝓞 ℚ) ℚ (ElkiesBK.ΔZ : 𝓞 ℚ) :=
    (map_natCast _ _).symm
  rw [h]
  exact v.valuation_le_one _

/-- `Supp(a₂) ⊆ {v | v(2) ≠ 1}`. -/
theorem valuation_a₂_le_one (hv : v.valuation ℚ 2 = 1) :
    v.valuation ℚ ElkiesDescent.e28Normal.a₂ ≤ 1 := by
  have hkey : v.valuation ℚ (4 : ℚ) * v.valuation ℚ ElkiesDescent.e28Normal.a₂ =
      v.valuation ℚ (-3 : ℚ) := by
    rw [← map_mul, four_mul_a₂]
  rw [valuation_four hv, one_mul] at hkey
  rw [hkey]
  exact valuation_intCast_le_one _

/-- `Supp(a₄) ⊆ {v | v(2) ≠ 1}`. -/
theorem valuation_a₄_le_one (hv : v.valuation ℚ 2 = 1) :
    v.valuation ℚ ElkiesDescent.e28Normal.a₄ ≤ 1 := by
  have hkey : v.valuation ℚ (2 : ℚ) * v.valuation ℚ ElkiesDescent.e28Normal.a₄ =
      v.valuation ℚ (A4Z : ℚ) := by
    rw [← map_mul, two_mul_a₄]
  rw [hv, one_mul] at hkey
  rw [hkey]
  exact valuation_intCast_le_one _

/-- `Supp(a₆) ⊆ {v | v(2) ≠ 1}`. -/
theorem valuation_a₆_le_one (hv : v.valuation ℚ 2 = 1) :
    v.valuation ℚ ElkiesDescent.e28Normal.a₆ ≤ 1 := by
  have hkey : v.valuation ℚ (4 : ℚ) * v.valuation ℚ ElkiesDescent.e28Normal.a₆ =
      v.valuation ℚ (A6Z : ℚ) := by
    rw [← map_mul, four_mul_a₆]
  rw [valuation_four hv, one_mul] at hkey
  rw [hkey]
  exact valuation_intCast_le_one _

/-! ## 4. The bad-prime set: coefficient supports are redundant -/

/-- **The literal bad-prime set of the normalized model.**  The three coefficient
supports in the definition of `badPrimes` contribute nothing beyond the 2-adic part. -/
theorem mem_badPrimes_iff :
    v ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) ↔
      v.valuation ℚ 2 ≠ 1 ∨ v.valuation ℚ (ElkiesBK.ΔZ : ℚ) ≠ 1 := by
  have hA : 1 < v.valuation ℚ ElkiesDescent.e28Normal.a₂ → v.valuation ℚ 2 ≠ 1 :=
    fun h h2 ↦ absurd (valuation_a₂_le_one h2) (not_le.mpr h)
  have hB : 1 < v.valuation ℚ ElkiesDescent.e28Normal.a₄ → v.valuation ℚ 2 ≠ 1 :=
    fun h h2 ↦ absurd (valuation_a₄_le_one h2) (not_le.mpr h)
  have hC : 1 < v.valuation ℚ ElkiesDescent.e28Normal.a₆ → v.valuation ℚ 2 ≠ 1 :=
    fun h h2 ↦ absurd (valuation_a₆_le_one h2) (not_le.mpr h)
  unfold WeierstrassCurve.Affine.badPrimes
  simp only [Set.mem_union, Set.mem_ofPred_eq, HeightOneSpectrum.Support, Δ_e28Normal]
  tauto

/-- Set-level form of `mem_badPrimes_iff`. -/
theorem badPrimes_eq :
    ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)
      = {v | v.valuation ℚ 2 ≠ 1} ∪ {v | v.valuation ℚ (ElkiesBK.ΔZ : ℚ) ≠ 1} := by
  ext w
  simpa using mem_badPrimes_iff (v := w)

end

/-! ## 6. Axiom audit -/

#print axioms ElkiesBadPrimes.Δ_e28Normal
#print axioms ElkiesBadPrimes.four_mul_a₂
#print axioms ElkiesBadPrimes.two_mul_a₄
#print axioms ElkiesBadPrimes.four_mul_a₆
#print axioms ElkiesBadPrimes.valuation_a₂_le_one
#print axioms ElkiesBadPrimes.valuation_a₄_le_one
#print axioms ElkiesBadPrimes.valuation_a₆_le_one
#print axioms ElkiesBadPrimes.mem_badPrimes_iff
#print axioms ElkiesBadPrimes.badPrimes_eq

end ElkiesBadPrimes
