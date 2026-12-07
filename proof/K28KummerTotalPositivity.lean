import TotalRealK28
import K28KummerWitnessData
import Lib.ClassField.Places.Ideles

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-
Finite total-positivity certificates for the recovered χ110 and χ101
ring-of-integers products.  All numerical root brackets, factor signs, and
negative-factor parity counts are checked by Lean itself.  In particular, all
948 bounded chunk certificates use ordinary `decide`; structural list lemmas
lift them to the full products.  No `native_decide`, interval documentation, or
external JSON is an input to the proofs.
-/


/- From independently checked prototype: PositivityPrototype.lean. -/
open Polynomial NumberField
open Elkies28.K28KummerWitness

namespace Elkies28.K28PositivityPrototype

noncomputable section

/-- Any real ring hom is one of the three root embeddings, so total positivity
reduces to positivity at the three real roots of the K28 cubic. -/
theorem isTotallyPositive_of_forall_realEmb {x : K28Cubic.K}
    (h : ∀ (r : ℝ) (hr : K28Cubic.hR.eval r = 0),
      0 < K28TotallyReal.realEmb r hr x) : New.IsTotallyPositive x := by
  intro φ
  obtain ⟨r, hr, heq⟩ := K28TotallyReal.eq_cplxEmb_of_embedding
    ((algebraMap ℝ ℂ).comp φ)
  have hx := RingHom.congr_fun heq x
  have hxr : φ x = K28TotallyReal.realEmb r hr x := by
    apply Complex.ofReal_injective
    simpa [K28TotallyReal.cplxEmb] using hx
  rw [hxr]
  exact h r hr

/-- It suffices to certify the product separately at each real root. -/
theorem product_isTotallyPositive_of_forall_realEmb (data : List (ℚ × ℕ))
    (h : ∀ (r : ℝ) (hr : K28Cubic.hR.eval r = 0),
      0 < K28TotallyReal.realEmb r hr (product data)) :
    New.IsTotallyPositive (product data) :=
  isTotallyPositive_of_forall_realEmb h

/-- A product certificate can instead be given for the list of embedded factors. -/
theorem product_isTotallyPositive_of_list_prod (data : List (ℚ × ℕ))
    (h : ∀ (r : ℝ) (hr : K28Cubic.hR.eval r = 0),
      0 < ((data.map fun x => K28TotallyReal.realEmb r hr
        (relationFactor x.1 x.2)).prod)) :
    New.IsTotallyPositive (product data) := by
  apply product_isTotallyPositive_of_forall_realEmb data
  intro r hr
  simpa only [product, map_list_prod, List.map_map, Function.comp_def] using h r hr


end
end Elkies28.K28PositivityPrototype


/- From independently checked prototype: ListProductParity.lean. -/
namespace Elkies28.PositivityScout

/-- A product of nonzero real numbers, corrected by the sign dictated by its
number of negative factors, is positive. -/
theorem prod_mul_neg_one_pow_countNeg_pos (xs : List ℝ)
    (hne : ∀ x ∈ xs, x ≠ 0) :
    0 < xs.prod * (-1 : ℝ) ^ xs.countP (fun x => decide (x < 0)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have ha : a ≠ 0 := hne a (by simp)
      have hxs : ∀ x ∈ xs, x ≠ 0 := by
        intro x hx
        exact hne x (by simp [hx])
      have ih' := ih hxs
      by_cases hneg : a < 0
      · have ha' : 0 < -a := neg_pos.mpr hneg
        simp only [List.prod_cons, List.countP_cons, hneg, decide_true, ↓reduceIte,
          pow_succ]
        convert mul_pos ha' ih' using 1 <;> ring
      · have ha' : 0 < a := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm ha)
        simp only [List.prod_cons, List.countP_cons, hneg, decide_false, Bool.false_eq_true,
          ↓reduceIte, add_zero]
        convert mul_pos ha' ih' using 1 <;> ring

/-- A product of nonzero real numbers is positive if it has an even number of
negative factors. -/
theorem prod_pos_of_even_countNeg (xs : List ℝ)
    (hne : ∀ x ∈ xs, x ≠ 0)
    (heven : Even (xs.countP (fun x => decide (x < 0)))) : 0 < xs.prod := by
  have h := prod_mul_neg_one_pow_countNeg_pos xs hne
  rwa [heven.neg_one_pow, mul_one] at h


end Elkies28.PositivityScout


/- From independently checked prototype: K28ProductPositivity.lean. -/
open Polynomial NumberField
open Elkies28.K28KummerWitness

namespace Elkies28.K28PositivityPrototype

noncomputable section

/-- Total positivity of a recovered product follows from nonzero embedded
factors and an even negative-factor count at every real root. -/
theorem product_isTotallyPositive_of_even_countNeg (data : List (ℚ × ℕ))
    (hne : ∀ (r : ℝ) (hr : K28Cubic.hR.eval r = 0),
      ∀ p ∈ data, K28TotallyReal.realEmb r hr (relationFactor p.1 p.2) ≠ 0)
    (heven : ∀ (r : ℝ) (hr : K28Cubic.hR.eval r = 0),
      Even ((data.map fun p => K28TotallyReal.realEmb r hr
        (relationFactor p.1 p.2)).countP (fun x => decide (x < 0)))) :
    New.IsTotallyPositive (product data) := by
  apply product_isTotallyPositive_of_list_prod data
  intro r hr
  apply Elkies28.PositivityScout.prod_pos_of_even_countNeg
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hne r hr p hp
  · exact heven r hr


end
end Elkies28.K28PositivityPrototype


/- From independently checked prototype: RelationFactorSign.lean. -/
open Polynomial NumberField
open Elkies28.K28KummerWitness

namespace Elkies28.K28PositivityPrototype

noncomputable section

/-- Evaluation of a recovered linear factor at a real root. -/
theorem realEmb_relationFactor (r : ℝ) (hr : K28Cubic.hR.eval r = 0)
    (a : ℚ) (n : ℕ) :
    K28TotallyReal.realEmb r hr (relationFactor a n) =
      (a : ℝ) - ((n : ℝ) + 1) * (r + (K28Cubic.k : ℝ)) / (K28Cubic.c1 : ℝ) := by
  simp [relationFactor, rawAlpha, map_rat_smul, K28TotallyReal.realEmb_root, Rat.smul_def]
  ring

/-- The exact integer/rational numerator whose sign is the sign of a recovered
linear factor. Here `t` is a rational bound for the real root `r`. -/
def factorNumerator (a : ℚ) (n : ℕ) (t : ℤ) : ℚ :=
  a * (K28Cubic.c1 : ℚ) - ((n : ℚ) + 1) * ((t : ℚ) + (K28Cubic.k : ℚ))

/-- A nonincreasing affine function has a constant strict sign on an open
interval when its endpoint values have positive product. -/
theorem affine_neg_iff_of_mul_pos {a q l u r : ℝ} (hq : 0 ≤ q)
    (hlr : l < r) (hru : r < u) (hend : 0 < (a - q * l) * (a - q * u)) :
    a - q * r < 0 ↔ a - q * l < 0 := by
  have hlo : a - q * r ≤ a - q * l := by
    have h := mul_nonneg hq (sub_nonneg.mpr hlr.le)
    nlinarith
  have hhi : a - q * u ≤ a - q * r := by
    have h := mul_nonneg hq (sub_nonneg.mpr hru.le)
    nlinarith
  rcases mul_pos_iff.mp hend with hpos | hneg
  · constructor
    · intro h
      exfalso
      linarith
    · intro h
      exfalso
      linarith
  · constructor
    · intro _
      exact hneg.1
    · intro _
      linarith

/-- In particular, such an affine function is nonzero throughout the open
interval. -/
theorem affine_ne_zero_of_mul_pos {a q l u r : ℝ} (hq : 0 ≤ q)
    (hlr : l < r) (hru : r < u) (hend : 0 < (a - q * l) * (a - q * u)) :
    a - q * r ≠ 0 := by
  have hlo : a - q * r ≤ a - q * l := by
    have h := mul_nonneg hq (sub_nonneg.mpr hlr.le)
    nlinarith
  have hhi : a - q * u ≤ a - q * r := by
    have h := mul_nonneg hq (sub_nonneg.mpr hru.le)
    nlinarith
  rcases mul_pos_iff.mp hend with hpos | hneg
  · exact ne_of_gt (lt_of_lt_of_le hpos.2 hhi)
  · exact ne_of_lt (lt_of_le_of_lt hlo hneg.1)

/-- Rewrite a recovered factor as a quotient by the positive index `c1`. -/
theorem realEmb_relationFactor_eq_div (r : ℝ) (hr : K28Cubic.hR.eval r = 0)
    (a : ℚ) (n : ℕ) :
    K28TotallyReal.realEmb r hr (relationFactor a n) =
      ((a : ℝ) * (K28Cubic.c1 : ℝ) -
        ((n : ℝ) + 1) * (r + (K28Cubic.k : ℝ))) / (K28Cubic.c1 : ℝ) := by
  rw [realEmb_relationFactor]
  have hc1 : (K28Cubic.c1 : ℝ) ≠ 0 := by
    exact_mod_cast K28Cubic.c1_ne_zero
  field_simp

/-- Casting the endpoint numerator to `ℝ`. -/
theorem cast_factorNumerator (a : ℚ) (n : ℕ) (t : ℤ) :
    ((factorNumerator a n t : ℚ) : ℝ) =
      (a : ℝ) * (K28Cubic.c1 : ℝ) -
        ((n : ℝ) + 1) * ((t : ℝ) + (K28Cubic.k : ℝ)) := by
  simp [factorNumerator]

/-- Sign certificate for one factor from strict rational/integer root bounds.
The integer predicate is exactly the sign at the lower endpoint. -/
theorem realEmb_relationFactor_neg_iff_of_bounds
    {r : ℝ} (hr : K28Cubic.hR.eval r = 0) (a : ℚ) (n : ℕ) {l u : ℤ}
    (hlr : (l : ℝ) < r) (hru : r < (u : ℝ))
    (hend : 0 < factorNumerator a n l * factorNumerator a n u) :
    K28TotallyReal.realEmb r hr (relationFactor a n) < 0 ↔
      factorNumerator a n l < 0 := by
  have hq : 0 ≤ (n : ℝ) + 1 := by positivity
  have hendR : 0 < (((factorNumerator a n l * factorNumerator a n u : ℚ)) : ℝ) := by
    exact_mod_cast hend
  simp only [factorNumerator, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_intCast, Rat.cast_one] at hendR
  rw [realEmb_relationFactor_eq_div]
  have hc1 : 0 < (K28Cubic.c1 : ℝ) := by exact_mod_cast K28Cubic.c1_pos
  have haff := affine_neg_iff_of_mul_pos
    (a := (a : ℝ) * (K28Cubic.c1 : ℝ)) (q := (n : ℝ) + 1)
    (l := (l : ℝ) + (K28Cubic.k : ℝ)) (u := (u : ℝ) + (K28Cubic.k : ℝ))
    (r := r + (K28Cubic.k : ℝ)) hq (by linarith) (by linarith) (by convert hendR using 1 <;> ring)
  constructor
  · intro h
    have hn : (a : ℝ) * (K28Cubic.c1 : ℝ) -
        ((n : ℝ) + 1) * (r + (K28Cubic.k : ℝ)) < 0 := by
      rcases div_neg_iff.mp h with h' | h'
      · linarith
      · exact h'.1
    have hlreal : ((factorNumerator a n l : ℚ) : ℝ) < 0 := by
      rw [cast_factorNumerator]
      convert haff.mp (by convert hn using 1 <;> ring) using 1 <;> ring
    exact_mod_cast hlreal
  · intro h
    have hlreal : ((factorNumerator a n l : ℚ) : ℝ) < 0 := by exact_mod_cast h
    have hn : (a : ℝ) * (K28Cubic.c1 : ℝ) -
        ((n : ℝ) + 1) * (r + (K28Cubic.k : ℝ)) < 0 := by
      apply haff.mpr
      rw [← cast_factorNumerator]
      exact hlreal
    exact div_neg_of_neg_of_pos (by convert hn using 1 <;> ring) hc1

/-- The same endpoint certificate proves that the embedded factor is nonzero. -/
theorem realEmb_relationFactor_ne_zero_of_bounds
    {r : ℝ} (hr : K28Cubic.hR.eval r = 0) (a : ℚ) (n : ℕ) {l u : ℤ}
    (hlr : (l : ℝ) < r) (hru : r < (u : ℝ))
    (hend : 0 < factorNumerator a n l * factorNumerator a n u) :
    K28TotallyReal.realEmb r hr (relationFactor a n) ≠ 0 := by
  have hq : 0 ≤ (n : ℝ) + 1 := by positivity
  have hendR : 0 < (((factorNumerator a n l * factorNumerator a n u : ℚ)) : ℝ) := by
    exact_mod_cast hend
  simp only [factorNumerator, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_intCast, Rat.cast_one] at hendR
  rw [realEmb_relationFactor_eq_div]
  apply div_ne_zero
  · apply affine_ne_zero_of_mul_pos
      (l := (l : ℝ) + (K28Cubic.k : ℝ)) (u := (u : ℝ) + (K28Cubic.k : ℝ))
      hq (by linarith) (by linarith)
    convert hendR using 1 <;> ring
  · exact_mod_cast K28Cubic.c1_ne_zero


end
end Elkies28.K28PositivityPrototype


/- From independently checked prototype: ThreeRootPositivity.lean. -/
open Polynomial NumberField
open Elkies28.K28KummerWitness

namespace Elkies28.K28PositivityPrototype

noncomputable section

/-- Ordered real roots of a cubic determine its evaluation factorization over
`ℝ`. This is the root-multiset argument, kept local so the certificate does not
depend on the unrelated Kummer-elimination module. -/
lemma eval_eq_three_factors {f : ℚ[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (h₂ : f.eval₂ (algebraMap ℚ ℝ) r₂ = 0)
    (h₃ : f.eval₂ (algebraMap ℚ ℝ) r₃ = 0) (x : ℝ) :
    f.eval₂ (algebraMap ℚ ℝ) x = (x - r₁) * (x - r₂) * (x - r₃) := by
  classical
  let p := f.map (algebraMap ℚ ℝ)
  let S : Finset ℝ := {r₁, r₂, r₃}
  have hn13 : r₁ ≠ r₃ := by linarith
  have hcard : S.card = 3 := by
    simp [S, h₁₂.ne, h₂₃.ne, hn13, h₁₂.ne', h₂₃.ne', hn13.symm]
  have hp0 : p ≠ 0 := (hf.map (algebraMap ℚ ℝ)).ne_zero
  have hpdeg : p.natDegree = 3 := by simpa [p] using hdeg
  have hroots : p.roots = S.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₁
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₂
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₃
    · omega
    · exact hp0
  have hs : p.Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots, hpdeg]
    change S.card = 3
    exact hcard
  have he := hs.eval_eq_prod_roots_of_monic (hf.map (algebraMap ℚ ℝ)) x
  rw [hroots] at he
  simpa [p, S, Polynomial.eval₂_eq_eval_map, h₁₂.ne, h₂₃.ne, hn13,
    h₁₂.ne', h₂₃.ne', hn13.symm, mul_assoc] using he

/-- A cubic with three distinct real roots has no fourth real root. -/
theorem eq_three_of_hR_eval_eq_zero {r₁ r₂ r₃ : ℝ}
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : K28Cubic.hR.eval r₁ = 0) (h₂ : K28Cubic.hR.eval r₂ = 0)
    (h₃ : K28Cubic.hR.eval r₃ = 0) {r : ℝ}
    (hr : K28Cubic.hR.eval r = 0) : r = r₁ ∨ r = r₂ ∨ r = r₃ := by
  have hfac := eval_eq_three_factors K28Cubic.hQ_monic
    K28Cubic.hQ_natDegree h₁₂ h₂₃
    (K28TotallyReal.eval₂_hQ_eq_zero h₁) (K28TotallyReal.eval₂_hQ_eq_zero h₂)
    (K28TotallyReal.eval₂_hQ_eq_zero h₃) r
  rw [K28TotallyReal.eval₂_hQ_eq_zero hr] at hfac
  rcases mul_eq_zero.mp hfac.symm with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))

/-- Three fixed real roots suffice for the recovered-product parity
certificate. -/
theorem product_isTotallyPositive_of_three_roots (data : List (ℚ × ℕ))
    {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : K28Cubic.hR.eval r₁ = 0) (h₂ : K28Cubic.hR.eval r₂ = 0)
    (h₃ : K28Cubic.hR.eval r₃ = 0)
    (hne₁ : ∀ p ∈ data, K28TotallyReal.realEmb r₁ h₁ (relationFactor p.1 p.2) ≠ 0)
    (hne₂ : ∀ p ∈ data, K28TotallyReal.realEmb r₂ h₂ (relationFactor p.1 p.2) ≠ 0)
    (hne₃ : ∀ p ∈ data, K28TotallyReal.realEmb r₃ h₃ (relationFactor p.1 p.2) ≠ 0)
    (heven₁ : Even ((data.map fun p => K28TotallyReal.realEmb r₁ h₁
      (relationFactor p.1 p.2)).countP (fun x => decide (x < 0))))
    (heven₂ : Even ((data.map fun p => K28TotallyReal.realEmb r₂ h₂
      (relationFactor p.1 p.2)).countP (fun x => decide (x < 0))))
    (heven₃ : Even ((data.map fun p => K28TotallyReal.realEmb r₃ h₃
      (relationFactor p.1 p.2)).countP (fun x => decide (x < 0)))) :
    New.IsTotallyPositive (product data) := by
  apply product_isTotallyPositive_of_even_countNeg
  · intro r hr p hp
    rcases eq_three_of_hR_eval_eq_zero h₁₂ h₂₃ h₁ h₂ h₃ hr with rfl | rfl | rfl
    · exact hne₁ p hp
    · exact hne₂ p hp
    · exact hne₃ p hp
  · intro r hr
    rcases eq_three_of_hR_eval_eq_zero h₁₂ h₂₃ h₁ h₂ h₃ hr with rfl | rfl | rfl
    · exact heven₁
    · exact heven₂
    · exact heven₃

/-- The real comparison count agrees with the computable rational endpoint
predicate when all factors have strictly matching endpoint signs. -/
theorem countNeg_realEmb_eq_count_factorNumerator (data : List (ℚ × ℕ))
    {r : ℝ} (hr : K28Cubic.hR.eval r = 0) {l u : ℤ}
    (hlr : (l : ℝ) < r) (hru : r < (u : ℝ))
    (hend : ∀ p ∈ data, 0 < factorNumerator p.1 p.2 l * factorNumerator p.1 p.2 u) :
    (data.map fun p => K28TotallyReal.realEmb r hr
      (relationFactor p.1 p.2)).countP (fun x => decide (x < 0)) =
      data.countP (fun p => decide (factorNumerator p.1 p.2 l < 0)) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro p hp
  simpa only [Function.comp_def, decide_eq_true_eq] using
    realEmb_relationFactor_neg_iff_of_bounds hr p.1 p.2 hlr hru (hend p hp)

/-- Complete finite interval/parity interface: three ordered roots, strict
integer brackets, strict endpoint sign products, and three even computable
negative-factor counts imply total positivity. -/
theorem product_isTotallyPositive_of_three_root_intervals (data : List (ℚ × ℕ))
    {r₁ r₂ r₃ : ℝ} {l₁ u₁ l₂ u₂ l₃ u₃ : ℤ}
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : K28Cubic.hR.eval r₁ = 0) (h₂ : K28Cubic.hR.eval r₂ = 0)
    (h₃ : K28Cubic.hR.eval r₃ = 0)
    (hl₁ : (l₁ : ℝ) < r₁) (hu₁ : r₁ < (u₁ : ℝ))
    (hl₂ : (l₂ : ℝ) < r₂) (hu₂ : r₂ < (u₂ : ℝ))
    (hl₃ : (l₃ : ℝ) < r₃) (hu₃ : r₃ < (u₃ : ℝ))
    (hend₁ : ∀ p ∈ data, 0 < factorNumerator p.1 p.2 l₁ * factorNumerator p.1 p.2 u₁)
    (hend₂ : ∀ p ∈ data, 0 < factorNumerator p.1 p.2 l₂ * factorNumerator p.1 p.2 u₂)
    (hend₃ : ∀ p ∈ data, 0 < factorNumerator p.1 p.2 l₃ * factorNumerator p.1 p.2 u₃)
    (heven₁ : Even (data.countP (fun p => decide (factorNumerator p.1 p.2 l₁ < 0))))
    (heven₂ : Even (data.countP (fun p => decide (factorNumerator p.1 p.2 l₂ < 0))))
    (heven₃ : Even (data.countP (fun p => decide (factorNumerator p.1 p.2 l₃ < 0)))) :
    New.IsTotallyPositive (product data) := by
  apply product_isTotallyPositive_of_three_roots data h₁₂ h₂₃ h₁ h₂ h₃
  · intro p hp
    exact realEmb_relationFactor_ne_zero_of_bounds h₁ p.1 p.2 hl₁ hu₁ (hend₁ p hp)
  · intro p hp
    exact realEmb_relationFactor_ne_zero_of_bounds h₂ p.1 p.2 hl₂ hu₂ (hend₂ p hp)
  · intro p hp
    exact realEmb_relationFactor_ne_zero_of_bounds h₃ p.1 p.2 hl₃ hu₃ (hend₃ p hp)
  · rw [countNeg_realEmb_eq_count_factorNumerator data h₁ hl₁ hu₁ hend₁]
    exact heven₁
  · rw [countNeg_realEmb_eq_count_factorNumerator data h₂ hl₂ hu₂ hend₂]
    exact heven₂
  · rw [countNeg_realEmb_eq_count_factorNumerator data h₃ hl₃ hu₃ hend₃]
    exact heven₃


end
end Elkies28.K28PositivityPrototype


/- From independently checked prototype: K28RootBrackets.lean. -/
open Polynomial NumberField
open Elkies28.K28KummerWitness

namespace Elkies28.K28PositivityPrototype

noncomputable section

/-- Exact integer lower bound for h-root 1. -/
def root1Lower : ℤ := -3613002705083826711972725217
/-- Exact integer upper bound for h-root 1. -/
def root1Upper : ℤ := -3613002705083826711972725216

theorem root1_sign_change :
    K28Cubic.hR.eval (root1Lower : ℝ) * K28Cubic.hR.eval (root1Upper : ℝ) < 0 := by
  simp only [K28Cubic.hR, K28Cubic.cubA, K28Cubic.cubC, root1Lower, root1Upper]
  norm_num

theorem root1_exists : ∃ r : ℝ, (root1Lower : ℝ) < r ∧ r < (root1Upper : ℝ) ∧
    K28Cubic.hR.eval r = 0 :=
  K28Cubic.exists_root_of_sign_change (by norm_num [root1Lower, root1Upper]) root1_sign_change

/-- A fixed chosen root in the exact integer bracket. -/
noncomputable def root1 : ℝ := Classical.choose root1_exists

theorem root1_lower : (root1Lower : ℝ) < root1 :=
  (Classical.choose_spec root1_exists).1

theorem root1_upper : root1 < (root1Upper : ℝ) :=
  (Classical.choose_spec root1_exists).2.1

theorem root1_eval : K28Cubic.hR.eval root1 = 0 :=
  (Classical.choose_spec root1_exists).2.2

/-- Exact integer lower bound for h-root 2. -/
def root2Lower : ℤ := -3281295878276840736677702217
/-- Exact integer upper bound for h-root 2. -/
def root2Upper : ℤ := -3281295878276840736677702216

theorem root2_sign_change :
    K28Cubic.hR.eval (root2Lower : ℝ) * K28Cubic.hR.eval (root2Upper : ℝ) < 0 := by
  simp only [K28Cubic.hR, K28Cubic.cubA, K28Cubic.cubC, root2Lower, root2Upper]
  norm_num

theorem root2_exists : ∃ r : ℝ, (root2Lower : ℝ) < r ∧ r < (root2Upper : ℝ) ∧
    K28Cubic.hR.eval r = 0 :=
  K28Cubic.exists_root_of_sign_change (by norm_num [root2Lower, root2Upper]) root2_sign_change

/-- A fixed chosen root in the exact integer bracket. -/
noncomputable def root2 : ℝ := Classical.choose root2_exists

theorem root2_lower : (root2Lower : ℝ) < root2 :=
  (Classical.choose_spec root2_exists).1

theorem root2_upper : root2 < (root2Upper : ℝ) :=
  (Classical.choose_spec root2_exists).2.1

theorem root2_eval : K28Cubic.hR.eval root2 = 0 :=
  (Classical.choose_spec root2_exists).2.2

/-- Exact integer lower bound for h-root 3. -/
def root3Lower : ℤ := 6894298583360667448650427432
/-- Exact integer upper bound for h-root 3. -/
def root3Upper : ℤ := 6894298583360667448650427433

theorem root3_sign_change :
    K28Cubic.hR.eval (root3Lower : ℝ) * K28Cubic.hR.eval (root3Upper : ℝ) < 0 := by
  simp only [K28Cubic.hR, K28Cubic.cubA, K28Cubic.cubC, root3Lower, root3Upper]
  norm_num

theorem root3_exists : ∃ r : ℝ, (root3Lower : ℝ) < r ∧ r < (root3Upper : ℝ) ∧
    K28Cubic.hR.eval r = 0 :=
  K28Cubic.exists_root_of_sign_change (by norm_num [root3Lower, root3Upper]) root3_sign_change

/-- A fixed chosen root in the exact integer bracket. -/
noncomputable def root3 : ℝ := Classical.choose root3_exists

theorem root3_lower : (root3Lower : ℝ) < root3 :=
  (Classical.choose_spec root3_exists).1

theorem root3_upper : root3 < (root3Upper : ℝ) :=
  (Classical.choose_spec root3_exists).2.1

theorem root3_eval : K28Cubic.hR.eval root3 = 0 :=
  (Classical.choose_spec root3_exists).2.2

theorem root1_lt_root2 : root1 < root2 := by
  have h : root1Upper < root2Lower := by norm_num [root1Upper, root2Lower]
  have hR : (root1Upper : ℝ) < (root2Lower : ℝ) := by exact_mod_cast h
  linarith [root1_upper, root2_lower]

theorem root2_lt_root3 : root2 < root3 := by
  have h : root2Upper < root3Lower := by norm_num [root2Upper, root3Lower]
  have hR : (root2Upper : ℝ) < (root3Lower : ℝ) := by exact_mod_cast h
  linarith [root2_upper, root3_lower]

/-- Specialization of the arbitrary-real-root interface to the three generated
integer brackets. -/
theorem product_isTotallyPositive_of_generated_certificate (data : List (ℚ × ℕ))
    (hend₁ : ∀ p ∈ data, 0 < factorNumerator p.1 p.2 root1Lower * factorNumerator p.1 p.2 root1Upper)
    (hend₂ : ∀ p ∈ data, 0 < factorNumerator p.1 p.2 root2Lower * factorNumerator p.1 p.2 root2Upper)
    (hend₃ : ∀ p ∈ data, 0 < factorNumerator p.1 p.2 root3Lower * factorNumerator p.1 p.2 root3Upper)
    (heven₁ : Even (data.countP (fun p => decide (factorNumerator p.1 p.2 root1Lower < 0))))
    (heven₂ : Even (data.countP (fun p => decide (factorNumerator p.1 p.2 root2Lower < 0))))
    (heven₃ : Even (data.countP (fun p => decide (factorNumerator p.1 p.2 root3Lower < 0)))) :
    New.IsTotallyPositive (product data) :=
  product_isTotallyPositive_of_three_root_intervals data root1_lt_root2 root2_lt_root3
    root1_eval root2_eval root3_eval root1_lower root1_upper root2_lower root2_upper
    root3_lower root3_upper hend₁ hend₂ hend₃ heven₁ heven₂ heven₃


end
end Elkies28.K28PositivityPrototype


/- From independently checked prototype: IntegralProductPositivity.lean. -/
open Polynomial NumberField
open Elkies28.K28KummerWitness
open Elkies28.K28KummerWitnessData

namespace Elkies28.K28PositivityPrototype

noncomputable section

/-- Integer numerator of an integral factor at an h-root or integer bound. -/
def intFactorNumerator (a : ℤ) (n : ℕ) (t : ℤ) : ℤ :=
  a * K28Cubic.c1 - ((n : ℤ) + 1) * (t + K28Cubic.k)

theorem cast_intFactorNumerator (a : ℤ) (n : ℕ) (t : ℤ) :
    (intFactorNumerator a n t : ℝ) =
      (a : ℝ) * (K28Cubic.c1 : ℝ) - ((n : ℝ) + 1) * ((t : ℝ) + K28Cubic.k) := by
  simp [intFactorNumerator]

theorem realEmb_integralFactor_eq {r : ℝ} (hr : K28Cubic.hR.eval r = 0)
    (a : ℤ) (n : ℕ) :
    K28TotallyReal.realEmb r hr ((integralFactor a n : 𝓞 K28Cubic.K) : K28Cubic.K) =
      (a : ℝ) * (K28Cubic.c1 : ℝ) - ((n : ℝ) + 1) * (r + K28Cubic.k) := by
  rw [coe_integralFactor]
  simp only [map_mul, map_intCast]
  rw [realEmb_relationFactor]
  have hc : (K28Cubic.c1 : ℝ) ≠ 0 := by norm_num [K28Cubic.c1]
  field_simp
  push_cast
  ring

/-- On a strict integer bracket, the real sign of an integral factor is the
computable sign of its integer lower-endpoint numerator. -/
theorem realEmb_integralFactor_neg_iff_of_bounds {r : ℝ}
    (hr : K28Cubic.hR.eval r = 0) (a : ℤ) (n : ℕ) {l u : ℤ}
    (hlr : (l : ℝ) < r) (hru : r < (u : ℝ))
    (hend : 0 < intFactorNumerator a n l * intFactorNumerator a n u) :
    K28TotallyReal.realEmb r hr ((integralFactor a n : 𝓞 K28Cubic.K) : K28Cubic.K) < 0 ↔
      intFactorNumerator a n l < 0 := by
  have he := realEmb_integralFactor_eq hr a n
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases mul_pos_iff.mp hend with hpos | hneg
  · have hlR : (0 : ℝ) < (intFactorNumerator a n l : ℝ) := by exact_mod_cast hpos.1
    have huR : (0 : ℝ) < (intFactorNumerator a n u : ℝ) := by exact_mod_cast hpos.2
    rw [cast_intFactorNumerator] at hlR huR
    have hrealpos : 0 < K28TotallyReal.realEmb r hr
        ((integralFactor a n : 𝓞 K28Cubic.K) : K28Cubic.K) := by
      rw [he]
      have hprod : (0 : ℝ) < ((n : ℝ) + 1) * ((u : ℝ) - r) :=
        mul_pos hn (sub_pos.mpr hru)
      nlinarith [hprod]
    exact iff_of_false (not_lt_of_ge hrealpos.le) (not_lt_of_ge hpos.1.le)
  · have hlR : (intFactorNumerator a n l : ℝ) < 0 := by exact_mod_cast hneg.1
    rw [cast_intFactorNumerator] at hlR
    have hrealneg : K28TotallyReal.realEmb r hr
        ((integralFactor a n : 𝓞 K28Cubic.K) : K28Cubic.K) < 0 := by
      rw [he]
      have hprod : (0 : ℝ) < ((n : ℝ) + 1) * (r - (l : ℝ)) :=
        mul_pos hn (sub_pos.mpr hlr)
      nlinarith [hprod]
    exact iff_of_true hrealneg hneg.1

theorem realEmb_integralFactor_ne_zero_of_bounds {r : ℝ}
    (hr : K28Cubic.hR.eval r = 0) (a : ℤ) (n : ℕ) {l u : ℤ}
    (hlr : (l : ℝ) < r) (hru : r < (u : ℝ))
    (hend : 0 < intFactorNumerator a n l * intFactorNumerator a n u) :
    K28TotallyReal.realEmb r hr ((integralFactor a n : 𝓞 K28Cubic.K) : K28Cubic.K) ≠ 0 := by
  have hc : (0 : ℝ) < (K28Cubic.c1 : ℝ) := by norm_num [K28Cubic.c1]
  have he := realEmb_integralFactor_eq hr a n
  rcases mul_pos_iff.mp hend with hpos | hneg
  · apply ne_of_gt
    have huR : (0 : ℝ) < (intFactorNumerator a n u : ℝ) := by exact_mod_cast hpos.2
    rw [cast_intFactorNumerator] at huR
    rw [he]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    nlinarith
  · exact ne_of_lt ((realEmb_integralFactor_neg_iff_of_bounds hr a n hlr hru hend).mpr hneg.1)

theorem coe_integralProduct (data : List (ℤ × ℕ)) :
    ((integralProduct data : 𝓞 K28Cubic.K) : K28Cubic.K) =
      (data.map fun p => ((integralFactor p.1 p.2 : 𝓞 K28Cubic.K) : K28Cubic.K)).prod := by
  induction data with
  | nil => simp [integralProduct]
  | cons p ps ih =>
    simp only [integralProduct, List.map_cons, List.prod_cons]
    change ((integralFactor p.1 p.2 : 𝓞 K28Cubic.K) : K28Cubic.K) *
      ((integralProduct ps : 𝓞 K28Cubic.K) : K28Cubic.K) = _
    rw [ih]

/-- Finite even-parity certificate at every real embedding implies positivity
of the actual ring-of-integers product. -/
theorem integralProduct_isTotallyPositive_of_even_countNeg (data : List (ℤ × ℕ))
    (hne : ∀ (r : ℝ) (hr : K28Cubic.hR.eval r = 0), ∀ p ∈ data,
      K28TotallyReal.realEmb r hr ((integralFactor p.1 p.2 : 𝓞 K28Cubic.K) : K28Cubic.K) ≠ 0)
    (heven : ∀ (r : ℝ) (hr : K28Cubic.hR.eval r = 0),
      Even ((data.map fun p => K28TotallyReal.realEmb r hr
        ((integralFactor p.1 p.2 : 𝓞 K28Cubic.K) : K28Cubic.K)).countP (fun x => decide (x < 0)))) :
    New.IsTotallyPositive ((integralProduct data : 𝓞 K28Cubic.K) : K28Cubic.K) := by
  apply isTotallyPositive_of_forall_realEmb
  intro r hr
  rw [coe_integralProduct, map_list_prod]
  simp only [List.map_map, Function.comp_def]
  exact Elkies28.PositivityScout.prod_pos_of_even_countNeg _ (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hne r hr p hp) (heven r hr)

theorem countNeg_realEmb_eq_count_intFactorNumerator (data : List (ℤ × ℕ))
    {r : ℝ} (hr : K28Cubic.hR.eval r = 0) {l u : ℤ}
    (hlr : (l : ℝ) < r) (hru : r < (u : ℝ))
    (hend : ∀ p ∈ data, 0 < intFactorNumerator p.1 p.2 l * intFactorNumerator p.1 p.2 u) :
    (data.map fun p => K28TotallyReal.realEmb r hr
      ((integralFactor p.1 p.2 : 𝓞 K28Cubic.K) : K28Cubic.K)).countP (fun x => decide (x < 0)) =
      data.countP (fun p => decide (intFactorNumerator p.1 p.2 l < 0)) := by
  rw [List.countP_map]
  apply List.countP_congr
  intro p hp
  simpa only [Function.comp_def, decide_eq_true_eq] using
    realEmb_integralFactor_neg_iff_of_bounds hr p.1 p.2 hlr hru (hend p hp)

/-- Three fixed roots and integer interval/parity data suffice for the actual
integral product. -/
theorem integralProduct_isTotallyPositive_of_three_root_intervals (data : List (ℤ × ℕ))
    {r₁ r₂ r₃ : ℝ} {l₁ u₁ l₂ u₂ l₃ u₃ : ℤ}
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : K28Cubic.hR.eval r₁ = 0) (h₂ : K28Cubic.hR.eval r₂ = 0)
    (h₃ : K28Cubic.hR.eval r₃ = 0)
    (hl₁ : (l₁ : ℝ) < r₁) (hu₁ : r₁ < (u₁ : ℝ))
    (hl₂ : (l₂ : ℝ) < r₂) (hu₂ : r₂ < (u₂ : ℝ))
    (hl₃ : (l₃ : ℝ) < r₃) (hu₃ : r₃ < (u₃ : ℝ))
    (hend₁ : ∀ p ∈ data, 0 < intFactorNumerator p.1 p.2 l₁ * intFactorNumerator p.1 p.2 u₁)
    (hend₂ : ∀ p ∈ data, 0 < intFactorNumerator p.1 p.2 l₂ * intFactorNumerator p.1 p.2 u₂)
    (hend₃ : ∀ p ∈ data, 0 < intFactorNumerator p.1 p.2 l₃ * intFactorNumerator p.1 p.2 u₃)
    (heven₁ : Even (data.countP (fun p => decide (intFactorNumerator p.1 p.2 l₁ < 0))))
    (heven₂ : Even (data.countP (fun p => decide (intFactorNumerator p.1 p.2 l₂ < 0))))
    (heven₃ : Even (data.countP (fun p => decide (intFactorNumerator p.1 p.2 l₃ < 0)))) :
    New.IsTotallyPositive ((integralProduct data : 𝓞 K28Cubic.K) : K28Cubic.K) := by
  apply integralProduct_isTotallyPositive_of_even_countNeg data
  · intro r hr p hp
    rcases eq_three_of_hR_eval_eq_zero h₁₂ h₂₃ h₁ h₂ h₃ hr with rfl | rfl | rfl
    · exact realEmb_integralFactor_ne_zero_of_bounds h₁ p.1 p.2 hl₁ hu₁ (hend₁ p hp)
    · exact realEmb_integralFactor_ne_zero_of_bounds h₂ p.1 p.2 hl₂ hu₂ (hend₂ p hp)
    · exact realEmb_integralFactor_ne_zero_of_bounds h₃ p.1 p.2 hl₃ hu₃ (hend₃ p hp)
  · intro r hr
    rcases eq_three_of_hR_eval_eq_zero h₁₂ h₂₃ h₁ h₂ h₃ hr with rfl | rfl | rfl
    · rw [countNeg_realEmb_eq_count_intFactorNumerator data h₁ hl₁ hu₁ hend₁]
      exact heven₁
    · rw [countNeg_realEmb_eq_count_intFactorNumerator data h₂ hl₂ hu₂ hend₂]
      exact heven₂
    · rw [countNeg_realEmb_eq_count_intFactorNumerator data h₃ hl₃ hu₃ hend₃]
      exact heven₃

/-- Specialization to the generated unit-width integer brackets. -/
theorem integralProduct_isTotallyPositive_of_generated_certificate (data : List (ℤ × ℕ))
    (hend₁ : ∀ p ∈ data, 0 < intFactorNumerator p.1 p.2 root1Lower * intFactorNumerator p.1 p.2 root1Upper)
    (hend₂ : ∀ p ∈ data, 0 < intFactorNumerator p.1 p.2 root2Lower * intFactorNumerator p.1 p.2 root2Upper)
    (hend₃ : ∀ p ∈ data, 0 < intFactorNumerator p.1 p.2 root3Lower * intFactorNumerator p.1 p.2 root3Upper)
    (heven₁ : Even (data.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0))))
    (heven₂ : Even (data.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0))))
    (heven₃ : Even (data.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)))) :
    New.IsTotallyPositive ((integralProduct data : 𝓞 K28Cubic.K) : K28Cubic.K) :=
  integralProduct_isTotallyPositive_of_three_root_intervals data root1_lt_root2 root2_lt_root3
    root1_eval root2_eval root3_eval root1_lower root1_upper root2_lower root2_upper
    root3_lower root3_upper hend₁ hend₂ hend₃ heven₁ heven₂ heven₃


end
end Elkies28.K28PositivityPrototype


/- From independently checked prototype: ChunkedActualCertificate.lean. -/
open Polynomial NumberField
open Elkies28.K28KummerWitness
open Elkies28.K28KummerWitnessData

namespace Elkies28.K28PositivityPrototype

noncomputable section

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_000_root_1 :
    (∀ p ∈ chi110_chunk_000, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_000.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_000_root_2 :
    (∀ p ∈ chi110_chunk_000, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_000.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_000_root_3 :
    (∀ p ∈ chi110_chunk_000, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_000.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_001_root_1 :
    (∀ p ∈ chi110_chunk_001, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_001.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_001_root_2 :
    (∀ p ∈ chi110_chunk_001, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_001.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_001_root_3 :
    (∀ p ∈ chi110_chunk_001, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_001.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_002_root_1 :
    (∀ p ∈ chi110_chunk_002, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_002.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_002_root_2 :
    (∀ p ∈ chi110_chunk_002, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_002.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_002_root_3 :
    (∀ p ∈ chi110_chunk_002, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_002.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_003_root_1 :
    (∀ p ∈ chi110_chunk_003, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_003.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_003_root_2 :
    (∀ p ∈ chi110_chunk_003, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_003.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_003_root_3 :
    (∀ p ∈ chi110_chunk_003, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_003.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_004_root_1 :
    (∀ p ∈ chi110_chunk_004, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_004.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_004_root_2 :
    (∀ p ∈ chi110_chunk_004, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_004.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_004_root_3 :
    (∀ p ∈ chi110_chunk_004, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_004.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_005_root_1 :
    (∀ p ∈ chi110_chunk_005, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_005.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_005_root_2 :
    (∀ p ∈ chi110_chunk_005, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_005.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_005_root_3 :
    (∀ p ∈ chi110_chunk_005, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_005.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_006_root_1 :
    (∀ p ∈ chi110_chunk_006, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_006.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 180 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_006_root_2 :
    (∀ p ∈ chi110_chunk_006, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_006.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_006_root_3 :
    (∀ p ∈ chi110_chunk_006, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_006.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_007_root_1 :
    (∀ p ∈ chi110_chunk_007, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_007.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 143 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_007_root_2 :
    (∀ p ∈ chi110_chunk_007, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_007.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_007_root_3 :
    (∀ p ∈ chi110_chunk_007, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_007.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_008_root_1 :
    (∀ p ∈ chi110_chunk_008, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_008.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 171 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_008_root_2 :
    (∀ p ∈ chi110_chunk_008, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_008.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_008_root_3 :
    (∀ p ∈ chi110_chunk_008, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_008.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_009_root_1 :
    (∀ p ∈ chi110_chunk_009, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_009.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 176 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_009_root_2 :
    (∀ p ∈ chi110_chunk_009, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_009.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_009_root_3 :
    (∀ p ∈ chi110_chunk_009, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_009.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_010_root_1 :
    (∀ p ∈ chi110_chunk_010, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_010.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 179 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_010_root_2 :
    (∀ p ∈ chi110_chunk_010, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_010.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_010_root_3 :
    (∀ p ∈ chi110_chunk_010, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_010.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_011_root_1 :
    (∀ p ∈ chi110_chunk_011, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_011.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 174 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_011_root_2 :
    (∀ p ∈ chi110_chunk_011, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_011.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_011_root_3 :
    (∀ p ∈ chi110_chunk_011, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_011.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_012_root_1 :
    (∀ p ∈ chi110_chunk_012, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_012.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 169 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_012_root_2 :
    (∀ p ∈ chi110_chunk_012, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_012.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_012_root_3 :
    (∀ p ∈ chi110_chunk_012, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_012.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_013_root_1 :
    (∀ p ∈ chi110_chunk_013, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_013.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 198 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_013_root_2 :
    (∀ p ∈ chi110_chunk_013, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_013.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_013_root_3 :
    (∀ p ∈ chi110_chunk_013, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_013.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_014_root_1 :
    (∀ p ∈ chi110_chunk_014, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_014.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 194 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_014_root_2 :
    (∀ p ∈ chi110_chunk_014, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_014.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_014_root_3 :
    (∀ p ∈ chi110_chunk_014, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_014.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_015_root_1 :
    (∀ p ∈ chi110_chunk_015, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_015.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 190 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_015_root_2 :
    (∀ p ∈ chi110_chunk_015, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_015.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_015_root_3 :
    (∀ p ∈ chi110_chunk_015, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_015.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_016_root_1 :
    (∀ p ∈ chi110_chunk_016, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_016.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 196 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_016_root_2 :
    (∀ p ∈ chi110_chunk_016, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_016.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_016_root_3 :
    (∀ p ∈ chi110_chunk_016, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_016.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_017_root_1 :
    (∀ p ∈ chi110_chunk_017, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_017.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 190 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_017_root_2 :
    (∀ p ∈ chi110_chunk_017, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_017.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_017_root_3 :
    (∀ p ∈ chi110_chunk_017, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_017.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_018_root_1 :
    (∀ p ∈ chi110_chunk_018, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_018.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 194 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_018_root_2 :
    (∀ p ∈ chi110_chunk_018, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_018.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_018_root_3 :
    (∀ p ∈ chi110_chunk_018, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_018.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_019_root_1 :
    (∀ p ∈ chi110_chunk_019, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_019.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 202 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_019_root_2 :
    (∀ p ∈ chi110_chunk_019, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_019.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_019_root_3 :
    (∀ p ∈ chi110_chunk_019, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_019.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_020_root_1 :
    (∀ p ∈ chi110_chunk_020, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_020.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 191 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_020_root_2 :
    (∀ p ∈ chi110_chunk_020, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_020.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_020_root_3 :
    (∀ p ∈ chi110_chunk_020, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_020.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_021_root_1 :
    (∀ p ∈ chi110_chunk_021, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_021.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 193 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_021_root_2 :
    (∀ p ∈ chi110_chunk_021, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_021.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_021_root_3 :
    (∀ p ∈ chi110_chunk_021, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_021.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_022_root_1 :
    (∀ p ∈ chi110_chunk_022, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_022.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 200 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_022_root_2 :
    (∀ p ∈ chi110_chunk_022, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_022.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_022_root_3 :
    (∀ p ∈ chi110_chunk_022, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_022.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_023_root_1 :
    (∀ p ∈ chi110_chunk_023, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_023.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 213 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_023_root_2 :
    (∀ p ∈ chi110_chunk_023, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_023.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_023_root_3 :
    (∀ p ∈ chi110_chunk_023, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_023.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_024_root_1 :
    (∀ p ∈ chi110_chunk_024, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_024.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 212 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_024_root_2 :
    (∀ p ∈ chi110_chunk_024, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_024.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_024_root_3 :
    (∀ p ∈ chi110_chunk_024, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_024.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_025_root_1 :
    (∀ p ∈ chi110_chunk_025, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_025.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 144 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_025_root_2 :
    (∀ p ∈ chi110_chunk_025, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_025.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_025_root_3 :
    (∀ p ∈ chi110_chunk_025, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_025.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_026_root_1 :
    (∀ p ∈ chi110_chunk_026, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_026.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 143 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_026_root_2 :
    (∀ p ∈ chi110_chunk_026, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_026.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_026_root_3 :
    (∀ p ∈ chi110_chunk_026, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_026.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_027_root_1 :
    (∀ p ∈ chi110_chunk_027, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_027.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 125 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_027_root_2 :
    (∀ p ∈ chi110_chunk_027, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_027.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_027_root_3 :
    (∀ p ∈ chi110_chunk_027, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_027.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_028_root_1 :
    (∀ p ∈ chi110_chunk_028, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_028.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 136 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_028_root_2 :
    (∀ p ∈ chi110_chunk_028, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_028.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_028_root_3 :
    (∀ p ∈ chi110_chunk_028, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_028.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_029_root_1 :
    (∀ p ∈ chi110_chunk_029, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_029.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 124 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_029_root_2 :
    (∀ p ∈ chi110_chunk_029, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_029.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_029_root_3 :
    (∀ p ∈ chi110_chunk_029, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_029.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_030_root_1 :
    (∀ p ∈ chi110_chunk_030, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_030.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 150 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_030_root_2 :
    (∀ p ∈ chi110_chunk_030, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_030.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_030_root_3 :
    (∀ p ∈ chi110_chunk_030, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_030.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_031_root_1 :
    (∀ p ∈ chi110_chunk_031, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_031.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 144 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_031_root_2 :
    (∀ p ∈ chi110_chunk_031, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_031.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_031_root_3 :
    (∀ p ∈ chi110_chunk_031, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_031.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_032_root_1 :
    (∀ p ∈ chi110_chunk_032, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_032.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 148 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_032_root_2 :
    (∀ p ∈ chi110_chunk_032, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_032.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_032_root_3 :
    (∀ p ∈ chi110_chunk_032, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_032.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_033_root_1 :
    (∀ p ∈ chi110_chunk_033, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_033.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 162 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_033_root_2 :
    (∀ p ∈ chi110_chunk_033, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_033.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_033_root_3 :
    (∀ p ∈ chi110_chunk_033, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_033.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_034_root_1 :
    (∀ p ∈ chi110_chunk_034, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_034.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 161 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_034_root_2 :
    (∀ p ∈ chi110_chunk_034, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_034.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_034_root_3 :
    (∀ p ∈ chi110_chunk_034, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_034.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_035_root_1 :
    (∀ p ∈ chi110_chunk_035, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_035.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 156 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_035_root_2 :
    (∀ p ∈ chi110_chunk_035, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_035.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_035_root_3 :
    (∀ p ∈ chi110_chunk_035, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_035.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_036_root_1 :
    (∀ p ∈ chi110_chunk_036, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_036.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 174 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_036_root_2 :
    (∀ p ∈ chi110_chunk_036, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_036.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_036_root_3 :
    (∀ p ∈ chi110_chunk_036, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_036.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_037_root_1 :
    (∀ p ∈ chi110_chunk_037, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_037.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 158 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_037_root_2 :
    (∀ p ∈ chi110_chunk_037, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_037.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_037_root_3 :
    (∀ p ∈ chi110_chunk_037, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_037.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_038_root_1 :
    (∀ p ∈ chi110_chunk_038, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_038.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 171 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_038_root_2 :
    (∀ p ∈ chi110_chunk_038, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_038.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_038_root_3 :
    (∀ p ∈ chi110_chunk_038, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_038.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_039_root_1 :
    (∀ p ∈ chi110_chunk_039, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_039.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 162 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_039_root_2 :
    (∀ p ∈ chi110_chunk_039, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_039.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_039_root_3 :
    (∀ p ∈ chi110_chunk_039, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_039.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_040_root_1 :
    (∀ p ∈ chi110_chunk_040, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_040.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 174 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_040_root_2 :
    (∀ p ∈ chi110_chunk_040, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_040.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_040_root_3 :
    (∀ p ∈ chi110_chunk_040, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_040.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_041_root_1 :
    (∀ p ∈ chi110_chunk_041, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_041.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 158 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_041_root_2 :
    (∀ p ∈ chi110_chunk_041, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_041.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_041_root_3 :
    (∀ p ∈ chi110_chunk_041, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_041.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_042_root_1 :
    (∀ p ∈ chi110_chunk_042, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_042.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 174 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_042_root_2 :
    (∀ p ∈ chi110_chunk_042, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_042.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_042_root_3 :
    (∀ p ∈ chi110_chunk_042, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_042.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_043_root_1 :
    (∀ p ∈ chi110_chunk_043, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_043.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 160 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_043_root_2 :
    (∀ p ∈ chi110_chunk_043, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_043.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_043_root_3 :
    (∀ p ∈ chi110_chunk_043, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_043.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_044_root_1 :
    (∀ p ∈ chi110_chunk_044, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_044.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 146 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_044_root_2 :
    (∀ p ∈ chi110_chunk_044, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_044.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_044_root_3 :
    (∀ p ∈ chi110_chunk_044, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_044.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_045_root_1 :
    (∀ p ∈ chi110_chunk_045, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_045.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 112 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_045_root_2 :
    (∀ p ∈ chi110_chunk_045, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_045.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_045_root_3 :
    (∀ p ∈ chi110_chunk_045, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_045.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_046_root_1 :
    (∀ p ∈ chi110_chunk_046, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_046.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 123 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_046_root_2 :
    (∀ p ∈ chi110_chunk_046, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_046.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_046_root_3 :
    (∀ p ∈ chi110_chunk_046, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_046.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_047_root_1 :
    (∀ p ∈ chi110_chunk_047, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_047.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 131 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_047_root_2 :
    (∀ p ∈ chi110_chunk_047, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_047.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_047_root_3 :
    (∀ p ∈ chi110_chunk_047, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_047.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_048_root_1 :
    (∀ p ∈ chi110_chunk_048, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_048.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 128 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_048_root_2 :
    (∀ p ∈ chi110_chunk_048, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_048.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_048_root_3 :
    (∀ p ∈ chi110_chunk_048, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_048.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_049_root_1 :
    (∀ p ∈ chi110_chunk_049, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_049.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 125 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_049_root_2 :
    (∀ p ∈ chi110_chunk_049, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_049.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_049_root_3 :
    (∀ p ∈ chi110_chunk_049, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_049.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_050_root_1 :
    (∀ p ∈ chi110_chunk_050, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_050.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 131 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_050_root_2 :
    (∀ p ∈ chi110_chunk_050, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_050.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_050_root_3 :
    (∀ p ∈ chi110_chunk_050, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_050.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_051_root_1 :
    (∀ p ∈ chi110_chunk_051, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_051.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 143 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_051_root_2 :
    (∀ p ∈ chi110_chunk_051, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_051.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_051_root_3 :
    (∀ p ∈ chi110_chunk_051, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_051.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_052_root_1 :
    (∀ p ∈ chi110_chunk_052, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_052.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 144 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_052_root_2 :
    (∀ p ∈ chi110_chunk_052, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_052.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_052_root_3 :
    (∀ p ∈ chi110_chunk_052, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_052.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_053_root_1 :
    (∀ p ∈ chi110_chunk_053, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_053.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 133 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_053_root_2 :
    (∀ p ∈ chi110_chunk_053, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_053.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_053_root_3 :
    (∀ p ∈ chi110_chunk_053, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_053.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_054_root_1 :
    (∀ p ∈ chi110_chunk_054, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_054.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 144 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_054_root_2 :
    (∀ p ∈ chi110_chunk_054, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_054.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_054_root_3 :
    (∀ p ∈ chi110_chunk_054, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_054.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_055_root_1 :
    (∀ p ∈ chi110_chunk_055, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_055.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 148 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_055_root_2 :
    (∀ p ∈ chi110_chunk_055, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_055.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_055_root_3 :
    (∀ p ∈ chi110_chunk_055, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_055.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_056_root_1 :
    (∀ p ∈ chi110_chunk_056, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_056.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 145 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_056_root_2 :
    (∀ p ∈ chi110_chunk_056, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_056.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_056_root_3 :
    (∀ p ∈ chi110_chunk_056, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_056.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_057_root_1 :
    (∀ p ∈ chi110_chunk_057, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_057.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 151 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_057_root_2 :
    (∀ p ∈ chi110_chunk_057, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_057.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_057_root_3 :
    (∀ p ∈ chi110_chunk_057, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_057.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_058_root_1 :
    (∀ p ∈ chi110_chunk_058, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_058.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 154 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_058_root_2 :
    (∀ p ∈ chi110_chunk_058, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_058.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_058_root_3 :
    (∀ p ∈ chi110_chunk_058, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_058.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_059_root_1 :
    (∀ p ∈ chi110_chunk_059, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_059.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 150 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_059_root_2 :
    (∀ p ∈ chi110_chunk_059, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_059.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_059_root_3 :
    (∀ p ∈ chi110_chunk_059, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_059.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_060_root_1 :
    (∀ p ∈ chi110_chunk_060, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_060.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 161 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_060_root_2 :
    (∀ p ∈ chi110_chunk_060, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_060.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_060_root_3 :
    (∀ p ∈ chi110_chunk_060, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_060.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_061_root_1 :
    (∀ p ∈ chi110_chunk_061, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_061.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 152 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_061_root_2 :
    (∀ p ∈ chi110_chunk_061, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_061.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_061_root_3 :
    (∀ p ∈ chi110_chunk_061, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_061.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_062_root_1 :
    (∀ p ∈ chi110_chunk_062, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_062.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 167 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_062_root_2 :
    (∀ p ∈ chi110_chunk_062, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_062.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_062_root_3 :
    (∀ p ∈ chi110_chunk_062, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_062.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_063_root_1 :
    (∀ p ∈ chi110_chunk_063, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_063.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 153 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_063_root_2 :
    (∀ p ∈ chi110_chunk_063, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_063.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_063_root_3 :
    (∀ p ∈ chi110_chunk_063, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_063.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_064_root_1 :
    (∀ p ∈ chi110_chunk_064, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_064.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 163 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_064_root_2 :
    (∀ p ∈ chi110_chunk_064, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_064.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_064_root_3 :
    (∀ p ∈ chi110_chunk_064, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_064.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_065_root_1 :
    (∀ p ∈ chi110_chunk_065, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_065.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 164 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_065_root_2 :
    (∀ p ∈ chi110_chunk_065, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_065.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_065_root_3 :
    (∀ p ∈ chi110_chunk_065, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_065.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_066_root_1 :
    (∀ p ∈ chi110_chunk_066, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_066.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 72 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_066_root_2 :
    (∀ p ∈ chi110_chunk_066, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_066.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_066_root_3 :
    (∀ p ∈ chi110_chunk_066, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_066.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_067_root_1 :
    (∀ p ∈ chi110_chunk_067, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_067.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 87 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_067_root_2 :
    (∀ p ∈ chi110_chunk_067, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_067.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_067_root_3 :
    (∀ p ∈ chi110_chunk_067, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_067.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_068_root_1 :
    (∀ p ∈ chi110_chunk_068, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_068.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 92 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_068_root_2 :
    (∀ p ∈ chi110_chunk_068, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_068.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_068_root_3 :
    (∀ p ∈ chi110_chunk_068, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_068.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_069_root_1 :
    (∀ p ∈ chi110_chunk_069, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_069.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 105 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_069_root_2 :
    (∀ p ∈ chi110_chunk_069, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_069.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_069_root_3 :
    (∀ p ∈ chi110_chunk_069, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_069.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_070_root_1 :
    (∀ p ∈ chi110_chunk_070, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_070.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 99 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_070_root_2 :
    (∀ p ∈ chi110_chunk_070, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_070.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_070_root_3 :
    (∀ p ∈ chi110_chunk_070, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_070.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_071_root_1 :
    (∀ p ∈ chi110_chunk_071, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_071.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 103 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_071_root_2 :
    (∀ p ∈ chi110_chunk_071, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_071.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_071_root_3 :
    (∀ p ∈ chi110_chunk_071, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_071.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_072_root_1 :
    (∀ p ∈ chi110_chunk_072, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_072.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 107 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_072_root_2 :
    (∀ p ∈ chi110_chunk_072, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_072.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_072_root_3 :
    (∀ p ∈ chi110_chunk_072, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_072.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_073_root_1 :
    (∀ p ∈ chi110_chunk_073, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_073.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 94 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_073_root_2 :
    (∀ p ∈ chi110_chunk_073, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_073.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_073_root_3 :
    (∀ p ∈ chi110_chunk_073, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_073.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_074_root_1 :
    (∀ p ∈ chi110_chunk_074, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_074.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 101 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_074_root_2 :
    (∀ p ∈ chi110_chunk_074, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_074.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_074_root_3 :
    (∀ p ∈ chi110_chunk_074, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_074.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_075_root_1 :
    (∀ p ∈ chi110_chunk_075, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_075.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 111 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_075_root_2 :
    (∀ p ∈ chi110_chunk_075, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_075.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_075_root_3 :
    (∀ p ∈ chi110_chunk_075, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_075.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_076_root_1 :
    (∀ p ∈ chi110_chunk_076, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_076.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 99 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_076_root_2 :
    (∀ p ∈ chi110_chunk_076, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_076.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_076_root_3 :
    (∀ p ∈ chi110_chunk_076, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_076.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_077_root_1 :
    (∀ p ∈ chi110_chunk_077, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_077.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 132 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_077_root_2 :
    (∀ p ∈ chi110_chunk_077, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_077.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_077_root_3 :
    (∀ p ∈ chi110_chunk_077, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_077.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_078_root_1 :
    (∀ p ∈ chi110_chunk_078, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_078.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 122 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_078_root_2 :
    (∀ p ∈ chi110_chunk_078, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_078.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_078_root_3 :
    (∀ p ∈ chi110_chunk_078, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_078.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_079_root_1 :
    (∀ p ∈ chi110_chunk_079, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_079.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 113 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_079_root_2 :
    (∀ p ∈ chi110_chunk_079, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_079.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_079_root_3 :
    (∀ p ∈ chi110_chunk_079, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_079.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_080_root_1 :
    (∀ p ∈ chi110_chunk_080, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_080.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 131 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_080_root_2 :
    (∀ p ∈ chi110_chunk_080, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_080.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_080_root_3 :
    (∀ p ∈ chi110_chunk_080, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_080.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_081_root_1 :
    (∀ p ∈ chi110_chunk_081, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_081.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 142 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_081_root_2 :
    (∀ p ∈ chi110_chunk_081, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_081.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_081_root_3 :
    (∀ p ∈ chi110_chunk_081, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_081.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_082_root_1 :
    (∀ p ∈ chi110_chunk_082, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_082.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 133 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_082_root_2 :
    (∀ p ∈ chi110_chunk_082, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_082.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_082_root_3 :
    (∀ p ∈ chi110_chunk_082, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_082.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_083_root_1 :
    (∀ p ∈ chi110_chunk_083, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_083.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 133 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_083_root_2 :
    (∀ p ∈ chi110_chunk_083, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_083.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_083_root_3 :
    (∀ p ∈ chi110_chunk_083, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_083.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_084_root_1 :
    (∀ p ∈ chi110_chunk_084, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_084.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 141 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_084_root_2 :
    (∀ p ∈ chi110_chunk_084, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_084.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_084_root_3 :
    (∀ p ∈ chi110_chunk_084, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_084.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_085_root_1 :
    (∀ p ∈ chi110_chunk_085, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_085.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 150 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_085_root_2 :
    (∀ p ∈ chi110_chunk_085, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_085.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_085_root_3 :
    (∀ p ∈ chi110_chunk_085, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_085.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_086_root_1 :
    (∀ p ∈ chi110_chunk_086, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_086.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 140 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_086_root_2 :
    (∀ p ∈ chi110_chunk_086, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_086.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_086_root_3 :
    (∀ p ∈ chi110_chunk_086, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_086.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_087_root_1 :
    (∀ p ∈ chi110_chunk_087, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_087.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 145 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_087_root_2 :
    (∀ p ∈ chi110_chunk_087, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_087.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_087_root_3 :
    (∀ p ∈ chi110_chunk_087, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_087.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_088_root_1 :
    (∀ p ∈ chi110_chunk_088, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_088.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 160 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_088_root_2 :
    (∀ p ∈ chi110_chunk_088, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_088.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_088_root_3 :
    (∀ p ∈ chi110_chunk_088, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_088.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_089_root_1 :
    (∀ p ∈ chi110_chunk_089, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_089.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 174 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_089_root_2 :
    (∀ p ∈ chi110_chunk_089, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_089.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_089_root_3 :
    (∀ p ∈ chi110_chunk_089, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_089.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_090_root_1 :
    (∀ p ∈ chi110_chunk_090, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_090.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 107 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_090_root_2 :
    (∀ p ∈ chi110_chunk_090, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_090.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_090_root_3 :
    (∀ p ∈ chi110_chunk_090, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_090.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_091_root_1 :
    (∀ p ∈ chi110_chunk_091, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_091.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_091_root_2 :
    (∀ p ∈ chi110_chunk_091, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_091.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_091_root_3 :
    (∀ p ∈ chi110_chunk_091, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_091.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_092_root_1 :
    (∀ p ∈ chi110_chunk_092, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_092.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_092_root_2 :
    (∀ p ∈ chi110_chunk_092, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_092.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_092_root_3 :
    (∀ p ∈ chi110_chunk_092, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_092.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_093_root_1 :
    (∀ p ∈ chi110_chunk_093, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_093.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_093_root_2 :
    (∀ p ∈ chi110_chunk_093, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_093.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_093_root_3 :
    (∀ p ∈ chi110_chunk_093, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_093.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_094_root_1 :
    (∀ p ∈ chi110_chunk_094, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_094.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_094_root_2 :
    (∀ p ∈ chi110_chunk_094, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_094.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_094_root_3 :
    (∀ p ∈ chi110_chunk_094, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_094.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_095_root_1 :
    (∀ p ∈ chi110_chunk_095, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_095.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_095_root_2 :
    (∀ p ∈ chi110_chunk_095, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_095.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_095_root_3 :
    (∀ p ∈ chi110_chunk_095, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_095.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_096_root_1 :
    (∀ p ∈ chi110_chunk_096, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_096.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_096_root_2 :
    (∀ p ∈ chi110_chunk_096, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_096.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_096_root_3 :
    (∀ p ∈ chi110_chunk_096, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_096.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_097_root_1 :
    (∀ p ∈ chi110_chunk_097, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_097.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_097_root_2 :
    (∀ p ∈ chi110_chunk_097, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_097.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_097_root_3 :
    (∀ p ∈ chi110_chunk_097, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_097.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_098_root_1 :
    (∀ p ∈ chi110_chunk_098, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_098.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_098_root_2 :
    (∀ p ∈ chi110_chunk_098, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_098.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_098_root_3 :
    (∀ p ∈ chi110_chunk_098, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_098.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_099_root_1 :
    (∀ p ∈ chi110_chunk_099, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_099.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_099_root_2 :
    (∀ p ∈ chi110_chunk_099, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_099.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_099_root_3 :
    (∀ p ∈ chi110_chunk_099, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_099.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_100_root_1 :
    (∀ p ∈ chi110_chunk_100, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_100.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_100_root_2 :
    (∀ p ∈ chi110_chunk_100, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_100.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_100_root_3 :
    (∀ p ∈ chi110_chunk_100, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_100.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_101_root_1 :
    (∀ p ∈ chi110_chunk_101, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_101.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_101_root_2 :
    (∀ p ∈ chi110_chunk_101, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_101.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_101_root_3 :
    (∀ p ∈ chi110_chunk_101, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_101.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_102_root_1 :
    (∀ p ∈ chi110_chunk_102, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_102.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_102_root_2 :
    (∀ p ∈ chi110_chunk_102, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_102.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_102_root_3 :
    (∀ p ∈ chi110_chunk_102, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_102.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_103_root_1 :
    (∀ p ∈ chi110_chunk_103, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_103.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_103_root_2 :
    (∀ p ∈ chi110_chunk_103, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_103.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_103_root_3 :
    (∀ p ∈ chi110_chunk_103, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_103.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_104_root_1 :
    (∀ p ∈ chi110_chunk_104, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_104.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_104_root_2 :
    (∀ p ∈ chi110_chunk_104, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_104.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_104_root_3 :
    (∀ p ∈ chi110_chunk_104, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_104.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_105_root_1 :
    (∀ p ∈ chi110_chunk_105, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_105.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_105_root_2 :
    (∀ p ∈ chi110_chunk_105, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_105.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_105_root_3 :
    (∀ p ∈ chi110_chunk_105, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_105.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_106_root_1 :
    (∀ p ∈ chi110_chunk_106, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_106.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_106_root_2 :
    (∀ p ∈ chi110_chunk_106, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_106.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_106_root_3 :
    (∀ p ∈ chi110_chunk_106, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_106.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_107_root_1 :
    (∀ p ∈ chi110_chunk_107, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_107.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_107_root_2 :
    (∀ p ∈ chi110_chunk_107, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_107.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_107_root_3 :
    (∀ p ∈ chi110_chunk_107, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_107.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_108_root_1 :
    (∀ p ∈ chi110_chunk_108, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_108.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_108_root_2 :
    (∀ p ∈ chi110_chunk_108, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_108.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_108_root_3 :
    (∀ p ∈ chi110_chunk_108, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_108.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_109_root_1 :
    (∀ p ∈ chi110_chunk_109, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_109.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_109_root_2 :
    (∀ p ∈ chi110_chunk_109, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_109.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_109_root_3 :
    (∀ p ∈ chi110_chunk_109, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_109.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_110_root_1 :
    (∀ p ∈ chi110_chunk_110, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_110.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_110_root_2 :
    (∀ p ∈ chi110_chunk_110, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_110.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_110_root_3 :
    (∀ p ∈ chi110_chunk_110, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_110.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_111_root_1 :
    (∀ p ∈ chi110_chunk_111, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_111.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_111_root_2 :
    (∀ p ∈ chi110_chunk_111, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_111.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_111_root_3 :
    (∀ p ∈ chi110_chunk_111, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_111.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_112_root_1 :
    (∀ p ∈ chi110_chunk_112, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_112.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_112_root_2 :
    (∀ p ∈ chi110_chunk_112, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_112.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_112_root_3 :
    (∀ p ∈ chi110_chunk_112, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_112.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_113_root_1 :
    (∀ p ∈ chi110_chunk_113, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_113.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_113_root_2 :
    (∀ p ∈ chi110_chunk_113, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_113.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_113_root_3 :
    (∀ p ∈ chi110_chunk_113, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_113.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_114_root_1 :
    (∀ p ∈ chi110_chunk_114, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_114.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_114_root_2 :
    (∀ p ∈ chi110_chunk_114, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_114.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_114_root_3 :
    (∀ p ∈ chi110_chunk_114, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_114.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_115_root_1 :
    (∀ p ∈ chi110_chunk_115, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_115.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_115_root_2 :
    (∀ p ∈ chi110_chunk_115, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_115.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_115_root_3 :
    (∀ p ∈ chi110_chunk_115, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_115.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_116_root_1 :
    (∀ p ∈ chi110_chunk_116, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_116.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_116_root_2 :
    (∀ p ∈ chi110_chunk_116, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_116.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_116_root_3 :
    (∀ p ∈ chi110_chunk_116, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_116.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_117_root_1 :
    (∀ p ∈ chi110_chunk_117, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_117.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_117_root_2 :
    (∀ p ∈ chi110_chunk_117, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_117.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_117_root_3 :
    (∀ p ∈ chi110_chunk_117, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_117.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_118_root_1 :
    (∀ p ∈ chi110_chunk_118, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_118.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_118_root_2 :
    (∀ p ∈ chi110_chunk_118, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_118.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_118_root_3 :
    (∀ p ∈ chi110_chunk_118, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_118.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_119_root_1 :
    (∀ p ∈ chi110_chunk_119, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_119.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_119_root_2 :
    (∀ p ∈ chi110_chunk_119, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_119.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_119_root_3 :
    (∀ p ∈ chi110_chunk_119, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_119.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_120_root_1 :
    (∀ p ∈ chi110_chunk_120, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_120.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_120_root_2 :
    (∀ p ∈ chi110_chunk_120, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_120.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_120_root_3 :
    (∀ p ∈ chi110_chunk_120, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_120.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_121_root_1 :
    (∀ p ∈ chi110_chunk_121, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_121.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_121_root_2 :
    (∀ p ∈ chi110_chunk_121, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_121.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_121_root_3 :
    (∀ p ∈ chi110_chunk_121, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_121.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_122_root_1 :
    (∀ p ∈ chi110_chunk_122, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_122.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_122_root_2 :
    (∀ p ∈ chi110_chunk_122, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_122.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_122_root_3 :
    (∀ p ∈ chi110_chunk_122, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_122.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_123_root_1 :
    (∀ p ∈ chi110_chunk_123, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_123.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_123_root_2 :
    (∀ p ∈ chi110_chunk_123, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_123.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_123_root_3 :
    (∀ p ∈ chi110_chunk_123, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_123.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_124_root_1 :
    (∀ p ∈ chi110_chunk_124, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_124.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_124_root_2 :
    (∀ p ∈ chi110_chunk_124, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_124.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_124_root_3 :
    (∀ p ∈ chi110_chunk_124, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_124.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_125_root_1 :
    (∀ p ∈ chi110_chunk_125, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_125.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_125_root_2 :
    (∀ p ∈ chi110_chunk_125, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_125.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_125_root_3 :
    (∀ p ∈ chi110_chunk_125, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_125.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_126_root_1 :
    (∀ p ∈ chi110_chunk_126, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_126.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_126_root_2 :
    (∀ p ∈ chi110_chunk_126, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_126.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_126_root_3 :
    (∀ p ∈ chi110_chunk_126, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_126.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_127_root_1 :
    (∀ p ∈ chi110_chunk_127, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_127.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_127_root_2 :
    (∀ p ∈ chi110_chunk_127, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_127.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_127_root_3 :
    (∀ p ∈ chi110_chunk_127, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_127.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_128_root_1 :
    (∀ p ∈ chi110_chunk_128, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_128.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_128_root_2 :
    (∀ p ∈ chi110_chunk_128, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_128.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_128_root_3 :
    (∀ p ∈ chi110_chunk_128, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_128.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_129_root_1 :
    (∀ p ∈ chi110_chunk_129, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_129.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_129_root_2 :
    (∀ p ∈ chi110_chunk_129, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_129.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_129_root_3 :
    (∀ p ∈ chi110_chunk_129, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_129.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_130_root_1 :
    (∀ p ∈ chi110_chunk_130, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_130.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_130_root_2 :
    (∀ p ∈ chi110_chunk_130, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_130.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_130_root_3 :
    (∀ p ∈ chi110_chunk_130, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_130.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_131_root_1 :
    (∀ p ∈ chi110_chunk_131, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_131.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_131_root_2 :
    (∀ p ∈ chi110_chunk_131, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_131.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_131_root_3 :
    (∀ p ∈ chi110_chunk_131, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_131.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_132_root_1 :
    (∀ p ∈ chi110_chunk_132, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_132.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_132_root_2 :
    (∀ p ∈ chi110_chunk_132, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_132.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_132_root_3 :
    (∀ p ∈ chi110_chunk_132, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_132.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_133_root_1 :
    (∀ p ∈ chi110_chunk_133, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_133.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_133_root_2 :
    (∀ p ∈ chi110_chunk_133, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_133.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_133_root_3 :
    (∀ p ∈ chi110_chunk_133, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_133.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_134_root_1 :
    (∀ p ∈ chi110_chunk_134, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_134.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_134_root_2 :
    (∀ p ∈ chi110_chunk_134, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_134.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_134_root_3 :
    (∀ p ∈ chi110_chunk_134, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_134.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_135_root_1 :
    (∀ p ∈ chi110_chunk_135, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_135.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_135_root_2 :
    (∀ p ∈ chi110_chunk_135, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_135.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_135_root_3 :
    (∀ p ∈ chi110_chunk_135, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_135.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_136_root_1 :
    (∀ p ∈ chi110_chunk_136, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_136.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_136_root_2 :
    (∀ p ∈ chi110_chunk_136, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_136.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_136_root_3 :
    (∀ p ∈ chi110_chunk_136, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_136.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_137_root_1 :
    (∀ p ∈ chi110_chunk_137, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_137.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_137_root_2 :
    (∀ p ∈ chi110_chunk_137, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_137.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_137_root_3 :
    (∀ p ∈ chi110_chunk_137, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_137.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_138_root_1 :
    (∀ p ∈ chi110_chunk_138, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_138.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_138_root_2 :
    (∀ p ∈ chi110_chunk_138, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_138.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 205 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_138_root_3 :
    (∀ p ∈ chi110_chunk_138, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_138.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_139_root_1 :
    (∀ p ∈ chi110_chunk_139, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_139.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_139_root_2 :
    (∀ p ∈ chi110_chunk_139, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_139.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 75 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_139_root_3 :
    (∀ p ∈ chi110_chunk_139, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_139.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_140_root_1 :
    (∀ p ∈ chi110_chunk_140, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_140.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_140_root_2 :
    (∀ p ∈ chi110_chunk_140, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_140.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 96 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_140_root_3 :
    (∀ p ∈ chi110_chunk_140, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_140.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_141_root_1 :
    (∀ p ∈ chi110_chunk_141, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_141.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_141_root_2 :
    (∀ p ∈ chi110_chunk_141, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_141.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 95 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_141_root_3 :
    (∀ p ∈ chi110_chunk_141, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_141.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_142_root_1 :
    (∀ p ∈ chi110_chunk_142, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_142.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_142_root_2 :
    (∀ p ∈ chi110_chunk_142, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_142.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 117 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_142_root_3 :
    (∀ p ∈ chi110_chunk_142, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_142.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_143_root_1 :
    (∀ p ∈ chi110_chunk_143, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_143.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_143_root_2 :
    (∀ p ∈ chi110_chunk_143, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_143.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 112 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_143_root_3 :
    (∀ p ∈ chi110_chunk_143, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_143.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_144_root_1 :
    (∀ p ∈ chi110_chunk_144, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_144.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_144_root_2 :
    (∀ p ∈ chi110_chunk_144, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_144.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 113 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_144_root_3 :
    (∀ p ∈ chi110_chunk_144, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_144.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_145_root_1 :
    (∀ p ∈ chi110_chunk_145, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_145.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_145_root_2 :
    (∀ p ∈ chi110_chunk_145, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_145.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 130 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_145_root_3 :
    (∀ p ∈ chi110_chunk_145, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_145.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_146_root_1 :
    (∀ p ∈ chi110_chunk_146, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_146.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_146_root_2 :
    (∀ p ∈ chi110_chunk_146, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_146.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 118 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_146_root_3 :
    (∀ p ∈ chi110_chunk_146, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_146.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_147_root_1 :
    (∀ p ∈ chi110_chunk_147, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_147.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_147_root_2 :
    (∀ p ∈ chi110_chunk_147, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_147.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 140 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_147_root_3 :
    (∀ p ∈ chi110_chunk_147, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_147.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_148_root_1 :
    (∀ p ∈ chi110_chunk_148, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_148.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_148_root_2 :
    (∀ p ∈ chi110_chunk_148, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_148.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 128 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_148_root_3 :
    (∀ p ∈ chi110_chunk_148, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_148.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_149_root_1 :
    (∀ p ∈ chi110_chunk_149, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_149.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_149_root_2 :
    (∀ p ∈ chi110_chunk_149, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_149.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 135 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_149_root_3 :
    (∀ p ∈ chi110_chunk_149, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_149.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_150_root_1 :
    (∀ p ∈ chi110_chunk_150, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_150.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_150_root_2 :
    (∀ p ∈ chi110_chunk_150, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_150.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 143 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_150_root_3 :
    (∀ p ∈ chi110_chunk_150, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_150.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_151_root_1 :
    (∀ p ∈ chi110_chunk_151, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_151.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_151_root_2 :
    (∀ p ∈ chi110_chunk_151, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_151.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 141 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_151_root_3 :
    (∀ p ∈ chi110_chunk_151, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_151.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_152_root_1 :
    (∀ p ∈ chi110_chunk_152, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_152.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_152_root_2 :
    (∀ p ∈ chi110_chunk_152, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_152.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 134 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_152_root_3 :
    (∀ p ∈ chi110_chunk_152, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_152.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_153_root_1 :
    (∀ p ∈ chi110_chunk_153, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_153.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_153_root_2 :
    (∀ p ∈ chi110_chunk_153, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_153.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 149 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_153_root_3 :
    (∀ p ∈ chi110_chunk_153, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_153.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_154_root_1 :
    (∀ p ∈ chi110_chunk_154, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_154.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_154_root_2 :
    (∀ p ∈ chi110_chunk_154, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_154.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 153 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_154_root_3 :
    (∀ p ∈ chi110_chunk_154, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_154.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_155_root_1 :
    (∀ p ∈ chi110_chunk_155, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_155.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_155_root_2 :
    (∀ p ∈ chi110_chunk_155, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_155.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 134 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_155_root_3 :
    (∀ p ∈ chi110_chunk_155, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_155.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_156_root_1 :
    (∀ p ∈ chi110_chunk_156, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_156.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_156_root_2 :
    (∀ p ∈ chi110_chunk_156, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_156.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 149 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_156_root_3 :
    (∀ p ∈ chi110_chunk_156, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_156.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_157_root_1 :
    (∀ p ∈ chi110_chunk_157, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi110_chunk_157.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_157_root_2 :
    (∀ p ∈ chi110_chunk_157, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi110_chunk_157.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 65 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi110_chunk_157_root_3 :
    (∀ p ∈ chi110_chunk_157, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi110_chunk_157.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 100 := by
  decide

/-- Lift the bounded certificates through the outer list of chunks. -/
theorem chi110_chunks_endpoint_1 : ∀ chunk ∈ chi110_chunks, ∀ p ∈ chunk,
    0 < intFactorNumerator p.1 p.2 root1Lower * intFactorNumerator p.1 p.2 root1Upper := by
  intro chunk hchunk
  simp only [chi110_chunks, List.mem_cons, List.mem_nil_iff] at hchunk
  rcases hchunk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfalse

  · exact (chi110_chunk_000_root_1).1
  · exact (chi110_chunk_001_root_1).1
  · exact (chi110_chunk_002_root_1).1
  · exact (chi110_chunk_003_root_1).1
  · exact (chi110_chunk_004_root_1).1
  · exact (chi110_chunk_005_root_1).1
  · exact (chi110_chunk_006_root_1).1
  · exact (chi110_chunk_007_root_1).1
  · exact (chi110_chunk_008_root_1).1
  · exact (chi110_chunk_009_root_1).1
  · exact (chi110_chunk_010_root_1).1
  · exact (chi110_chunk_011_root_1).1
  · exact (chi110_chunk_012_root_1).1
  · exact (chi110_chunk_013_root_1).1
  · exact (chi110_chunk_014_root_1).1
  · exact (chi110_chunk_015_root_1).1
  · exact (chi110_chunk_016_root_1).1
  · exact (chi110_chunk_017_root_1).1
  · exact (chi110_chunk_018_root_1).1
  · exact (chi110_chunk_019_root_1).1
  · exact (chi110_chunk_020_root_1).1
  · exact (chi110_chunk_021_root_1).1
  · exact (chi110_chunk_022_root_1).1
  · exact (chi110_chunk_023_root_1).1
  · exact (chi110_chunk_024_root_1).1
  · exact (chi110_chunk_025_root_1).1
  · exact (chi110_chunk_026_root_1).1
  · exact (chi110_chunk_027_root_1).1
  · exact (chi110_chunk_028_root_1).1
  · exact (chi110_chunk_029_root_1).1
  · exact (chi110_chunk_030_root_1).1
  · exact (chi110_chunk_031_root_1).1
  · exact (chi110_chunk_032_root_1).1
  · exact (chi110_chunk_033_root_1).1
  · exact (chi110_chunk_034_root_1).1
  · exact (chi110_chunk_035_root_1).1
  · exact (chi110_chunk_036_root_1).1
  · exact (chi110_chunk_037_root_1).1
  · exact (chi110_chunk_038_root_1).1
  · exact (chi110_chunk_039_root_1).1
  · exact (chi110_chunk_040_root_1).1
  · exact (chi110_chunk_041_root_1).1
  · exact (chi110_chunk_042_root_1).1
  · exact (chi110_chunk_043_root_1).1
  · exact (chi110_chunk_044_root_1).1
  · exact (chi110_chunk_045_root_1).1
  · exact (chi110_chunk_046_root_1).1
  · exact (chi110_chunk_047_root_1).1
  · exact (chi110_chunk_048_root_1).1
  · exact (chi110_chunk_049_root_1).1
  · exact (chi110_chunk_050_root_1).1
  · exact (chi110_chunk_051_root_1).1
  · exact (chi110_chunk_052_root_1).1
  · exact (chi110_chunk_053_root_1).1
  · exact (chi110_chunk_054_root_1).1
  · exact (chi110_chunk_055_root_1).1
  · exact (chi110_chunk_056_root_1).1
  · exact (chi110_chunk_057_root_1).1
  · exact (chi110_chunk_058_root_1).1
  · exact (chi110_chunk_059_root_1).1
  · exact (chi110_chunk_060_root_1).1
  · exact (chi110_chunk_061_root_1).1
  · exact (chi110_chunk_062_root_1).1
  · exact (chi110_chunk_063_root_1).1
  · exact (chi110_chunk_064_root_1).1
  · exact (chi110_chunk_065_root_1).1
  · exact (chi110_chunk_066_root_1).1
  · exact (chi110_chunk_067_root_1).1
  · exact (chi110_chunk_068_root_1).1
  · exact (chi110_chunk_069_root_1).1
  · exact (chi110_chunk_070_root_1).1
  · exact (chi110_chunk_071_root_1).1
  · exact (chi110_chunk_072_root_1).1
  · exact (chi110_chunk_073_root_1).1
  · exact (chi110_chunk_074_root_1).1
  · exact (chi110_chunk_075_root_1).1
  · exact (chi110_chunk_076_root_1).1
  · exact (chi110_chunk_077_root_1).1
  · exact (chi110_chunk_078_root_1).1
  · exact (chi110_chunk_079_root_1).1
  · exact (chi110_chunk_080_root_1).1
  · exact (chi110_chunk_081_root_1).1
  · exact (chi110_chunk_082_root_1).1
  · exact (chi110_chunk_083_root_1).1
  · exact (chi110_chunk_084_root_1).1
  · exact (chi110_chunk_085_root_1).1
  · exact (chi110_chunk_086_root_1).1
  · exact (chi110_chunk_087_root_1).1
  · exact (chi110_chunk_088_root_1).1
  · exact (chi110_chunk_089_root_1).1
  · exact (chi110_chunk_090_root_1).1
  · exact (chi110_chunk_091_root_1).1
  · exact (chi110_chunk_092_root_1).1
  · exact (chi110_chunk_093_root_1).1
  · exact (chi110_chunk_094_root_1).1
  · exact (chi110_chunk_095_root_1).1
  · exact (chi110_chunk_096_root_1).1
  · exact (chi110_chunk_097_root_1).1
  · exact (chi110_chunk_098_root_1).1
  · exact (chi110_chunk_099_root_1).1
  · exact (chi110_chunk_100_root_1).1
  · exact (chi110_chunk_101_root_1).1
  · exact (chi110_chunk_102_root_1).1
  · exact (chi110_chunk_103_root_1).1
  · exact (chi110_chunk_104_root_1).1
  · exact (chi110_chunk_105_root_1).1
  · exact (chi110_chunk_106_root_1).1
  · exact (chi110_chunk_107_root_1).1
  · exact (chi110_chunk_108_root_1).1
  · exact (chi110_chunk_109_root_1).1
  · exact (chi110_chunk_110_root_1).1
  · exact (chi110_chunk_111_root_1).1
  · exact (chi110_chunk_112_root_1).1
  · exact (chi110_chunk_113_root_1).1
  · exact (chi110_chunk_114_root_1).1
  · exact (chi110_chunk_115_root_1).1
  · exact (chi110_chunk_116_root_1).1
  · exact (chi110_chunk_117_root_1).1
  · exact (chi110_chunk_118_root_1).1
  · exact (chi110_chunk_119_root_1).1
  · exact (chi110_chunk_120_root_1).1
  · exact (chi110_chunk_121_root_1).1
  · exact (chi110_chunk_122_root_1).1
  · exact (chi110_chunk_123_root_1).1
  · exact (chi110_chunk_124_root_1).1
  · exact (chi110_chunk_125_root_1).1
  · exact (chi110_chunk_126_root_1).1
  · exact (chi110_chunk_127_root_1).1
  · exact (chi110_chunk_128_root_1).1
  · exact (chi110_chunk_129_root_1).1
  · exact (chi110_chunk_130_root_1).1
  · exact (chi110_chunk_131_root_1).1
  · exact (chi110_chunk_132_root_1).1
  · exact (chi110_chunk_133_root_1).1
  · exact (chi110_chunk_134_root_1).1
  · exact (chi110_chunk_135_root_1).1
  · exact (chi110_chunk_136_root_1).1
  · exact (chi110_chunk_137_root_1).1
  · exact (chi110_chunk_138_root_1).1
  · exact (chi110_chunk_139_root_1).1
  · exact (chi110_chunk_140_root_1).1
  · exact (chi110_chunk_141_root_1).1
  · exact (chi110_chunk_142_root_1).1
  · exact (chi110_chunk_143_root_1).1
  · exact (chi110_chunk_144_root_1).1
  · exact (chi110_chunk_145_root_1).1
  · exact (chi110_chunk_146_root_1).1
  · exact (chi110_chunk_147_root_1).1
  · exact (chi110_chunk_148_root_1).1
  · exact (chi110_chunk_149_root_1).1
  · exact (chi110_chunk_150_root_1).1
  · exact (chi110_chunk_151_root_1).1
  · exact (chi110_chunk_152_root_1).1
  · exact (chi110_chunk_153_root_1).1
  · exact (chi110_chunk_154_root_1).1
  · exact (chi110_chunk_155_root_1).1
  · exact (chi110_chunk_156_root_1).1
  · exact (chi110_chunk_157_root_1).1
  · exact hfalse.elim

theorem chi110_endpoint_1 : ∀ p ∈ chi110_data,
    0 < intFactorNumerator p.1 p.2 root1Lower * intFactorNumerator p.1 p.2 root1Upper := by
  rw [chi110_data]
  exact List.forall_mem_flatten.mpr (chi110_chunks_endpoint_1)

/-- Sum the 158 independently decided chunk counts, without deciding the
40,000-factor flattened list in one proof. -/
theorem chi110_count_1 :
    chi110_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) =
      14186 := by
  simp only [chi110_data, List.countP_flatten, chi110_chunks,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    (chi110_chunk_000_root_1).2,
    (chi110_chunk_001_root_1).2,
    (chi110_chunk_002_root_1).2,
    (chi110_chunk_003_root_1).2,
    (chi110_chunk_004_root_1).2,
    (chi110_chunk_005_root_1).2,
    (chi110_chunk_006_root_1).2,
    (chi110_chunk_007_root_1).2,
    (chi110_chunk_008_root_1).2,
    (chi110_chunk_009_root_1).2,
    (chi110_chunk_010_root_1).2,
    (chi110_chunk_011_root_1).2,
    (chi110_chunk_012_root_1).2,
    (chi110_chunk_013_root_1).2,
    (chi110_chunk_014_root_1).2,
    (chi110_chunk_015_root_1).2,
    (chi110_chunk_016_root_1).2,
    (chi110_chunk_017_root_1).2,
    (chi110_chunk_018_root_1).2,
    (chi110_chunk_019_root_1).2,
    (chi110_chunk_020_root_1).2,
    (chi110_chunk_021_root_1).2,
    (chi110_chunk_022_root_1).2,
    (chi110_chunk_023_root_1).2,
    (chi110_chunk_024_root_1).2,
    (chi110_chunk_025_root_1).2,
    (chi110_chunk_026_root_1).2,
    (chi110_chunk_027_root_1).2,
    (chi110_chunk_028_root_1).2,
    (chi110_chunk_029_root_1).2,
    (chi110_chunk_030_root_1).2,
    (chi110_chunk_031_root_1).2,
    (chi110_chunk_032_root_1).2,
    (chi110_chunk_033_root_1).2,
    (chi110_chunk_034_root_1).2,
    (chi110_chunk_035_root_1).2,
    (chi110_chunk_036_root_1).2,
    (chi110_chunk_037_root_1).2,
    (chi110_chunk_038_root_1).2,
    (chi110_chunk_039_root_1).2,
    (chi110_chunk_040_root_1).2,
    (chi110_chunk_041_root_1).2,
    (chi110_chunk_042_root_1).2,
    (chi110_chunk_043_root_1).2,
    (chi110_chunk_044_root_1).2,
    (chi110_chunk_045_root_1).2,
    (chi110_chunk_046_root_1).2,
    (chi110_chunk_047_root_1).2,
    (chi110_chunk_048_root_1).2,
    (chi110_chunk_049_root_1).2,
    (chi110_chunk_050_root_1).2,
    (chi110_chunk_051_root_1).2,
    (chi110_chunk_052_root_1).2,
    (chi110_chunk_053_root_1).2,
    (chi110_chunk_054_root_1).2,
    (chi110_chunk_055_root_1).2,
    (chi110_chunk_056_root_1).2,
    (chi110_chunk_057_root_1).2,
    (chi110_chunk_058_root_1).2,
    (chi110_chunk_059_root_1).2,
    (chi110_chunk_060_root_1).2,
    (chi110_chunk_061_root_1).2,
    (chi110_chunk_062_root_1).2,
    (chi110_chunk_063_root_1).2,
    (chi110_chunk_064_root_1).2,
    (chi110_chunk_065_root_1).2,
    (chi110_chunk_066_root_1).2,
    (chi110_chunk_067_root_1).2,
    (chi110_chunk_068_root_1).2,
    (chi110_chunk_069_root_1).2,
    (chi110_chunk_070_root_1).2,
    (chi110_chunk_071_root_1).2,
    (chi110_chunk_072_root_1).2,
    (chi110_chunk_073_root_1).2,
    (chi110_chunk_074_root_1).2,
    (chi110_chunk_075_root_1).2,
    (chi110_chunk_076_root_1).2,
    (chi110_chunk_077_root_1).2,
    (chi110_chunk_078_root_1).2,
    (chi110_chunk_079_root_1).2,
    (chi110_chunk_080_root_1).2,
    (chi110_chunk_081_root_1).2,
    (chi110_chunk_082_root_1).2,
    (chi110_chunk_083_root_1).2,
    (chi110_chunk_084_root_1).2,
    (chi110_chunk_085_root_1).2,
    (chi110_chunk_086_root_1).2,
    (chi110_chunk_087_root_1).2,
    (chi110_chunk_088_root_1).2,
    (chi110_chunk_089_root_1).2,
    (chi110_chunk_090_root_1).2,
    (chi110_chunk_091_root_1).2,
    (chi110_chunk_092_root_1).2,
    (chi110_chunk_093_root_1).2,
    (chi110_chunk_094_root_1).2,
    (chi110_chunk_095_root_1).2,
    (chi110_chunk_096_root_1).2,
    (chi110_chunk_097_root_1).2,
    (chi110_chunk_098_root_1).2,
    (chi110_chunk_099_root_1).2,
    (chi110_chunk_100_root_1).2,
    (chi110_chunk_101_root_1).2,
    (chi110_chunk_102_root_1).2,
    (chi110_chunk_103_root_1).2,
    (chi110_chunk_104_root_1).2,
    (chi110_chunk_105_root_1).2,
    (chi110_chunk_106_root_1).2,
    (chi110_chunk_107_root_1).2,
    (chi110_chunk_108_root_1).2,
    (chi110_chunk_109_root_1).2,
    (chi110_chunk_110_root_1).2,
    (chi110_chunk_111_root_1).2,
    (chi110_chunk_112_root_1).2,
    (chi110_chunk_113_root_1).2,
    (chi110_chunk_114_root_1).2,
    (chi110_chunk_115_root_1).2,
    (chi110_chunk_116_root_1).2,
    (chi110_chunk_117_root_1).2,
    (chi110_chunk_118_root_1).2,
    (chi110_chunk_119_root_1).2,
    (chi110_chunk_120_root_1).2,
    (chi110_chunk_121_root_1).2,
    (chi110_chunk_122_root_1).2,
    (chi110_chunk_123_root_1).2,
    (chi110_chunk_124_root_1).2,
    (chi110_chunk_125_root_1).2,
    (chi110_chunk_126_root_1).2,
    (chi110_chunk_127_root_1).2,
    (chi110_chunk_128_root_1).2,
    (chi110_chunk_129_root_1).2,
    (chi110_chunk_130_root_1).2,
    (chi110_chunk_131_root_1).2,
    (chi110_chunk_132_root_1).2,
    (chi110_chunk_133_root_1).2,
    (chi110_chunk_134_root_1).2,
    (chi110_chunk_135_root_1).2,
    (chi110_chunk_136_root_1).2,
    (chi110_chunk_137_root_1).2,
    (chi110_chunk_138_root_1).2,
    (chi110_chunk_139_root_1).2,
    (chi110_chunk_140_root_1).2,
    (chi110_chunk_141_root_1).2,
    (chi110_chunk_142_root_1).2,
    (chi110_chunk_143_root_1).2,
    (chi110_chunk_144_root_1).2,
    (chi110_chunk_145_root_1).2,
    (chi110_chunk_146_root_1).2,
    (chi110_chunk_147_root_1).2,
    (chi110_chunk_148_root_1).2,
    (chi110_chunk_149_root_1).2,
    (chi110_chunk_150_root_1).2,
    (chi110_chunk_151_root_1).2,
    (chi110_chunk_152_root_1).2,
    (chi110_chunk_153_root_1).2,
    (chi110_chunk_154_root_1).2,
    (chi110_chunk_155_root_1).2,
    (chi110_chunk_156_root_1).2,
    (chi110_chunk_157_root_1).2]
  norm_num

theorem chi110_even_1 :
    Even (chi110_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0))) := by
  rw [chi110_count_1]
  decide

/-- Lift the bounded certificates through the outer list of chunks. -/
theorem chi110_chunks_endpoint_2 : ∀ chunk ∈ chi110_chunks, ∀ p ∈ chunk,
    0 < intFactorNumerator p.1 p.2 root2Lower * intFactorNumerator p.1 p.2 root2Upper := by
  intro chunk hchunk
  simp only [chi110_chunks, List.mem_cons, List.mem_nil_iff] at hchunk
  rcases hchunk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfalse

  · exact (chi110_chunk_000_root_2).1
  · exact (chi110_chunk_001_root_2).1
  · exact (chi110_chunk_002_root_2).1
  · exact (chi110_chunk_003_root_2).1
  · exact (chi110_chunk_004_root_2).1
  · exact (chi110_chunk_005_root_2).1
  · exact (chi110_chunk_006_root_2).1
  · exact (chi110_chunk_007_root_2).1
  · exact (chi110_chunk_008_root_2).1
  · exact (chi110_chunk_009_root_2).1
  · exact (chi110_chunk_010_root_2).1
  · exact (chi110_chunk_011_root_2).1
  · exact (chi110_chunk_012_root_2).1
  · exact (chi110_chunk_013_root_2).1
  · exact (chi110_chunk_014_root_2).1
  · exact (chi110_chunk_015_root_2).1
  · exact (chi110_chunk_016_root_2).1
  · exact (chi110_chunk_017_root_2).1
  · exact (chi110_chunk_018_root_2).1
  · exact (chi110_chunk_019_root_2).1
  · exact (chi110_chunk_020_root_2).1
  · exact (chi110_chunk_021_root_2).1
  · exact (chi110_chunk_022_root_2).1
  · exact (chi110_chunk_023_root_2).1
  · exact (chi110_chunk_024_root_2).1
  · exact (chi110_chunk_025_root_2).1
  · exact (chi110_chunk_026_root_2).1
  · exact (chi110_chunk_027_root_2).1
  · exact (chi110_chunk_028_root_2).1
  · exact (chi110_chunk_029_root_2).1
  · exact (chi110_chunk_030_root_2).1
  · exact (chi110_chunk_031_root_2).1
  · exact (chi110_chunk_032_root_2).1
  · exact (chi110_chunk_033_root_2).1
  · exact (chi110_chunk_034_root_2).1
  · exact (chi110_chunk_035_root_2).1
  · exact (chi110_chunk_036_root_2).1
  · exact (chi110_chunk_037_root_2).1
  · exact (chi110_chunk_038_root_2).1
  · exact (chi110_chunk_039_root_2).1
  · exact (chi110_chunk_040_root_2).1
  · exact (chi110_chunk_041_root_2).1
  · exact (chi110_chunk_042_root_2).1
  · exact (chi110_chunk_043_root_2).1
  · exact (chi110_chunk_044_root_2).1
  · exact (chi110_chunk_045_root_2).1
  · exact (chi110_chunk_046_root_2).1
  · exact (chi110_chunk_047_root_2).1
  · exact (chi110_chunk_048_root_2).1
  · exact (chi110_chunk_049_root_2).1
  · exact (chi110_chunk_050_root_2).1
  · exact (chi110_chunk_051_root_2).1
  · exact (chi110_chunk_052_root_2).1
  · exact (chi110_chunk_053_root_2).1
  · exact (chi110_chunk_054_root_2).1
  · exact (chi110_chunk_055_root_2).1
  · exact (chi110_chunk_056_root_2).1
  · exact (chi110_chunk_057_root_2).1
  · exact (chi110_chunk_058_root_2).1
  · exact (chi110_chunk_059_root_2).1
  · exact (chi110_chunk_060_root_2).1
  · exact (chi110_chunk_061_root_2).1
  · exact (chi110_chunk_062_root_2).1
  · exact (chi110_chunk_063_root_2).1
  · exact (chi110_chunk_064_root_2).1
  · exact (chi110_chunk_065_root_2).1
  · exact (chi110_chunk_066_root_2).1
  · exact (chi110_chunk_067_root_2).1
  · exact (chi110_chunk_068_root_2).1
  · exact (chi110_chunk_069_root_2).1
  · exact (chi110_chunk_070_root_2).1
  · exact (chi110_chunk_071_root_2).1
  · exact (chi110_chunk_072_root_2).1
  · exact (chi110_chunk_073_root_2).1
  · exact (chi110_chunk_074_root_2).1
  · exact (chi110_chunk_075_root_2).1
  · exact (chi110_chunk_076_root_2).1
  · exact (chi110_chunk_077_root_2).1
  · exact (chi110_chunk_078_root_2).1
  · exact (chi110_chunk_079_root_2).1
  · exact (chi110_chunk_080_root_2).1
  · exact (chi110_chunk_081_root_2).1
  · exact (chi110_chunk_082_root_2).1
  · exact (chi110_chunk_083_root_2).1
  · exact (chi110_chunk_084_root_2).1
  · exact (chi110_chunk_085_root_2).1
  · exact (chi110_chunk_086_root_2).1
  · exact (chi110_chunk_087_root_2).1
  · exact (chi110_chunk_088_root_2).1
  · exact (chi110_chunk_089_root_2).1
  · exact (chi110_chunk_090_root_2).1
  · exact (chi110_chunk_091_root_2).1
  · exact (chi110_chunk_092_root_2).1
  · exact (chi110_chunk_093_root_2).1
  · exact (chi110_chunk_094_root_2).1
  · exact (chi110_chunk_095_root_2).1
  · exact (chi110_chunk_096_root_2).1
  · exact (chi110_chunk_097_root_2).1
  · exact (chi110_chunk_098_root_2).1
  · exact (chi110_chunk_099_root_2).1
  · exact (chi110_chunk_100_root_2).1
  · exact (chi110_chunk_101_root_2).1
  · exact (chi110_chunk_102_root_2).1
  · exact (chi110_chunk_103_root_2).1
  · exact (chi110_chunk_104_root_2).1
  · exact (chi110_chunk_105_root_2).1
  · exact (chi110_chunk_106_root_2).1
  · exact (chi110_chunk_107_root_2).1
  · exact (chi110_chunk_108_root_2).1
  · exact (chi110_chunk_109_root_2).1
  · exact (chi110_chunk_110_root_2).1
  · exact (chi110_chunk_111_root_2).1
  · exact (chi110_chunk_112_root_2).1
  · exact (chi110_chunk_113_root_2).1
  · exact (chi110_chunk_114_root_2).1
  · exact (chi110_chunk_115_root_2).1
  · exact (chi110_chunk_116_root_2).1
  · exact (chi110_chunk_117_root_2).1
  · exact (chi110_chunk_118_root_2).1
  · exact (chi110_chunk_119_root_2).1
  · exact (chi110_chunk_120_root_2).1
  · exact (chi110_chunk_121_root_2).1
  · exact (chi110_chunk_122_root_2).1
  · exact (chi110_chunk_123_root_2).1
  · exact (chi110_chunk_124_root_2).1
  · exact (chi110_chunk_125_root_2).1
  · exact (chi110_chunk_126_root_2).1
  · exact (chi110_chunk_127_root_2).1
  · exact (chi110_chunk_128_root_2).1
  · exact (chi110_chunk_129_root_2).1
  · exact (chi110_chunk_130_root_2).1
  · exact (chi110_chunk_131_root_2).1
  · exact (chi110_chunk_132_root_2).1
  · exact (chi110_chunk_133_root_2).1
  · exact (chi110_chunk_134_root_2).1
  · exact (chi110_chunk_135_root_2).1
  · exact (chi110_chunk_136_root_2).1
  · exact (chi110_chunk_137_root_2).1
  · exact (chi110_chunk_138_root_2).1
  · exact (chi110_chunk_139_root_2).1
  · exact (chi110_chunk_140_root_2).1
  · exact (chi110_chunk_141_root_2).1
  · exact (chi110_chunk_142_root_2).1
  · exact (chi110_chunk_143_root_2).1
  · exact (chi110_chunk_144_root_2).1
  · exact (chi110_chunk_145_root_2).1
  · exact (chi110_chunk_146_root_2).1
  · exact (chi110_chunk_147_root_2).1
  · exact (chi110_chunk_148_root_2).1
  · exact (chi110_chunk_149_root_2).1
  · exact (chi110_chunk_150_root_2).1
  · exact (chi110_chunk_151_root_2).1
  · exact (chi110_chunk_152_root_2).1
  · exact (chi110_chunk_153_root_2).1
  · exact (chi110_chunk_154_root_2).1
  · exact (chi110_chunk_155_root_2).1
  · exact (chi110_chunk_156_root_2).1
  · exact (chi110_chunk_157_root_2).1
  · exact hfalse.elim

theorem chi110_endpoint_2 : ∀ p ∈ chi110_data,
    0 < intFactorNumerator p.1 p.2 root2Lower * intFactorNumerator p.1 p.2 root2Upper := by
  rw [chi110_data]
  exact List.forall_mem_flatten.mpr (chi110_chunks_endpoint_2)

/-- Sum the 158 independently decided chunk counts, without deciding the
40,000-factor flattened list in one proof. -/
theorem chi110_count_2 :
    chi110_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) =
      37860 := by
  simp only [chi110_data, List.countP_flatten, chi110_chunks,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    (chi110_chunk_000_root_2).2,
    (chi110_chunk_001_root_2).2,
    (chi110_chunk_002_root_2).2,
    (chi110_chunk_003_root_2).2,
    (chi110_chunk_004_root_2).2,
    (chi110_chunk_005_root_2).2,
    (chi110_chunk_006_root_2).2,
    (chi110_chunk_007_root_2).2,
    (chi110_chunk_008_root_2).2,
    (chi110_chunk_009_root_2).2,
    (chi110_chunk_010_root_2).2,
    (chi110_chunk_011_root_2).2,
    (chi110_chunk_012_root_2).2,
    (chi110_chunk_013_root_2).2,
    (chi110_chunk_014_root_2).2,
    (chi110_chunk_015_root_2).2,
    (chi110_chunk_016_root_2).2,
    (chi110_chunk_017_root_2).2,
    (chi110_chunk_018_root_2).2,
    (chi110_chunk_019_root_2).2,
    (chi110_chunk_020_root_2).2,
    (chi110_chunk_021_root_2).2,
    (chi110_chunk_022_root_2).2,
    (chi110_chunk_023_root_2).2,
    (chi110_chunk_024_root_2).2,
    (chi110_chunk_025_root_2).2,
    (chi110_chunk_026_root_2).2,
    (chi110_chunk_027_root_2).2,
    (chi110_chunk_028_root_2).2,
    (chi110_chunk_029_root_2).2,
    (chi110_chunk_030_root_2).2,
    (chi110_chunk_031_root_2).2,
    (chi110_chunk_032_root_2).2,
    (chi110_chunk_033_root_2).2,
    (chi110_chunk_034_root_2).2,
    (chi110_chunk_035_root_2).2,
    (chi110_chunk_036_root_2).2,
    (chi110_chunk_037_root_2).2,
    (chi110_chunk_038_root_2).2,
    (chi110_chunk_039_root_2).2,
    (chi110_chunk_040_root_2).2,
    (chi110_chunk_041_root_2).2,
    (chi110_chunk_042_root_2).2,
    (chi110_chunk_043_root_2).2,
    (chi110_chunk_044_root_2).2,
    (chi110_chunk_045_root_2).2,
    (chi110_chunk_046_root_2).2,
    (chi110_chunk_047_root_2).2,
    (chi110_chunk_048_root_2).2,
    (chi110_chunk_049_root_2).2,
    (chi110_chunk_050_root_2).2,
    (chi110_chunk_051_root_2).2,
    (chi110_chunk_052_root_2).2,
    (chi110_chunk_053_root_2).2,
    (chi110_chunk_054_root_2).2,
    (chi110_chunk_055_root_2).2,
    (chi110_chunk_056_root_2).2,
    (chi110_chunk_057_root_2).2,
    (chi110_chunk_058_root_2).2,
    (chi110_chunk_059_root_2).2,
    (chi110_chunk_060_root_2).2,
    (chi110_chunk_061_root_2).2,
    (chi110_chunk_062_root_2).2,
    (chi110_chunk_063_root_2).2,
    (chi110_chunk_064_root_2).2,
    (chi110_chunk_065_root_2).2,
    (chi110_chunk_066_root_2).2,
    (chi110_chunk_067_root_2).2,
    (chi110_chunk_068_root_2).2,
    (chi110_chunk_069_root_2).2,
    (chi110_chunk_070_root_2).2,
    (chi110_chunk_071_root_2).2,
    (chi110_chunk_072_root_2).2,
    (chi110_chunk_073_root_2).2,
    (chi110_chunk_074_root_2).2,
    (chi110_chunk_075_root_2).2,
    (chi110_chunk_076_root_2).2,
    (chi110_chunk_077_root_2).2,
    (chi110_chunk_078_root_2).2,
    (chi110_chunk_079_root_2).2,
    (chi110_chunk_080_root_2).2,
    (chi110_chunk_081_root_2).2,
    (chi110_chunk_082_root_2).2,
    (chi110_chunk_083_root_2).2,
    (chi110_chunk_084_root_2).2,
    (chi110_chunk_085_root_2).2,
    (chi110_chunk_086_root_2).2,
    (chi110_chunk_087_root_2).2,
    (chi110_chunk_088_root_2).2,
    (chi110_chunk_089_root_2).2,
    (chi110_chunk_090_root_2).2,
    (chi110_chunk_091_root_2).2,
    (chi110_chunk_092_root_2).2,
    (chi110_chunk_093_root_2).2,
    (chi110_chunk_094_root_2).2,
    (chi110_chunk_095_root_2).2,
    (chi110_chunk_096_root_2).2,
    (chi110_chunk_097_root_2).2,
    (chi110_chunk_098_root_2).2,
    (chi110_chunk_099_root_2).2,
    (chi110_chunk_100_root_2).2,
    (chi110_chunk_101_root_2).2,
    (chi110_chunk_102_root_2).2,
    (chi110_chunk_103_root_2).2,
    (chi110_chunk_104_root_2).2,
    (chi110_chunk_105_root_2).2,
    (chi110_chunk_106_root_2).2,
    (chi110_chunk_107_root_2).2,
    (chi110_chunk_108_root_2).2,
    (chi110_chunk_109_root_2).2,
    (chi110_chunk_110_root_2).2,
    (chi110_chunk_111_root_2).2,
    (chi110_chunk_112_root_2).2,
    (chi110_chunk_113_root_2).2,
    (chi110_chunk_114_root_2).2,
    (chi110_chunk_115_root_2).2,
    (chi110_chunk_116_root_2).2,
    (chi110_chunk_117_root_2).2,
    (chi110_chunk_118_root_2).2,
    (chi110_chunk_119_root_2).2,
    (chi110_chunk_120_root_2).2,
    (chi110_chunk_121_root_2).2,
    (chi110_chunk_122_root_2).2,
    (chi110_chunk_123_root_2).2,
    (chi110_chunk_124_root_2).2,
    (chi110_chunk_125_root_2).2,
    (chi110_chunk_126_root_2).2,
    (chi110_chunk_127_root_2).2,
    (chi110_chunk_128_root_2).2,
    (chi110_chunk_129_root_2).2,
    (chi110_chunk_130_root_2).2,
    (chi110_chunk_131_root_2).2,
    (chi110_chunk_132_root_2).2,
    (chi110_chunk_133_root_2).2,
    (chi110_chunk_134_root_2).2,
    (chi110_chunk_135_root_2).2,
    (chi110_chunk_136_root_2).2,
    (chi110_chunk_137_root_2).2,
    (chi110_chunk_138_root_2).2,
    (chi110_chunk_139_root_2).2,
    (chi110_chunk_140_root_2).2,
    (chi110_chunk_141_root_2).2,
    (chi110_chunk_142_root_2).2,
    (chi110_chunk_143_root_2).2,
    (chi110_chunk_144_root_2).2,
    (chi110_chunk_145_root_2).2,
    (chi110_chunk_146_root_2).2,
    (chi110_chunk_147_root_2).2,
    (chi110_chunk_148_root_2).2,
    (chi110_chunk_149_root_2).2,
    (chi110_chunk_150_root_2).2,
    (chi110_chunk_151_root_2).2,
    (chi110_chunk_152_root_2).2,
    (chi110_chunk_153_root_2).2,
    (chi110_chunk_154_root_2).2,
    (chi110_chunk_155_root_2).2,
    (chi110_chunk_156_root_2).2,
    (chi110_chunk_157_root_2).2]
  norm_num

theorem chi110_even_2 :
    Even (chi110_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0))) := by
  rw [chi110_count_2]
  decide

/-- Lift the bounded certificates through the outer list of chunks. -/
theorem chi110_chunks_endpoint_3 : ∀ chunk ∈ chi110_chunks, ∀ p ∈ chunk,
    0 < intFactorNumerator p.1 p.2 root3Lower * intFactorNumerator p.1 p.2 root3Upper := by
  intro chunk hchunk
  simp only [chi110_chunks, List.mem_cons, List.mem_nil_iff] at hchunk
  rcases hchunk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfalse

  · exact (chi110_chunk_000_root_3).1
  · exact (chi110_chunk_001_root_3).1
  · exact (chi110_chunk_002_root_3).1
  · exact (chi110_chunk_003_root_3).1
  · exact (chi110_chunk_004_root_3).1
  · exact (chi110_chunk_005_root_3).1
  · exact (chi110_chunk_006_root_3).1
  · exact (chi110_chunk_007_root_3).1
  · exact (chi110_chunk_008_root_3).1
  · exact (chi110_chunk_009_root_3).1
  · exact (chi110_chunk_010_root_3).1
  · exact (chi110_chunk_011_root_3).1
  · exact (chi110_chunk_012_root_3).1
  · exact (chi110_chunk_013_root_3).1
  · exact (chi110_chunk_014_root_3).1
  · exact (chi110_chunk_015_root_3).1
  · exact (chi110_chunk_016_root_3).1
  · exact (chi110_chunk_017_root_3).1
  · exact (chi110_chunk_018_root_3).1
  · exact (chi110_chunk_019_root_3).1
  · exact (chi110_chunk_020_root_3).1
  · exact (chi110_chunk_021_root_3).1
  · exact (chi110_chunk_022_root_3).1
  · exact (chi110_chunk_023_root_3).1
  · exact (chi110_chunk_024_root_3).1
  · exact (chi110_chunk_025_root_3).1
  · exact (chi110_chunk_026_root_3).1
  · exact (chi110_chunk_027_root_3).1
  · exact (chi110_chunk_028_root_3).1
  · exact (chi110_chunk_029_root_3).1
  · exact (chi110_chunk_030_root_3).1
  · exact (chi110_chunk_031_root_3).1
  · exact (chi110_chunk_032_root_3).1
  · exact (chi110_chunk_033_root_3).1
  · exact (chi110_chunk_034_root_3).1
  · exact (chi110_chunk_035_root_3).1
  · exact (chi110_chunk_036_root_3).1
  · exact (chi110_chunk_037_root_3).1
  · exact (chi110_chunk_038_root_3).1
  · exact (chi110_chunk_039_root_3).1
  · exact (chi110_chunk_040_root_3).1
  · exact (chi110_chunk_041_root_3).1
  · exact (chi110_chunk_042_root_3).1
  · exact (chi110_chunk_043_root_3).1
  · exact (chi110_chunk_044_root_3).1
  · exact (chi110_chunk_045_root_3).1
  · exact (chi110_chunk_046_root_3).1
  · exact (chi110_chunk_047_root_3).1
  · exact (chi110_chunk_048_root_3).1
  · exact (chi110_chunk_049_root_3).1
  · exact (chi110_chunk_050_root_3).1
  · exact (chi110_chunk_051_root_3).1
  · exact (chi110_chunk_052_root_3).1
  · exact (chi110_chunk_053_root_3).1
  · exact (chi110_chunk_054_root_3).1
  · exact (chi110_chunk_055_root_3).1
  · exact (chi110_chunk_056_root_3).1
  · exact (chi110_chunk_057_root_3).1
  · exact (chi110_chunk_058_root_3).1
  · exact (chi110_chunk_059_root_3).1
  · exact (chi110_chunk_060_root_3).1
  · exact (chi110_chunk_061_root_3).1
  · exact (chi110_chunk_062_root_3).1
  · exact (chi110_chunk_063_root_3).1
  · exact (chi110_chunk_064_root_3).1
  · exact (chi110_chunk_065_root_3).1
  · exact (chi110_chunk_066_root_3).1
  · exact (chi110_chunk_067_root_3).1
  · exact (chi110_chunk_068_root_3).1
  · exact (chi110_chunk_069_root_3).1
  · exact (chi110_chunk_070_root_3).1
  · exact (chi110_chunk_071_root_3).1
  · exact (chi110_chunk_072_root_3).1
  · exact (chi110_chunk_073_root_3).1
  · exact (chi110_chunk_074_root_3).1
  · exact (chi110_chunk_075_root_3).1
  · exact (chi110_chunk_076_root_3).1
  · exact (chi110_chunk_077_root_3).1
  · exact (chi110_chunk_078_root_3).1
  · exact (chi110_chunk_079_root_3).1
  · exact (chi110_chunk_080_root_3).1
  · exact (chi110_chunk_081_root_3).1
  · exact (chi110_chunk_082_root_3).1
  · exact (chi110_chunk_083_root_3).1
  · exact (chi110_chunk_084_root_3).1
  · exact (chi110_chunk_085_root_3).1
  · exact (chi110_chunk_086_root_3).1
  · exact (chi110_chunk_087_root_3).1
  · exact (chi110_chunk_088_root_3).1
  · exact (chi110_chunk_089_root_3).1
  · exact (chi110_chunk_090_root_3).1
  · exact (chi110_chunk_091_root_3).1
  · exact (chi110_chunk_092_root_3).1
  · exact (chi110_chunk_093_root_3).1
  · exact (chi110_chunk_094_root_3).1
  · exact (chi110_chunk_095_root_3).1
  · exact (chi110_chunk_096_root_3).1
  · exact (chi110_chunk_097_root_3).1
  · exact (chi110_chunk_098_root_3).1
  · exact (chi110_chunk_099_root_3).1
  · exact (chi110_chunk_100_root_3).1
  · exact (chi110_chunk_101_root_3).1
  · exact (chi110_chunk_102_root_3).1
  · exact (chi110_chunk_103_root_3).1
  · exact (chi110_chunk_104_root_3).1
  · exact (chi110_chunk_105_root_3).1
  · exact (chi110_chunk_106_root_3).1
  · exact (chi110_chunk_107_root_3).1
  · exact (chi110_chunk_108_root_3).1
  · exact (chi110_chunk_109_root_3).1
  · exact (chi110_chunk_110_root_3).1
  · exact (chi110_chunk_111_root_3).1
  · exact (chi110_chunk_112_root_3).1
  · exact (chi110_chunk_113_root_3).1
  · exact (chi110_chunk_114_root_3).1
  · exact (chi110_chunk_115_root_3).1
  · exact (chi110_chunk_116_root_3).1
  · exact (chi110_chunk_117_root_3).1
  · exact (chi110_chunk_118_root_3).1
  · exact (chi110_chunk_119_root_3).1
  · exact (chi110_chunk_120_root_3).1
  · exact (chi110_chunk_121_root_3).1
  · exact (chi110_chunk_122_root_3).1
  · exact (chi110_chunk_123_root_3).1
  · exact (chi110_chunk_124_root_3).1
  · exact (chi110_chunk_125_root_3).1
  · exact (chi110_chunk_126_root_3).1
  · exact (chi110_chunk_127_root_3).1
  · exact (chi110_chunk_128_root_3).1
  · exact (chi110_chunk_129_root_3).1
  · exact (chi110_chunk_130_root_3).1
  · exact (chi110_chunk_131_root_3).1
  · exact (chi110_chunk_132_root_3).1
  · exact (chi110_chunk_133_root_3).1
  · exact (chi110_chunk_134_root_3).1
  · exact (chi110_chunk_135_root_3).1
  · exact (chi110_chunk_136_root_3).1
  · exact (chi110_chunk_137_root_3).1
  · exact (chi110_chunk_138_root_3).1
  · exact (chi110_chunk_139_root_3).1
  · exact (chi110_chunk_140_root_3).1
  · exact (chi110_chunk_141_root_3).1
  · exact (chi110_chunk_142_root_3).1
  · exact (chi110_chunk_143_root_3).1
  · exact (chi110_chunk_144_root_3).1
  · exact (chi110_chunk_145_root_3).1
  · exact (chi110_chunk_146_root_3).1
  · exact (chi110_chunk_147_root_3).1
  · exact (chi110_chunk_148_root_3).1
  · exact (chi110_chunk_149_root_3).1
  · exact (chi110_chunk_150_root_3).1
  · exact (chi110_chunk_151_root_3).1
  · exact (chi110_chunk_152_root_3).1
  · exact (chi110_chunk_153_root_3).1
  · exact (chi110_chunk_154_root_3).1
  · exact (chi110_chunk_155_root_3).1
  · exact (chi110_chunk_156_root_3).1
  · exact (chi110_chunk_157_root_3).1
  · exact hfalse.elim

theorem chi110_endpoint_3 : ∀ p ∈ chi110_data,
    0 < intFactorNumerator p.1 p.2 root3Lower * intFactorNumerator p.1 p.2 root3Upper := by
  rw [chi110_data]
  exact List.forall_mem_flatten.mpr (chi110_chunks_endpoint_3)

/-- Sum the 158 independently decided chunk counts, without deciding the
40,000-factor flattened list in one proof. -/
theorem chi110_count_3 :
    chi110_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) =
      40292 := by
  simp only [chi110_data, List.countP_flatten, chi110_chunks,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    (chi110_chunk_000_root_3).2,
    (chi110_chunk_001_root_3).2,
    (chi110_chunk_002_root_3).2,
    (chi110_chunk_003_root_3).2,
    (chi110_chunk_004_root_3).2,
    (chi110_chunk_005_root_3).2,
    (chi110_chunk_006_root_3).2,
    (chi110_chunk_007_root_3).2,
    (chi110_chunk_008_root_3).2,
    (chi110_chunk_009_root_3).2,
    (chi110_chunk_010_root_3).2,
    (chi110_chunk_011_root_3).2,
    (chi110_chunk_012_root_3).2,
    (chi110_chunk_013_root_3).2,
    (chi110_chunk_014_root_3).2,
    (chi110_chunk_015_root_3).2,
    (chi110_chunk_016_root_3).2,
    (chi110_chunk_017_root_3).2,
    (chi110_chunk_018_root_3).2,
    (chi110_chunk_019_root_3).2,
    (chi110_chunk_020_root_3).2,
    (chi110_chunk_021_root_3).2,
    (chi110_chunk_022_root_3).2,
    (chi110_chunk_023_root_3).2,
    (chi110_chunk_024_root_3).2,
    (chi110_chunk_025_root_3).2,
    (chi110_chunk_026_root_3).2,
    (chi110_chunk_027_root_3).2,
    (chi110_chunk_028_root_3).2,
    (chi110_chunk_029_root_3).2,
    (chi110_chunk_030_root_3).2,
    (chi110_chunk_031_root_3).2,
    (chi110_chunk_032_root_3).2,
    (chi110_chunk_033_root_3).2,
    (chi110_chunk_034_root_3).2,
    (chi110_chunk_035_root_3).2,
    (chi110_chunk_036_root_3).2,
    (chi110_chunk_037_root_3).2,
    (chi110_chunk_038_root_3).2,
    (chi110_chunk_039_root_3).2,
    (chi110_chunk_040_root_3).2,
    (chi110_chunk_041_root_3).2,
    (chi110_chunk_042_root_3).2,
    (chi110_chunk_043_root_3).2,
    (chi110_chunk_044_root_3).2,
    (chi110_chunk_045_root_3).2,
    (chi110_chunk_046_root_3).2,
    (chi110_chunk_047_root_3).2,
    (chi110_chunk_048_root_3).2,
    (chi110_chunk_049_root_3).2,
    (chi110_chunk_050_root_3).2,
    (chi110_chunk_051_root_3).2,
    (chi110_chunk_052_root_3).2,
    (chi110_chunk_053_root_3).2,
    (chi110_chunk_054_root_3).2,
    (chi110_chunk_055_root_3).2,
    (chi110_chunk_056_root_3).2,
    (chi110_chunk_057_root_3).2,
    (chi110_chunk_058_root_3).2,
    (chi110_chunk_059_root_3).2,
    (chi110_chunk_060_root_3).2,
    (chi110_chunk_061_root_3).2,
    (chi110_chunk_062_root_3).2,
    (chi110_chunk_063_root_3).2,
    (chi110_chunk_064_root_3).2,
    (chi110_chunk_065_root_3).2,
    (chi110_chunk_066_root_3).2,
    (chi110_chunk_067_root_3).2,
    (chi110_chunk_068_root_3).2,
    (chi110_chunk_069_root_3).2,
    (chi110_chunk_070_root_3).2,
    (chi110_chunk_071_root_3).2,
    (chi110_chunk_072_root_3).2,
    (chi110_chunk_073_root_3).2,
    (chi110_chunk_074_root_3).2,
    (chi110_chunk_075_root_3).2,
    (chi110_chunk_076_root_3).2,
    (chi110_chunk_077_root_3).2,
    (chi110_chunk_078_root_3).2,
    (chi110_chunk_079_root_3).2,
    (chi110_chunk_080_root_3).2,
    (chi110_chunk_081_root_3).2,
    (chi110_chunk_082_root_3).2,
    (chi110_chunk_083_root_3).2,
    (chi110_chunk_084_root_3).2,
    (chi110_chunk_085_root_3).2,
    (chi110_chunk_086_root_3).2,
    (chi110_chunk_087_root_3).2,
    (chi110_chunk_088_root_3).2,
    (chi110_chunk_089_root_3).2,
    (chi110_chunk_090_root_3).2,
    (chi110_chunk_091_root_3).2,
    (chi110_chunk_092_root_3).2,
    (chi110_chunk_093_root_3).2,
    (chi110_chunk_094_root_3).2,
    (chi110_chunk_095_root_3).2,
    (chi110_chunk_096_root_3).2,
    (chi110_chunk_097_root_3).2,
    (chi110_chunk_098_root_3).2,
    (chi110_chunk_099_root_3).2,
    (chi110_chunk_100_root_3).2,
    (chi110_chunk_101_root_3).2,
    (chi110_chunk_102_root_3).2,
    (chi110_chunk_103_root_3).2,
    (chi110_chunk_104_root_3).2,
    (chi110_chunk_105_root_3).2,
    (chi110_chunk_106_root_3).2,
    (chi110_chunk_107_root_3).2,
    (chi110_chunk_108_root_3).2,
    (chi110_chunk_109_root_3).2,
    (chi110_chunk_110_root_3).2,
    (chi110_chunk_111_root_3).2,
    (chi110_chunk_112_root_3).2,
    (chi110_chunk_113_root_3).2,
    (chi110_chunk_114_root_3).2,
    (chi110_chunk_115_root_3).2,
    (chi110_chunk_116_root_3).2,
    (chi110_chunk_117_root_3).2,
    (chi110_chunk_118_root_3).2,
    (chi110_chunk_119_root_3).2,
    (chi110_chunk_120_root_3).2,
    (chi110_chunk_121_root_3).2,
    (chi110_chunk_122_root_3).2,
    (chi110_chunk_123_root_3).2,
    (chi110_chunk_124_root_3).2,
    (chi110_chunk_125_root_3).2,
    (chi110_chunk_126_root_3).2,
    (chi110_chunk_127_root_3).2,
    (chi110_chunk_128_root_3).2,
    (chi110_chunk_129_root_3).2,
    (chi110_chunk_130_root_3).2,
    (chi110_chunk_131_root_3).2,
    (chi110_chunk_132_root_3).2,
    (chi110_chunk_133_root_3).2,
    (chi110_chunk_134_root_3).2,
    (chi110_chunk_135_root_3).2,
    (chi110_chunk_136_root_3).2,
    (chi110_chunk_137_root_3).2,
    (chi110_chunk_138_root_3).2,
    (chi110_chunk_139_root_3).2,
    (chi110_chunk_140_root_3).2,
    (chi110_chunk_141_root_3).2,
    (chi110_chunk_142_root_3).2,
    (chi110_chunk_143_root_3).2,
    (chi110_chunk_144_root_3).2,
    (chi110_chunk_145_root_3).2,
    (chi110_chunk_146_root_3).2,
    (chi110_chunk_147_root_3).2,
    (chi110_chunk_148_root_3).2,
    (chi110_chunk_149_root_3).2,
    (chi110_chunk_150_root_3).2,
    (chi110_chunk_151_root_3).2,
    (chi110_chunk_152_root_3).2,
    (chi110_chunk_153_root_3).2,
    (chi110_chunk_154_root_3).2,
    (chi110_chunk_155_root_3).2,
    (chi110_chunk_156_root_3).2,
    (chi110_chunk_157_root_3).2]
  norm_num

theorem chi110_even_3 :
    Even (chi110_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0))) := by
  rw [chi110_count_3]
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_000_root_1 :
    (∀ p ∈ chi101_chunk_000, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_000.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_000_root_2 :
    (∀ p ∈ chi101_chunk_000, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_000.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_000_root_3 :
    (∀ p ∈ chi101_chunk_000, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_000.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_001_root_1 :
    (∀ p ∈ chi101_chunk_001, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_001.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_001_root_2 :
    (∀ p ∈ chi101_chunk_001, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_001.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_001_root_3 :
    (∀ p ∈ chi101_chunk_001, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_001.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_002_root_1 :
    (∀ p ∈ chi101_chunk_002, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_002.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_002_root_2 :
    (∀ p ∈ chi101_chunk_002, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_002.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_002_root_3 :
    (∀ p ∈ chi101_chunk_002, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_002.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_003_root_1 :
    (∀ p ∈ chi101_chunk_003, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_003.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_003_root_2 :
    (∀ p ∈ chi101_chunk_003, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_003.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_003_root_3 :
    (∀ p ∈ chi101_chunk_003, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_003.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_004_root_1 :
    (∀ p ∈ chi101_chunk_004, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_004.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_004_root_2 :
    (∀ p ∈ chi101_chunk_004, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_004.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_004_root_3 :
    (∀ p ∈ chi101_chunk_004, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_004.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_005_root_1 :
    (∀ p ∈ chi101_chunk_005, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_005.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_005_root_2 :
    (∀ p ∈ chi101_chunk_005, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_005.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_005_root_3 :
    (∀ p ∈ chi101_chunk_005, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_005.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_006_root_1 :
    (∀ p ∈ chi101_chunk_006, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_006.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 193 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_006_root_2 :
    (∀ p ∈ chi101_chunk_006, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_006.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_006_root_3 :
    (∀ p ∈ chi101_chunk_006, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_006.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_007_root_1 :
    (∀ p ∈ chi101_chunk_007, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_007.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 157 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_007_root_2 :
    (∀ p ∈ chi101_chunk_007, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_007.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_007_root_3 :
    (∀ p ∈ chi101_chunk_007, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_007.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_008_root_1 :
    (∀ p ∈ chi101_chunk_008, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_008.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 157 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_008_root_2 :
    (∀ p ∈ chi101_chunk_008, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_008.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_008_root_3 :
    (∀ p ∈ chi101_chunk_008, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_008.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_009_root_1 :
    (∀ p ∈ chi101_chunk_009, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_009.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 175 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_009_root_2 :
    (∀ p ∈ chi101_chunk_009, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_009.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_009_root_3 :
    (∀ p ∈ chi101_chunk_009, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_009.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_010_root_1 :
    (∀ p ∈ chi101_chunk_010, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_010.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 179 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_010_root_2 :
    (∀ p ∈ chi101_chunk_010, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_010.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_010_root_3 :
    (∀ p ∈ chi101_chunk_010, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_010.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_011_root_1 :
    (∀ p ∈ chi101_chunk_011, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_011.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 175 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_011_root_2 :
    (∀ p ∈ chi101_chunk_011, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_011.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_011_root_3 :
    (∀ p ∈ chi101_chunk_011, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_011.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_012_root_1 :
    (∀ p ∈ chi101_chunk_012, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_012.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 169 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_012_root_2 :
    (∀ p ∈ chi101_chunk_012, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_012.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_012_root_3 :
    (∀ p ∈ chi101_chunk_012, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_012.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_013_root_1 :
    (∀ p ∈ chi101_chunk_013, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_013.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 191 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_013_root_2 :
    (∀ p ∈ chi101_chunk_013, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_013.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_013_root_3 :
    (∀ p ∈ chi101_chunk_013, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_013.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_014_root_1 :
    (∀ p ∈ chi101_chunk_014, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_014.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 179 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_014_root_2 :
    (∀ p ∈ chi101_chunk_014, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_014.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_014_root_3 :
    (∀ p ∈ chi101_chunk_014, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_014.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_015_root_1 :
    (∀ p ∈ chi101_chunk_015, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_015.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 180 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_015_root_2 :
    (∀ p ∈ chi101_chunk_015, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_015.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_015_root_3 :
    (∀ p ∈ chi101_chunk_015, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_015.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_016_root_1 :
    (∀ p ∈ chi101_chunk_016, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_016.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 195 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_016_root_2 :
    (∀ p ∈ chi101_chunk_016, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_016.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_016_root_3 :
    (∀ p ∈ chi101_chunk_016, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_016.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_017_root_1 :
    (∀ p ∈ chi101_chunk_017, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_017.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 180 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_017_root_2 :
    (∀ p ∈ chi101_chunk_017, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_017.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_017_root_3 :
    (∀ p ∈ chi101_chunk_017, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_017.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_018_root_1 :
    (∀ p ∈ chi101_chunk_018, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_018.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 187 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_018_root_2 :
    (∀ p ∈ chi101_chunk_018, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_018.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_018_root_3 :
    (∀ p ∈ chi101_chunk_018, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_018.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_019_root_1 :
    (∀ p ∈ chi101_chunk_019, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_019.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 192 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_019_root_2 :
    (∀ p ∈ chi101_chunk_019, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_019.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_019_root_3 :
    (∀ p ∈ chi101_chunk_019, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_019.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_020_root_1 :
    (∀ p ∈ chi101_chunk_020, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_020.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 195 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_020_root_2 :
    (∀ p ∈ chi101_chunk_020, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_020.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_020_root_3 :
    (∀ p ∈ chi101_chunk_020, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_020.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_021_root_1 :
    (∀ p ∈ chi101_chunk_021, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_021.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 203 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_021_root_2 :
    (∀ p ∈ chi101_chunk_021, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_021.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_021_root_3 :
    (∀ p ∈ chi101_chunk_021, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_021.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_022_root_1 :
    (∀ p ∈ chi101_chunk_022, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_022.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 198 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_022_root_2 :
    (∀ p ∈ chi101_chunk_022, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_022.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_022_root_3 :
    (∀ p ∈ chi101_chunk_022, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_022.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_023_root_1 :
    (∀ p ∈ chi101_chunk_023, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_023.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 203 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_023_root_2 :
    (∀ p ∈ chi101_chunk_023, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_023.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_023_root_3 :
    (∀ p ∈ chi101_chunk_023, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_023.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_024_root_1 :
    (∀ p ∈ chi101_chunk_024, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_024.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 208 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_024_root_2 :
    (∀ p ∈ chi101_chunk_024, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_024.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_024_root_3 :
    (∀ p ∈ chi101_chunk_024, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_024.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_025_root_1 :
    (∀ p ∈ chi101_chunk_025, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_025.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 140 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_025_root_2 :
    (∀ p ∈ chi101_chunk_025, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_025.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_025_root_3 :
    (∀ p ∈ chi101_chunk_025, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_025.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_026_root_1 :
    (∀ p ∈ chi101_chunk_026, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_026.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 138 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_026_root_2 :
    (∀ p ∈ chi101_chunk_026, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_026.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_026_root_3 :
    (∀ p ∈ chi101_chunk_026, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_026.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_027_root_1 :
    (∀ p ∈ chi101_chunk_027, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_027.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 131 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_027_root_2 :
    (∀ p ∈ chi101_chunk_027, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_027.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_027_root_3 :
    (∀ p ∈ chi101_chunk_027, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_027.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_028_root_1 :
    (∀ p ∈ chi101_chunk_028, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_028.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 132 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_028_root_2 :
    (∀ p ∈ chi101_chunk_028, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_028.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_028_root_3 :
    (∀ p ∈ chi101_chunk_028, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_028.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_029_root_1 :
    (∀ p ∈ chi101_chunk_029, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_029.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 137 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_029_root_2 :
    (∀ p ∈ chi101_chunk_029, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_029.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_029_root_3 :
    (∀ p ∈ chi101_chunk_029, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_029.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_030_root_1 :
    (∀ p ∈ chi101_chunk_030, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_030.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 148 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_030_root_2 :
    (∀ p ∈ chi101_chunk_030, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_030.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_030_root_3 :
    (∀ p ∈ chi101_chunk_030, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_030.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_031_root_1 :
    (∀ p ∈ chi101_chunk_031, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_031.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 150 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_031_root_2 :
    (∀ p ∈ chi101_chunk_031, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_031.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_031_root_3 :
    (∀ p ∈ chi101_chunk_031, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_031.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_032_root_1 :
    (∀ p ∈ chi101_chunk_032, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_032.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 151 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_032_root_2 :
    (∀ p ∈ chi101_chunk_032, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_032.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_032_root_3 :
    (∀ p ∈ chi101_chunk_032, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_032.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_033_root_1 :
    (∀ p ∈ chi101_chunk_033, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_033.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 170 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_033_root_2 :
    (∀ p ∈ chi101_chunk_033, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_033.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_033_root_3 :
    (∀ p ∈ chi101_chunk_033, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_033.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_034_root_1 :
    (∀ p ∈ chi101_chunk_034, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_034.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 156 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_034_root_2 :
    (∀ p ∈ chi101_chunk_034, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_034.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_034_root_3 :
    (∀ p ∈ chi101_chunk_034, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_034.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_035_root_1 :
    (∀ p ∈ chi101_chunk_035, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_035.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 155 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_035_root_2 :
    (∀ p ∈ chi101_chunk_035, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_035.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_035_root_3 :
    (∀ p ∈ chi101_chunk_035, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_035.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_036_root_1 :
    (∀ p ∈ chi101_chunk_036, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_036.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 156 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_036_root_2 :
    (∀ p ∈ chi101_chunk_036, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_036.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_036_root_3 :
    (∀ p ∈ chi101_chunk_036, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_036.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_037_root_1 :
    (∀ p ∈ chi101_chunk_037, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_037.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 152 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_037_root_2 :
    (∀ p ∈ chi101_chunk_037, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_037.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_037_root_3 :
    (∀ p ∈ chi101_chunk_037, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_037.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_038_root_1 :
    (∀ p ∈ chi101_chunk_038, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_038.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 163 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_038_root_2 :
    (∀ p ∈ chi101_chunk_038, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_038.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_038_root_3 :
    (∀ p ∈ chi101_chunk_038, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_038.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_039_root_1 :
    (∀ p ∈ chi101_chunk_039, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_039.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 167 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_039_root_2 :
    (∀ p ∈ chi101_chunk_039, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_039.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_039_root_3 :
    (∀ p ∈ chi101_chunk_039, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_039.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_040_root_1 :
    (∀ p ∈ chi101_chunk_040, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_040.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 165 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_040_root_2 :
    (∀ p ∈ chi101_chunk_040, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_040.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_040_root_3 :
    (∀ p ∈ chi101_chunk_040, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_040.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_041_root_1 :
    (∀ p ∈ chi101_chunk_041, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_041.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 162 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_041_root_2 :
    (∀ p ∈ chi101_chunk_041, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_041.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_041_root_3 :
    (∀ p ∈ chi101_chunk_041, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_041.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_042_root_1 :
    (∀ p ∈ chi101_chunk_042, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_042.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 176 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_042_root_2 :
    (∀ p ∈ chi101_chunk_042, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_042.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_042_root_3 :
    (∀ p ∈ chi101_chunk_042, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_042.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_043_root_1 :
    (∀ p ∈ chi101_chunk_043, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_043.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 170 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_043_root_2 :
    (∀ p ∈ chi101_chunk_043, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_043.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_043_root_3 :
    (∀ p ∈ chi101_chunk_043, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_043.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_044_root_1 :
    (∀ p ∈ chi101_chunk_044, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_044.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 160 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_044_root_2 :
    (∀ p ∈ chi101_chunk_044, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_044.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_044_root_3 :
    (∀ p ∈ chi101_chunk_044, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_044.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_045_root_1 :
    (∀ p ∈ chi101_chunk_045, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_045.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 111 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_045_root_2 :
    (∀ p ∈ chi101_chunk_045, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_045.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_045_root_3 :
    (∀ p ∈ chi101_chunk_045, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_045.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_046_root_1 :
    (∀ p ∈ chi101_chunk_046, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_046.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 119 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_046_root_2 :
    (∀ p ∈ chi101_chunk_046, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_046.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_046_root_3 :
    (∀ p ∈ chi101_chunk_046, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_046.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_047_root_1 :
    (∀ p ∈ chi101_chunk_047, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_047.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 128 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_047_root_2 :
    (∀ p ∈ chi101_chunk_047, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_047.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_047_root_3 :
    (∀ p ∈ chi101_chunk_047, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_047.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_048_root_1 :
    (∀ p ∈ chi101_chunk_048, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_048.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 146 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_048_root_2 :
    (∀ p ∈ chi101_chunk_048, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_048.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_048_root_3 :
    (∀ p ∈ chi101_chunk_048, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_048.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_049_root_1 :
    (∀ p ∈ chi101_chunk_049, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_049.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 132 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_049_root_2 :
    (∀ p ∈ chi101_chunk_049, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_049.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_049_root_3 :
    (∀ p ∈ chi101_chunk_049, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_049.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_050_root_1 :
    (∀ p ∈ chi101_chunk_050, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_050.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 133 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_050_root_2 :
    (∀ p ∈ chi101_chunk_050, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_050.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_050_root_3 :
    (∀ p ∈ chi101_chunk_050, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_050.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_051_root_1 :
    (∀ p ∈ chi101_chunk_051, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_051.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 131 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_051_root_2 :
    (∀ p ∈ chi101_chunk_051, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_051.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_051_root_3 :
    (∀ p ∈ chi101_chunk_051, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_051.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_052_root_1 :
    (∀ p ∈ chi101_chunk_052, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_052.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 132 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_052_root_2 :
    (∀ p ∈ chi101_chunk_052, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_052.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_052_root_3 :
    (∀ p ∈ chi101_chunk_052, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_052.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_053_root_1 :
    (∀ p ∈ chi101_chunk_053, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_053.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 139 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_053_root_2 :
    (∀ p ∈ chi101_chunk_053, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_053.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_053_root_3 :
    (∀ p ∈ chi101_chunk_053, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_053.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_054_root_1 :
    (∀ p ∈ chi101_chunk_054, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_054.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 147 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_054_root_2 :
    (∀ p ∈ chi101_chunk_054, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_054.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_054_root_3 :
    (∀ p ∈ chi101_chunk_054, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_054.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_055_root_1 :
    (∀ p ∈ chi101_chunk_055, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_055.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 152 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_055_root_2 :
    (∀ p ∈ chi101_chunk_055, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_055.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_055_root_3 :
    (∀ p ∈ chi101_chunk_055, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_055.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_056_root_1 :
    (∀ p ∈ chi101_chunk_056, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_056.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 145 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_056_root_2 :
    (∀ p ∈ chi101_chunk_056, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_056.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_056_root_3 :
    (∀ p ∈ chi101_chunk_056, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_056.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_057_root_1 :
    (∀ p ∈ chi101_chunk_057, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_057.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 150 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_057_root_2 :
    (∀ p ∈ chi101_chunk_057, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_057.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_057_root_3 :
    (∀ p ∈ chi101_chunk_057, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_057.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_058_root_1 :
    (∀ p ∈ chi101_chunk_058, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_058.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 159 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_058_root_2 :
    (∀ p ∈ chi101_chunk_058, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_058.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_058_root_3 :
    (∀ p ∈ chi101_chunk_058, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_058.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_059_root_1 :
    (∀ p ∈ chi101_chunk_059, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_059.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 156 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_059_root_2 :
    (∀ p ∈ chi101_chunk_059, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_059.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_059_root_3 :
    (∀ p ∈ chi101_chunk_059, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_059.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_060_root_1 :
    (∀ p ∈ chi101_chunk_060, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_060.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 153 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_060_root_2 :
    (∀ p ∈ chi101_chunk_060, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_060.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_060_root_3 :
    (∀ p ∈ chi101_chunk_060, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_060.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_061_root_1 :
    (∀ p ∈ chi101_chunk_061, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_061.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 152 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_061_root_2 :
    (∀ p ∈ chi101_chunk_061, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_061.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_061_root_3 :
    (∀ p ∈ chi101_chunk_061, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_061.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_062_root_1 :
    (∀ p ∈ chi101_chunk_062, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_062.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 157 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_062_root_2 :
    (∀ p ∈ chi101_chunk_062, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_062.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_062_root_3 :
    (∀ p ∈ chi101_chunk_062, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_062.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_063_root_1 :
    (∀ p ∈ chi101_chunk_063, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_063.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 152 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_063_root_2 :
    (∀ p ∈ chi101_chunk_063, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_063.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_063_root_3 :
    (∀ p ∈ chi101_chunk_063, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_063.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_064_root_1 :
    (∀ p ∈ chi101_chunk_064, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_064.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 164 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_064_root_2 :
    (∀ p ∈ chi101_chunk_064, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_064.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_064_root_3 :
    (∀ p ∈ chi101_chunk_064, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_064.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_065_root_1 :
    (∀ p ∈ chi101_chunk_065, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_065.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 182 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_065_root_2 :
    (∀ p ∈ chi101_chunk_065, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_065.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_065_root_3 :
    (∀ p ∈ chi101_chunk_065, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_065.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_066_root_1 :
    (∀ p ∈ chi101_chunk_066, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_066.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 121 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_066_root_2 :
    (∀ p ∈ chi101_chunk_066, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_066.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_066_root_3 :
    (∀ p ∈ chi101_chunk_066, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_066.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_067_root_1 :
    (∀ p ∈ chi101_chunk_067, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_067.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 77 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_067_root_2 :
    (∀ p ∈ chi101_chunk_067, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_067.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_067_root_3 :
    (∀ p ∈ chi101_chunk_067, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_067.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_068_root_1 :
    (∀ p ∈ chi101_chunk_068, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_068.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 98 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_068_root_2 :
    (∀ p ∈ chi101_chunk_068, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_068.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_068_root_3 :
    (∀ p ∈ chi101_chunk_068, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_068.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_069_root_1 :
    (∀ p ∈ chi101_chunk_069, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_069.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 95 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_069_root_2 :
    (∀ p ∈ chi101_chunk_069, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_069.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_069_root_3 :
    (∀ p ∈ chi101_chunk_069, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_069.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_070_root_1 :
    (∀ p ∈ chi101_chunk_070, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_070.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 97 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_070_root_2 :
    (∀ p ∈ chi101_chunk_070, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_070.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_070_root_3 :
    (∀ p ∈ chi101_chunk_070, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_070.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_071_root_1 :
    (∀ p ∈ chi101_chunk_071, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_071.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 107 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_071_root_2 :
    (∀ p ∈ chi101_chunk_071, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_071.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_071_root_3 :
    (∀ p ∈ chi101_chunk_071, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_071.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_072_root_1 :
    (∀ p ∈ chi101_chunk_072, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_072.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 106 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_072_root_2 :
    (∀ p ∈ chi101_chunk_072, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_072.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_072_root_3 :
    (∀ p ∈ chi101_chunk_072, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_072.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_073_root_1 :
    (∀ p ∈ chi101_chunk_073, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_073.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 102 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_073_root_2 :
    (∀ p ∈ chi101_chunk_073, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_073.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_073_root_3 :
    (∀ p ∈ chi101_chunk_073, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_073.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_074_root_1 :
    (∀ p ∈ chi101_chunk_074, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_074.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 96 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_074_root_2 :
    (∀ p ∈ chi101_chunk_074, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_074.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_074_root_3 :
    (∀ p ∈ chi101_chunk_074, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_074.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_075_root_1 :
    (∀ p ∈ chi101_chunk_075, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_075.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 92 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_075_root_2 :
    (∀ p ∈ chi101_chunk_075, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_075.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_075_root_3 :
    (∀ p ∈ chi101_chunk_075, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_075.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_076_root_1 :
    (∀ p ∈ chi101_chunk_076, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_076.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 106 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_076_root_2 :
    (∀ p ∈ chi101_chunk_076, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_076.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_076_root_3 :
    (∀ p ∈ chi101_chunk_076, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_076.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_077_root_1 :
    (∀ p ∈ chi101_chunk_077, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_077.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 123 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_077_root_2 :
    (∀ p ∈ chi101_chunk_077, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_077.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_077_root_3 :
    (∀ p ∈ chi101_chunk_077, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_077.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_078_root_1 :
    (∀ p ∈ chi101_chunk_078, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_078.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 125 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_078_root_2 :
    (∀ p ∈ chi101_chunk_078, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_078.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_078_root_3 :
    (∀ p ∈ chi101_chunk_078, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_078.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_079_root_1 :
    (∀ p ∈ chi101_chunk_079, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_079.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 118 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_079_root_2 :
    (∀ p ∈ chi101_chunk_079, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_079.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_079_root_3 :
    (∀ p ∈ chi101_chunk_079, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_079.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_080_root_1 :
    (∀ p ∈ chi101_chunk_080, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_080.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 122 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_080_root_2 :
    (∀ p ∈ chi101_chunk_080, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_080.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_080_root_3 :
    (∀ p ∈ chi101_chunk_080, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_080.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_081_root_1 :
    (∀ p ∈ chi101_chunk_081, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_081.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 150 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_081_root_2 :
    (∀ p ∈ chi101_chunk_081, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_081.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_081_root_3 :
    (∀ p ∈ chi101_chunk_081, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_081.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_082_root_1 :
    (∀ p ∈ chi101_chunk_082, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_082.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 135 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_082_root_2 :
    (∀ p ∈ chi101_chunk_082, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_082.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_082_root_3 :
    (∀ p ∈ chi101_chunk_082, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_082.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_083_root_1 :
    (∀ p ∈ chi101_chunk_083, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_083.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 136 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_083_root_2 :
    (∀ p ∈ chi101_chunk_083, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_083.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_083_root_3 :
    (∀ p ∈ chi101_chunk_083, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_083.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_084_root_1 :
    (∀ p ∈ chi101_chunk_084, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_084.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 137 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_084_root_2 :
    (∀ p ∈ chi101_chunk_084, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_084.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_084_root_3 :
    (∀ p ∈ chi101_chunk_084, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_084.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_085_root_1 :
    (∀ p ∈ chi101_chunk_085, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_085.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 147 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_085_root_2 :
    (∀ p ∈ chi101_chunk_085, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_085.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_085_root_3 :
    (∀ p ∈ chi101_chunk_085, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_085.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_086_root_1 :
    (∀ p ∈ chi101_chunk_086, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_086.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 133 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_086_root_2 :
    (∀ p ∈ chi101_chunk_086, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_086.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_086_root_3 :
    (∀ p ∈ chi101_chunk_086, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_086.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_087_root_1 :
    (∀ p ∈ chi101_chunk_087, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_087.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 145 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_087_root_2 :
    (∀ p ∈ chi101_chunk_087, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_087.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_087_root_3 :
    (∀ p ∈ chi101_chunk_087, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_087.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_088_root_1 :
    (∀ p ∈ chi101_chunk_088, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_088.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 153 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_088_root_2 :
    (∀ p ∈ chi101_chunk_088, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_088.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_088_root_3 :
    (∀ p ∈ chi101_chunk_088, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_088.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_089_root_1 :
    (∀ p ∈ chi101_chunk_089, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_089.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 168 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_089_root_2 :
    (∀ p ∈ chi101_chunk_089, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_089.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_089_root_3 :
    (∀ p ∈ chi101_chunk_089, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_089.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_090_root_1 :
    (∀ p ∈ chi101_chunk_090, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_090.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 128 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_090_root_2 :
    (∀ p ∈ chi101_chunk_090, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_090.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_090_root_3 :
    (∀ p ∈ chi101_chunk_090, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_090.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_091_root_1 :
    (∀ p ∈ chi101_chunk_091, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_091.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_091_root_2 :
    (∀ p ∈ chi101_chunk_091, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_091.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_091_root_3 :
    (∀ p ∈ chi101_chunk_091, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_091.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_092_root_1 :
    (∀ p ∈ chi101_chunk_092, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_092.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_092_root_2 :
    (∀ p ∈ chi101_chunk_092, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_092.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_092_root_3 :
    (∀ p ∈ chi101_chunk_092, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_092.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_093_root_1 :
    (∀ p ∈ chi101_chunk_093, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_093.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_093_root_2 :
    (∀ p ∈ chi101_chunk_093, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_093.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_093_root_3 :
    (∀ p ∈ chi101_chunk_093, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_093.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_094_root_1 :
    (∀ p ∈ chi101_chunk_094, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_094.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_094_root_2 :
    (∀ p ∈ chi101_chunk_094, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_094.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_094_root_3 :
    (∀ p ∈ chi101_chunk_094, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_094.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_095_root_1 :
    (∀ p ∈ chi101_chunk_095, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_095.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_095_root_2 :
    (∀ p ∈ chi101_chunk_095, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_095.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_095_root_3 :
    (∀ p ∈ chi101_chunk_095, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_095.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_096_root_1 :
    (∀ p ∈ chi101_chunk_096, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_096.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_096_root_2 :
    (∀ p ∈ chi101_chunk_096, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_096.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_096_root_3 :
    (∀ p ∈ chi101_chunk_096, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_096.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_097_root_1 :
    (∀ p ∈ chi101_chunk_097, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_097.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_097_root_2 :
    (∀ p ∈ chi101_chunk_097, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_097.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_097_root_3 :
    (∀ p ∈ chi101_chunk_097, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_097.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_098_root_1 :
    (∀ p ∈ chi101_chunk_098, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_098.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_098_root_2 :
    (∀ p ∈ chi101_chunk_098, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_098.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_098_root_3 :
    (∀ p ∈ chi101_chunk_098, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_098.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_099_root_1 :
    (∀ p ∈ chi101_chunk_099, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_099.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_099_root_2 :
    (∀ p ∈ chi101_chunk_099, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_099.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_099_root_3 :
    (∀ p ∈ chi101_chunk_099, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_099.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_100_root_1 :
    (∀ p ∈ chi101_chunk_100, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_100.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_100_root_2 :
    (∀ p ∈ chi101_chunk_100, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_100.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_100_root_3 :
    (∀ p ∈ chi101_chunk_100, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_100.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_101_root_1 :
    (∀ p ∈ chi101_chunk_101, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_101.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_101_root_2 :
    (∀ p ∈ chi101_chunk_101, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_101.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_101_root_3 :
    (∀ p ∈ chi101_chunk_101, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_101.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_102_root_1 :
    (∀ p ∈ chi101_chunk_102, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_102.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_102_root_2 :
    (∀ p ∈ chi101_chunk_102, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_102.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_102_root_3 :
    (∀ p ∈ chi101_chunk_102, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_102.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_103_root_1 :
    (∀ p ∈ chi101_chunk_103, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_103.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_103_root_2 :
    (∀ p ∈ chi101_chunk_103, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_103.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_103_root_3 :
    (∀ p ∈ chi101_chunk_103, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_103.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_104_root_1 :
    (∀ p ∈ chi101_chunk_104, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_104.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_104_root_2 :
    (∀ p ∈ chi101_chunk_104, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_104.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_104_root_3 :
    (∀ p ∈ chi101_chunk_104, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_104.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_105_root_1 :
    (∀ p ∈ chi101_chunk_105, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_105.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_105_root_2 :
    (∀ p ∈ chi101_chunk_105, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_105.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_105_root_3 :
    (∀ p ∈ chi101_chunk_105, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_105.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_106_root_1 :
    (∀ p ∈ chi101_chunk_106, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_106.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_106_root_2 :
    (∀ p ∈ chi101_chunk_106, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_106.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_106_root_3 :
    (∀ p ∈ chi101_chunk_106, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_106.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_107_root_1 :
    (∀ p ∈ chi101_chunk_107, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_107.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_107_root_2 :
    (∀ p ∈ chi101_chunk_107, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_107.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_107_root_3 :
    (∀ p ∈ chi101_chunk_107, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_107.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_108_root_1 :
    (∀ p ∈ chi101_chunk_108, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_108.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_108_root_2 :
    (∀ p ∈ chi101_chunk_108, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_108.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_108_root_3 :
    (∀ p ∈ chi101_chunk_108, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_108.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_109_root_1 :
    (∀ p ∈ chi101_chunk_109, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_109.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_109_root_2 :
    (∀ p ∈ chi101_chunk_109, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_109.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_109_root_3 :
    (∀ p ∈ chi101_chunk_109, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_109.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_110_root_1 :
    (∀ p ∈ chi101_chunk_110, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_110.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_110_root_2 :
    (∀ p ∈ chi101_chunk_110, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_110.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_110_root_3 :
    (∀ p ∈ chi101_chunk_110, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_110.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_111_root_1 :
    (∀ p ∈ chi101_chunk_111, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_111.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_111_root_2 :
    (∀ p ∈ chi101_chunk_111, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_111.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_111_root_3 :
    (∀ p ∈ chi101_chunk_111, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_111.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_112_root_1 :
    (∀ p ∈ chi101_chunk_112, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_112.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_112_root_2 :
    (∀ p ∈ chi101_chunk_112, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_112.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_112_root_3 :
    (∀ p ∈ chi101_chunk_112, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_112.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_113_root_1 :
    (∀ p ∈ chi101_chunk_113, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_113.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_113_root_2 :
    (∀ p ∈ chi101_chunk_113, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_113.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_113_root_3 :
    (∀ p ∈ chi101_chunk_113, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_113.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_114_root_1 :
    (∀ p ∈ chi101_chunk_114, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_114.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_114_root_2 :
    (∀ p ∈ chi101_chunk_114, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_114.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_114_root_3 :
    (∀ p ∈ chi101_chunk_114, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_114.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_115_root_1 :
    (∀ p ∈ chi101_chunk_115, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_115.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_115_root_2 :
    (∀ p ∈ chi101_chunk_115, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_115.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_115_root_3 :
    (∀ p ∈ chi101_chunk_115, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_115.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_116_root_1 :
    (∀ p ∈ chi101_chunk_116, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_116.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_116_root_2 :
    (∀ p ∈ chi101_chunk_116, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_116.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_116_root_3 :
    (∀ p ∈ chi101_chunk_116, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_116.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_117_root_1 :
    (∀ p ∈ chi101_chunk_117, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_117.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_117_root_2 :
    (∀ p ∈ chi101_chunk_117, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_117.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_117_root_3 :
    (∀ p ∈ chi101_chunk_117, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_117.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_118_root_1 :
    (∀ p ∈ chi101_chunk_118, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_118.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_118_root_2 :
    (∀ p ∈ chi101_chunk_118, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_118.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_118_root_3 :
    (∀ p ∈ chi101_chunk_118, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_118.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_119_root_1 :
    (∀ p ∈ chi101_chunk_119, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_119.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_119_root_2 :
    (∀ p ∈ chi101_chunk_119, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_119.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_119_root_3 :
    (∀ p ∈ chi101_chunk_119, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_119.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_120_root_1 :
    (∀ p ∈ chi101_chunk_120, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_120.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_120_root_2 :
    (∀ p ∈ chi101_chunk_120, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_120.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_120_root_3 :
    (∀ p ∈ chi101_chunk_120, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_120.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_121_root_1 :
    (∀ p ∈ chi101_chunk_121, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_121.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_121_root_2 :
    (∀ p ∈ chi101_chunk_121, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_121.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_121_root_3 :
    (∀ p ∈ chi101_chunk_121, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_121.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_122_root_1 :
    (∀ p ∈ chi101_chunk_122, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_122.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_122_root_2 :
    (∀ p ∈ chi101_chunk_122, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_122.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_122_root_3 :
    (∀ p ∈ chi101_chunk_122, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_122.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_123_root_1 :
    (∀ p ∈ chi101_chunk_123, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_123.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_123_root_2 :
    (∀ p ∈ chi101_chunk_123, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_123.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_123_root_3 :
    (∀ p ∈ chi101_chunk_123, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_123.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_124_root_1 :
    (∀ p ∈ chi101_chunk_124, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_124.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_124_root_2 :
    (∀ p ∈ chi101_chunk_124, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_124.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_124_root_3 :
    (∀ p ∈ chi101_chunk_124, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_124.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_125_root_1 :
    (∀ p ∈ chi101_chunk_125, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_125.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_125_root_2 :
    (∀ p ∈ chi101_chunk_125, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_125.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_125_root_3 :
    (∀ p ∈ chi101_chunk_125, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_125.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_126_root_1 :
    (∀ p ∈ chi101_chunk_126, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_126.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_126_root_2 :
    (∀ p ∈ chi101_chunk_126, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_126.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_126_root_3 :
    (∀ p ∈ chi101_chunk_126, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_126.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_127_root_1 :
    (∀ p ∈ chi101_chunk_127, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_127.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_127_root_2 :
    (∀ p ∈ chi101_chunk_127, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_127.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_127_root_3 :
    (∀ p ∈ chi101_chunk_127, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_127.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_128_root_1 :
    (∀ p ∈ chi101_chunk_128, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_128.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_128_root_2 :
    (∀ p ∈ chi101_chunk_128, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_128.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_128_root_3 :
    (∀ p ∈ chi101_chunk_128, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_128.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_129_root_1 :
    (∀ p ∈ chi101_chunk_129, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_129.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_129_root_2 :
    (∀ p ∈ chi101_chunk_129, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_129.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_129_root_3 :
    (∀ p ∈ chi101_chunk_129, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_129.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_130_root_1 :
    (∀ p ∈ chi101_chunk_130, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_130.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_130_root_2 :
    (∀ p ∈ chi101_chunk_130, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_130.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_130_root_3 :
    (∀ p ∈ chi101_chunk_130, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_130.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_131_root_1 :
    (∀ p ∈ chi101_chunk_131, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_131.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_131_root_2 :
    (∀ p ∈ chi101_chunk_131, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_131.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_131_root_3 :
    (∀ p ∈ chi101_chunk_131, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_131.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_132_root_1 :
    (∀ p ∈ chi101_chunk_132, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_132.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_132_root_2 :
    (∀ p ∈ chi101_chunk_132, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_132.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_132_root_3 :
    (∀ p ∈ chi101_chunk_132, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_132.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_133_root_1 :
    (∀ p ∈ chi101_chunk_133, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_133.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_133_root_2 :
    (∀ p ∈ chi101_chunk_133, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_133.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_133_root_3 :
    (∀ p ∈ chi101_chunk_133, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_133.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_134_root_1 :
    (∀ p ∈ chi101_chunk_134, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_134.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_134_root_2 :
    (∀ p ∈ chi101_chunk_134, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_134.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_134_root_3 :
    (∀ p ∈ chi101_chunk_134, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_134.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_135_root_1 :
    (∀ p ∈ chi101_chunk_135, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_135.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_135_root_2 :
    (∀ p ∈ chi101_chunk_135, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_135.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_135_root_3 :
    (∀ p ∈ chi101_chunk_135, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_135.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_136_root_1 :
    (∀ p ∈ chi101_chunk_136, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_136.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_136_root_2 :
    (∀ p ∈ chi101_chunk_136, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_136.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_136_root_3 :
    (∀ p ∈ chi101_chunk_136, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_136.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_137_root_1 :
    (∀ p ∈ chi101_chunk_137, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_137.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_137_root_2 :
    (∀ p ∈ chi101_chunk_137, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_137.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_137_root_3 :
    (∀ p ∈ chi101_chunk_137, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_137.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_138_root_1 :
    (∀ p ∈ chi101_chunk_138, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_138.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_138_root_2 :
    (∀ p ∈ chi101_chunk_138, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_138.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 113 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_138_root_3 :
    (∀ p ∈ chi101_chunk_138, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_138.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_139_root_1 :
    (∀ p ∈ chi101_chunk_139, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_139.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_139_root_2 :
    (∀ p ∈ chi101_chunk_139, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_139.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 83 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_139_root_3 :
    (∀ p ∈ chi101_chunk_139, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_139.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_140_root_1 :
    (∀ p ∈ chi101_chunk_140, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_140.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_140_root_2 :
    (∀ p ∈ chi101_chunk_140, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_140.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 86 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_140_root_3 :
    (∀ p ∈ chi101_chunk_140, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_140.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_141_root_1 :
    (∀ p ∈ chi101_chunk_141, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_141.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_141_root_2 :
    (∀ p ∈ chi101_chunk_141, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_141.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 109 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_141_root_3 :
    (∀ p ∈ chi101_chunk_141, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_141.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_142_root_1 :
    (∀ p ∈ chi101_chunk_142, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_142.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_142_root_2 :
    (∀ p ∈ chi101_chunk_142, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_142.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 108 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_142_root_3 :
    (∀ p ∈ chi101_chunk_142, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_142.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_143_root_1 :
    (∀ p ∈ chi101_chunk_143, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_143.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_143_root_2 :
    (∀ p ∈ chi101_chunk_143, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_143.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 116 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_143_root_3 :
    (∀ p ∈ chi101_chunk_143, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_143.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_144_root_1 :
    (∀ p ∈ chi101_chunk_144, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_144.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_144_root_2 :
    (∀ p ∈ chi101_chunk_144, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_144.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 126 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_144_root_3 :
    (∀ p ∈ chi101_chunk_144, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_144.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_145_root_1 :
    (∀ p ∈ chi101_chunk_145, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_145.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_145_root_2 :
    (∀ p ∈ chi101_chunk_145, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_145.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 110 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_145_root_3 :
    (∀ p ∈ chi101_chunk_145, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_145.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_146_root_1 :
    (∀ p ∈ chi101_chunk_146, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_146.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_146_root_2 :
    (∀ p ∈ chi101_chunk_146, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_146.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 128 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_146_root_3 :
    (∀ p ∈ chi101_chunk_146, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_146.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_147_root_1 :
    (∀ p ∈ chi101_chunk_147, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_147.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_147_root_2 :
    (∀ p ∈ chi101_chunk_147, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_147.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 133 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_147_root_3 :
    (∀ p ∈ chi101_chunk_147, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_147.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_148_root_1 :
    (∀ p ∈ chi101_chunk_148, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_148.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_148_root_2 :
    (∀ p ∈ chi101_chunk_148, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_148.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 118 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_148_root_3 :
    (∀ p ∈ chi101_chunk_148, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_148.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_149_root_1 :
    (∀ p ∈ chi101_chunk_149, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_149.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_149_root_2 :
    (∀ p ∈ chi101_chunk_149, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_149.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 133 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_149_root_3 :
    (∀ p ∈ chi101_chunk_149, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_149.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_150_root_1 :
    (∀ p ∈ chi101_chunk_150, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_150.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_150_root_2 :
    (∀ p ∈ chi101_chunk_150, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_150.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 137 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_150_root_3 :
    (∀ p ∈ chi101_chunk_150, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_150.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_151_root_1 :
    (∀ p ∈ chi101_chunk_151, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_151.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_151_root_2 :
    (∀ p ∈ chi101_chunk_151, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_151.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 151 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_151_root_3 :
    (∀ p ∈ chi101_chunk_151, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_151.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_152_root_1 :
    (∀ p ∈ chi101_chunk_152, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_152.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_152_root_2 :
    (∀ p ∈ chi101_chunk_152, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_152.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 136 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_152_root_3 :
    (∀ p ∈ chi101_chunk_152, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_152.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_153_root_1 :
    (∀ p ∈ chi101_chunk_153, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_153.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_153_root_2 :
    (∀ p ∈ chi101_chunk_153, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_153.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 150 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_153_root_3 :
    (∀ p ∈ chi101_chunk_153, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_153.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_154_root_1 :
    (∀ p ∈ chi101_chunk_154, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_154.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_154_root_2 :
    (∀ p ∈ chi101_chunk_154, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_154.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 144 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_154_root_3 :
    (∀ p ∈ chi101_chunk_154, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_154.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_155_root_1 :
    (∀ p ∈ chi101_chunk_155, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_155.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_155_root_2 :
    (∀ p ∈ chi101_chunk_155, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_155.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 148 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_155_root_3 :
    (∀ p ∈ chi101_chunk_155, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_155.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_156_root_1 :
    (∀ p ∈ chi101_chunk_156, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_156.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_156_root_2 :
    (∀ p ∈ chi101_chunk_156, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_156.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 151 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_156_root_3 :
    (∀ p ∈ chi101_chunk_156, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_156.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 256 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_157_root_1 :
    (∀ p ∈ chi101_chunk_157, 0 < intFactorNumerator p.1 p.2 root1Lower *
      intFactorNumerator p.1 p.2 root1Upper) ∧
    chi101_chunk_157.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) = 0 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_157_root_2 :
    (∀ p ∈ chi101_chunk_157, 0 < intFactorNumerator p.1 p.2 root2Lower *
      intFactorNumerator p.1 p.2 root2Upper) ∧
    chi101_chunk_157.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) = 6 := by
  decide

/-- At most 256 factors: strict endpoint signs and exact negative count. -/
theorem chi101_chunk_157_root_3 :
    (∀ p ∈ chi101_chunk_157, 0 < intFactorNumerator p.1 p.2 root3Lower *
      intFactorNumerator p.1 p.2 root3Upper) ∧
    chi101_chunk_157.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) = 10 := by
  decide

/-- Lift the bounded certificates through the outer list of chunks. -/
theorem chi101_chunks_endpoint_1 : ∀ chunk ∈ chi101_chunks, ∀ p ∈ chunk,
    0 < intFactorNumerator p.1 p.2 root1Lower * intFactorNumerator p.1 p.2 root1Upper := by
  intro chunk hchunk
  simp only [chi101_chunks, List.mem_cons, List.mem_nil_iff] at hchunk
  rcases hchunk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfalse

  · exact (chi101_chunk_000_root_1).1
  · exact (chi101_chunk_001_root_1).1
  · exact (chi101_chunk_002_root_1).1
  · exact (chi101_chunk_003_root_1).1
  · exact (chi101_chunk_004_root_1).1
  · exact (chi101_chunk_005_root_1).1
  · exact (chi101_chunk_006_root_1).1
  · exact (chi101_chunk_007_root_1).1
  · exact (chi101_chunk_008_root_1).1
  · exact (chi101_chunk_009_root_1).1
  · exact (chi101_chunk_010_root_1).1
  · exact (chi101_chunk_011_root_1).1
  · exact (chi101_chunk_012_root_1).1
  · exact (chi101_chunk_013_root_1).1
  · exact (chi101_chunk_014_root_1).1
  · exact (chi101_chunk_015_root_1).1
  · exact (chi101_chunk_016_root_1).1
  · exact (chi101_chunk_017_root_1).1
  · exact (chi101_chunk_018_root_1).1
  · exact (chi101_chunk_019_root_1).1
  · exact (chi101_chunk_020_root_1).1
  · exact (chi101_chunk_021_root_1).1
  · exact (chi101_chunk_022_root_1).1
  · exact (chi101_chunk_023_root_1).1
  · exact (chi101_chunk_024_root_1).1
  · exact (chi101_chunk_025_root_1).1
  · exact (chi101_chunk_026_root_1).1
  · exact (chi101_chunk_027_root_1).1
  · exact (chi101_chunk_028_root_1).1
  · exact (chi101_chunk_029_root_1).1
  · exact (chi101_chunk_030_root_1).1
  · exact (chi101_chunk_031_root_1).1
  · exact (chi101_chunk_032_root_1).1
  · exact (chi101_chunk_033_root_1).1
  · exact (chi101_chunk_034_root_1).1
  · exact (chi101_chunk_035_root_1).1
  · exact (chi101_chunk_036_root_1).1
  · exact (chi101_chunk_037_root_1).1
  · exact (chi101_chunk_038_root_1).1
  · exact (chi101_chunk_039_root_1).1
  · exact (chi101_chunk_040_root_1).1
  · exact (chi101_chunk_041_root_1).1
  · exact (chi101_chunk_042_root_1).1
  · exact (chi101_chunk_043_root_1).1
  · exact (chi101_chunk_044_root_1).1
  · exact (chi101_chunk_045_root_1).1
  · exact (chi101_chunk_046_root_1).1
  · exact (chi101_chunk_047_root_1).1
  · exact (chi101_chunk_048_root_1).1
  · exact (chi101_chunk_049_root_1).1
  · exact (chi101_chunk_050_root_1).1
  · exact (chi101_chunk_051_root_1).1
  · exact (chi101_chunk_052_root_1).1
  · exact (chi101_chunk_053_root_1).1
  · exact (chi101_chunk_054_root_1).1
  · exact (chi101_chunk_055_root_1).1
  · exact (chi101_chunk_056_root_1).1
  · exact (chi101_chunk_057_root_1).1
  · exact (chi101_chunk_058_root_1).1
  · exact (chi101_chunk_059_root_1).1
  · exact (chi101_chunk_060_root_1).1
  · exact (chi101_chunk_061_root_1).1
  · exact (chi101_chunk_062_root_1).1
  · exact (chi101_chunk_063_root_1).1
  · exact (chi101_chunk_064_root_1).1
  · exact (chi101_chunk_065_root_1).1
  · exact (chi101_chunk_066_root_1).1
  · exact (chi101_chunk_067_root_1).1
  · exact (chi101_chunk_068_root_1).1
  · exact (chi101_chunk_069_root_1).1
  · exact (chi101_chunk_070_root_1).1
  · exact (chi101_chunk_071_root_1).1
  · exact (chi101_chunk_072_root_1).1
  · exact (chi101_chunk_073_root_1).1
  · exact (chi101_chunk_074_root_1).1
  · exact (chi101_chunk_075_root_1).1
  · exact (chi101_chunk_076_root_1).1
  · exact (chi101_chunk_077_root_1).1
  · exact (chi101_chunk_078_root_1).1
  · exact (chi101_chunk_079_root_1).1
  · exact (chi101_chunk_080_root_1).1
  · exact (chi101_chunk_081_root_1).1
  · exact (chi101_chunk_082_root_1).1
  · exact (chi101_chunk_083_root_1).1
  · exact (chi101_chunk_084_root_1).1
  · exact (chi101_chunk_085_root_1).1
  · exact (chi101_chunk_086_root_1).1
  · exact (chi101_chunk_087_root_1).1
  · exact (chi101_chunk_088_root_1).1
  · exact (chi101_chunk_089_root_1).1
  · exact (chi101_chunk_090_root_1).1
  · exact (chi101_chunk_091_root_1).1
  · exact (chi101_chunk_092_root_1).1
  · exact (chi101_chunk_093_root_1).1
  · exact (chi101_chunk_094_root_1).1
  · exact (chi101_chunk_095_root_1).1
  · exact (chi101_chunk_096_root_1).1
  · exact (chi101_chunk_097_root_1).1
  · exact (chi101_chunk_098_root_1).1
  · exact (chi101_chunk_099_root_1).1
  · exact (chi101_chunk_100_root_1).1
  · exact (chi101_chunk_101_root_1).1
  · exact (chi101_chunk_102_root_1).1
  · exact (chi101_chunk_103_root_1).1
  · exact (chi101_chunk_104_root_1).1
  · exact (chi101_chunk_105_root_1).1
  · exact (chi101_chunk_106_root_1).1
  · exact (chi101_chunk_107_root_1).1
  · exact (chi101_chunk_108_root_1).1
  · exact (chi101_chunk_109_root_1).1
  · exact (chi101_chunk_110_root_1).1
  · exact (chi101_chunk_111_root_1).1
  · exact (chi101_chunk_112_root_1).1
  · exact (chi101_chunk_113_root_1).1
  · exact (chi101_chunk_114_root_1).1
  · exact (chi101_chunk_115_root_1).1
  · exact (chi101_chunk_116_root_1).1
  · exact (chi101_chunk_117_root_1).1
  · exact (chi101_chunk_118_root_1).1
  · exact (chi101_chunk_119_root_1).1
  · exact (chi101_chunk_120_root_1).1
  · exact (chi101_chunk_121_root_1).1
  · exact (chi101_chunk_122_root_1).1
  · exact (chi101_chunk_123_root_1).1
  · exact (chi101_chunk_124_root_1).1
  · exact (chi101_chunk_125_root_1).1
  · exact (chi101_chunk_126_root_1).1
  · exact (chi101_chunk_127_root_1).1
  · exact (chi101_chunk_128_root_1).1
  · exact (chi101_chunk_129_root_1).1
  · exact (chi101_chunk_130_root_1).1
  · exact (chi101_chunk_131_root_1).1
  · exact (chi101_chunk_132_root_1).1
  · exact (chi101_chunk_133_root_1).1
  · exact (chi101_chunk_134_root_1).1
  · exact (chi101_chunk_135_root_1).1
  · exact (chi101_chunk_136_root_1).1
  · exact (chi101_chunk_137_root_1).1
  · exact (chi101_chunk_138_root_1).1
  · exact (chi101_chunk_139_root_1).1
  · exact (chi101_chunk_140_root_1).1
  · exact (chi101_chunk_141_root_1).1
  · exact (chi101_chunk_142_root_1).1
  · exact (chi101_chunk_143_root_1).1
  · exact (chi101_chunk_144_root_1).1
  · exact (chi101_chunk_145_root_1).1
  · exact (chi101_chunk_146_root_1).1
  · exact (chi101_chunk_147_root_1).1
  · exact (chi101_chunk_148_root_1).1
  · exact (chi101_chunk_149_root_1).1
  · exact (chi101_chunk_150_root_1).1
  · exact (chi101_chunk_151_root_1).1
  · exact (chi101_chunk_152_root_1).1
  · exact (chi101_chunk_153_root_1).1
  · exact (chi101_chunk_154_root_1).1
  · exact (chi101_chunk_155_root_1).1
  · exact (chi101_chunk_156_root_1).1
  · exact (chi101_chunk_157_root_1).1
  · exact hfalse.elim

theorem chi101_endpoint_1 : ∀ p ∈ chi101_data,
    0 < intFactorNumerator p.1 p.2 root1Lower * intFactorNumerator p.1 p.2 root1Upper := by
  rw [chi101_data]
  exact List.forall_mem_flatten.mpr (chi101_chunks_endpoint_1)

/-- Sum the 158 independently decided chunk counts, without deciding the
40,000-factor flattened list in one proof. -/
theorem chi101_count_1 :
    chi101_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0)) =
      14188 := by
  simp only [chi101_data, List.countP_flatten, chi101_chunks,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    (chi101_chunk_000_root_1).2,
    (chi101_chunk_001_root_1).2,
    (chi101_chunk_002_root_1).2,
    (chi101_chunk_003_root_1).2,
    (chi101_chunk_004_root_1).2,
    (chi101_chunk_005_root_1).2,
    (chi101_chunk_006_root_1).2,
    (chi101_chunk_007_root_1).2,
    (chi101_chunk_008_root_1).2,
    (chi101_chunk_009_root_1).2,
    (chi101_chunk_010_root_1).2,
    (chi101_chunk_011_root_1).2,
    (chi101_chunk_012_root_1).2,
    (chi101_chunk_013_root_1).2,
    (chi101_chunk_014_root_1).2,
    (chi101_chunk_015_root_1).2,
    (chi101_chunk_016_root_1).2,
    (chi101_chunk_017_root_1).2,
    (chi101_chunk_018_root_1).2,
    (chi101_chunk_019_root_1).2,
    (chi101_chunk_020_root_1).2,
    (chi101_chunk_021_root_1).2,
    (chi101_chunk_022_root_1).2,
    (chi101_chunk_023_root_1).2,
    (chi101_chunk_024_root_1).2,
    (chi101_chunk_025_root_1).2,
    (chi101_chunk_026_root_1).2,
    (chi101_chunk_027_root_1).2,
    (chi101_chunk_028_root_1).2,
    (chi101_chunk_029_root_1).2,
    (chi101_chunk_030_root_1).2,
    (chi101_chunk_031_root_1).2,
    (chi101_chunk_032_root_1).2,
    (chi101_chunk_033_root_1).2,
    (chi101_chunk_034_root_1).2,
    (chi101_chunk_035_root_1).2,
    (chi101_chunk_036_root_1).2,
    (chi101_chunk_037_root_1).2,
    (chi101_chunk_038_root_1).2,
    (chi101_chunk_039_root_1).2,
    (chi101_chunk_040_root_1).2,
    (chi101_chunk_041_root_1).2,
    (chi101_chunk_042_root_1).2,
    (chi101_chunk_043_root_1).2,
    (chi101_chunk_044_root_1).2,
    (chi101_chunk_045_root_1).2,
    (chi101_chunk_046_root_1).2,
    (chi101_chunk_047_root_1).2,
    (chi101_chunk_048_root_1).2,
    (chi101_chunk_049_root_1).2,
    (chi101_chunk_050_root_1).2,
    (chi101_chunk_051_root_1).2,
    (chi101_chunk_052_root_1).2,
    (chi101_chunk_053_root_1).2,
    (chi101_chunk_054_root_1).2,
    (chi101_chunk_055_root_1).2,
    (chi101_chunk_056_root_1).2,
    (chi101_chunk_057_root_1).2,
    (chi101_chunk_058_root_1).2,
    (chi101_chunk_059_root_1).2,
    (chi101_chunk_060_root_1).2,
    (chi101_chunk_061_root_1).2,
    (chi101_chunk_062_root_1).2,
    (chi101_chunk_063_root_1).2,
    (chi101_chunk_064_root_1).2,
    (chi101_chunk_065_root_1).2,
    (chi101_chunk_066_root_1).2,
    (chi101_chunk_067_root_1).2,
    (chi101_chunk_068_root_1).2,
    (chi101_chunk_069_root_1).2,
    (chi101_chunk_070_root_1).2,
    (chi101_chunk_071_root_1).2,
    (chi101_chunk_072_root_1).2,
    (chi101_chunk_073_root_1).2,
    (chi101_chunk_074_root_1).2,
    (chi101_chunk_075_root_1).2,
    (chi101_chunk_076_root_1).2,
    (chi101_chunk_077_root_1).2,
    (chi101_chunk_078_root_1).2,
    (chi101_chunk_079_root_1).2,
    (chi101_chunk_080_root_1).2,
    (chi101_chunk_081_root_1).2,
    (chi101_chunk_082_root_1).2,
    (chi101_chunk_083_root_1).2,
    (chi101_chunk_084_root_1).2,
    (chi101_chunk_085_root_1).2,
    (chi101_chunk_086_root_1).2,
    (chi101_chunk_087_root_1).2,
    (chi101_chunk_088_root_1).2,
    (chi101_chunk_089_root_1).2,
    (chi101_chunk_090_root_1).2,
    (chi101_chunk_091_root_1).2,
    (chi101_chunk_092_root_1).2,
    (chi101_chunk_093_root_1).2,
    (chi101_chunk_094_root_1).2,
    (chi101_chunk_095_root_1).2,
    (chi101_chunk_096_root_1).2,
    (chi101_chunk_097_root_1).2,
    (chi101_chunk_098_root_1).2,
    (chi101_chunk_099_root_1).2,
    (chi101_chunk_100_root_1).2,
    (chi101_chunk_101_root_1).2,
    (chi101_chunk_102_root_1).2,
    (chi101_chunk_103_root_1).2,
    (chi101_chunk_104_root_1).2,
    (chi101_chunk_105_root_1).2,
    (chi101_chunk_106_root_1).2,
    (chi101_chunk_107_root_1).2,
    (chi101_chunk_108_root_1).2,
    (chi101_chunk_109_root_1).2,
    (chi101_chunk_110_root_1).2,
    (chi101_chunk_111_root_1).2,
    (chi101_chunk_112_root_1).2,
    (chi101_chunk_113_root_1).2,
    (chi101_chunk_114_root_1).2,
    (chi101_chunk_115_root_1).2,
    (chi101_chunk_116_root_1).2,
    (chi101_chunk_117_root_1).2,
    (chi101_chunk_118_root_1).2,
    (chi101_chunk_119_root_1).2,
    (chi101_chunk_120_root_1).2,
    (chi101_chunk_121_root_1).2,
    (chi101_chunk_122_root_1).2,
    (chi101_chunk_123_root_1).2,
    (chi101_chunk_124_root_1).2,
    (chi101_chunk_125_root_1).2,
    (chi101_chunk_126_root_1).2,
    (chi101_chunk_127_root_1).2,
    (chi101_chunk_128_root_1).2,
    (chi101_chunk_129_root_1).2,
    (chi101_chunk_130_root_1).2,
    (chi101_chunk_131_root_1).2,
    (chi101_chunk_132_root_1).2,
    (chi101_chunk_133_root_1).2,
    (chi101_chunk_134_root_1).2,
    (chi101_chunk_135_root_1).2,
    (chi101_chunk_136_root_1).2,
    (chi101_chunk_137_root_1).2,
    (chi101_chunk_138_root_1).2,
    (chi101_chunk_139_root_1).2,
    (chi101_chunk_140_root_1).2,
    (chi101_chunk_141_root_1).2,
    (chi101_chunk_142_root_1).2,
    (chi101_chunk_143_root_1).2,
    (chi101_chunk_144_root_1).2,
    (chi101_chunk_145_root_1).2,
    (chi101_chunk_146_root_1).2,
    (chi101_chunk_147_root_1).2,
    (chi101_chunk_148_root_1).2,
    (chi101_chunk_149_root_1).2,
    (chi101_chunk_150_root_1).2,
    (chi101_chunk_151_root_1).2,
    (chi101_chunk_152_root_1).2,
    (chi101_chunk_153_root_1).2,
    (chi101_chunk_154_root_1).2,
    (chi101_chunk_155_root_1).2,
    (chi101_chunk_156_root_1).2,
    (chi101_chunk_157_root_1).2]
  norm_num

theorem chi101_even_1 :
    Even (chi101_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root1Lower < 0))) := by
  rw [chi101_count_1]
  decide

/-- Lift the bounded certificates through the outer list of chunks. -/
theorem chi101_chunks_endpoint_2 : ∀ chunk ∈ chi101_chunks, ∀ p ∈ chunk,
    0 < intFactorNumerator p.1 p.2 root2Lower * intFactorNumerator p.1 p.2 root2Upper := by
  intro chunk hchunk
  simp only [chi101_chunks, List.mem_cons, List.mem_nil_iff] at hchunk
  rcases hchunk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfalse

  · exact (chi101_chunk_000_root_2).1
  · exact (chi101_chunk_001_root_2).1
  · exact (chi101_chunk_002_root_2).1
  · exact (chi101_chunk_003_root_2).1
  · exact (chi101_chunk_004_root_2).1
  · exact (chi101_chunk_005_root_2).1
  · exact (chi101_chunk_006_root_2).1
  · exact (chi101_chunk_007_root_2).1
  · exact (chi101_chunk_008_root_2).1
  · exact (chi101_chunk_009_root_2).1
  · exact (chi101_chunk_010_root_2).1
  · exact (chi101_chunk_011_root_2).1
  · exact (chi101_chunk_012_root_2).1
  · exact (chi101_chunk_013_root_2).1
  · exact (chi101_chunk_014_root_2).1
  · exact (chi101_chunk_015_root_2).1
  · exact (chi101_chunk_016_root_2).1
  · exact (chi101_chunk_017_root_2).1
  · exact (chi101_chunk_018_root_2).1
  · exact (chi101_chunk_019_root_2).1
  · exact (chi101_chunk_020_root_2).1
  · exact (chi101_chunk_021_root_2).1
  · exact (chi101_chunk_022_root_2).1
  · exact (chi101_chunk_023_root_2).1
  · exact (chi101_chunk_024_root_2).1
  · exact (chi101_chunk_025_root_2).1
  · exact (chi101_chunk_026_root_2).1
  · exact (chi101_chunk_027_root_2).1
  · exact (chi101_chunk_028_root_2).1
  · exact (chi101_chunk_029_root_2).1
  · exact (chi101_chunk_030_root_2).1
  · exact (chi101_chunk_031_root_2).1
  · exact (chi101_chunk_032_root_2).1
  · exact (chi101_chunk_033_root_2).1
  · exact (chi101_chunk_034_root_2).1
  · exact (chi101_chunk_035_root_2).1
  · exact (chi101_chunk_036_root_2).1
  · exact (chi101_chunk_037_root_2).1
  · exact (chi101_chunk_038_root_2).1
  · exact (chi101_chunk_039_root_2).1
  · exact (chi101_chunk_040_root_2).1
  · exact (chi101_chunk_041_root_2).1
  · exact (chi101_chunk_042_root_2).1
  · exact (chi101_chunk_043_root_2).1
  · exact (chi101_chunk_044_root_2).1
  · exact (chi101_chunk_045_root_2).1
  · exact (chi101_chunk_046_root_2).1
  · exact (chi101_chunk_047_root_2).1
  · exact (chi101_chunk_048_root_2).1
  · exact (chi101_chunk_049_root_2).1
  · exact (chi101_chunk_050_root_2).1
  · exact (chi101_chunk_051_root_2).1
  · exact (chi101_chunk_052_root_2).1
  · exact (chi101_chunk_053_root_2).1
  · exact (chi101_chunk_054_root_2).1
  · exact (chi101_chunk_055_root_2).1
  · exact (chi101_chunk_056_root_2).1
  · exact (chi101_chunk_057_root_2).1
  · exact (chi101_chunk_058_root_2).1
  · exact (chi101_chunk_059_root_2).1
  · exact (chi101_chunk_060_root_2).1
  · exact (chi101_chunk_061_root_2).1
  · exact (chi101_chunk_062_root_2).1
  · exact (chi101_chunk_063_root_2).1
  · exact (chi101_chunk_064_root_2).1
  · exact (chi101_chunk_065_root_2).1
  · exact (chi101_chunk_066_root_2).1
  · exact (chi101_chunk_067_root_2).1
  · exact (chi101_chunk_068_root_2).1
  · exact (chi101_chunk_069_root_2).1
  · exact (chi101_chunk_070_root_2).1
  · exact (chi101_chunk_071_root_2).1
  · exact (chi101_chunk_072_root_2).1
  · exact (chi101_chunk_073_root_2).1
  · exact (chi101_chunk_074_root_2).1
  · exact (chi101_chunk_075_root_2).1
  · exact (chi101_chunk_076_root_2).1
  · exact (chi101_chunk_077_root_2).1
  · exact (chi101_chunk_078_root_2).1
  · exact (chi101_chunk_079_root_2).1
  · exact (chi101_chunk_080_root_2).1
  · exact (chi101_chunk_081_root_2).1
  · exact (chi101_chunk_082_root_2).1
  · exact (chi101_chunk_083_root_2).1
  · exact (chi101_chunk_084_root_2).1
  · exact (chi101_chunk_085_root_2).1
  · exact (chi101_chunk_086_root_2).1
  · exact (chi101_chunk_087_root_2).1
  · exact (chi101_chunk_088_root_2).1
  · exact (chi101_chunk_089_root_2).1
  · exact (chi101_chunk_090_root_2).1
  · exact (chi101_chunk_091_root_2).1
  · exact (chi101_chunk_092_root_2).1
  · exact (chi101_chunk_093_root_2).1
  · exact (chi101_chunk_094_root_2).1
  · exact (chi101_chunk_095_root_2).1
  · exact (chi101_chunk_096_root_2).1
  · exact (chi101_chunk_097_root_2).1
  · exact (chi101_chunk_098_root_2).1
  · exact (chi101_chunk_099_root_2).1
  · exact (chi101_chunk_100_root_2).1
  · exact (chi101_chunk_101_root_2).1
  · exact (chi101_chunk_102_root_2).1
  · exact (chi101_chunk_103_root_2).1
  · exact (chi101_chunk_104_root_2).1
  · exact (chi101_chunk_105_root_2).1
  · exact (chi101_chunk_106_root_2).1
  · exact (chi101_chunk_107_root_2).1
  · exact (chi101_chunk_108_root_2).1
  · exact (chi101_chunk_109_root_2).1
  · exact (chi101_chunk_110_root_2).1
  · exact (chi101_chunk_111_root_2).1
  · exact (chi101_chunk_112_root_2).1
  · exact (chi101_chunk_113_root_2).1
  · exact (chi101_chunk_114_root_2).1
  · exact (chi101_chunk_115_root_2).1
  · exact (chi101_chunk_116_root_2).1
  · exact (chi101_chunk_117_root_2).1
  · exact (chi101_chunk_118_root_2).1
  · exact (chi101_chunk_119_root_2).1
  · exact (chi101_chunk_120_root_2).1
  · exact (chi101_chunk_121_root_2).1
  · exact (chi101_chunk_122_root_2).1
  · exact (chi101_chunk_123_root_2).1
  · exact (chi101_chunk_124_root_2).1
  · exact (chi101_chunk_125_root_2).1
  · exact (chi101_chunk_126_root_2).1
  · exact (chi101_chunk_127_root_2).1
  · exact (chi101_chunk_128_root_2).1
  · exact (chi101_chunk_129_root_2).1
  · exact (chi101_chunk_130_root_2).1
  · exact (chi101_chunk_131_root_2).1
  · exact (chi101_chunk_132_root_2).1
  · exact (chi101_chunk_133_root_2).1
  · exact (chi101_chunk_134_root_2).1
  · exact (chi101_chunk_135_root_2).1
  · exact (chi101_chunk_136_root_2).1
  · exact (chi101_chunk_137_root_2).1
  · exact (chi101_chunk_138_root_2).1
  · exact (chi101_chunk_139_root_2).1
  · exact (chi101_chunk_140_root_2).1
  · exact (chi101_chunk_141_root_2).1
  · exact (chi101_chunk_142_root_2).1
  · exact (chi101_chunk_143_root_2).1
  · exact (chi101_chunk_144_root_2).1
  · exact (chi101_chunk_145_root_2).1
  · exact (chi101_chunk_146_root_2).1
  · exact (chi101_chunk_147_root_2).1
  · exact (chi101_chunk_148_root_2).1
  · exact (chi101_chunk_149_root_2).1
  · exact (chi101_chunk_150_root_2).1
  · exact (chi101_chunk_151_root_2).1
  · exact (chi101_chunk_152_root_2).1
  · exact (chi101_chunk_153_root_2).1
  · exact (chi101_chunk_154_root_2).1
  · exact (chi101_chunk_155_root_2).1
  · exact (chi101_chunk_156_root_2).1
  · exact (chi101_chunk_157_root_2).1
  · exact hfalse.elim

theorem chi101_endpoint_2 : ∀ p ∈ chi101_data,
    0 < intFactorNumerator p.1 p.2 root2Lower * intFactorNumerator p.1 p.2 root2Upper := by
  rw [chi101_data]
  exact List.forall_mem_flatten.mpr (chi101_chunks_endpoint_2)

/-- Sum the 158 independently decided chunk counts, without deciding the
40,000-factor flattened list in one proof. -/
theorem chi101_count_2 :
    chi101_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0)) =
      37714 := by
  simp only [chi101_data, List.countP_flatten, chi101_chunks,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    (chi101_chunk_000_root_2).2,
    (chi101_chunk_001_root_2).2,
    (chi101_chunk_002_root_2).2,
    (chi101_chunk_003_root_2).2,
    (chi101_chunk_004_root_2).2,
    (chi101_chunk_005_root_2).2,
    (chi101_chunk_006_root_2).2,
    (chi101_chunk_007_root_2).2,
    (chi101_chunk_008_root_2).2,
    (chi101_chunk_009_root_2).2,
    (chi101_chunk_010_root_2).2,
    (chi101_chunk_011_root_2).2,
    (chi101_chunk_012_root_2).2,
    (chi101_chunk_013_root_2).2,
    (chi101_chunk_014_root_2).2,
    (chi101_chunk_015_root_2).2,
    (chi101_chunk_016_root_2).2,
    (chi101_chunk_017_root_2).2,
    (chi101_chunk_018_root_2).2,
    (chi101_chunk_019_root_2).2,
    (chi101_chunk_020_root_2).2,
    (chi101_chunk_021_root_2).2,
    (chi101_chunk_022_root_2).2,
    (chi101_chunk_023_root_2).2,
    (chi101_chunk_024_root_2).2,
    (chi101_chunk_025_root_2).2,
    (chi101_chunk_026_root_2).2,
    (chi101_chunk_027_root_2).2,
    (chi101_chunk_028_root_2).2,
    (chi101_chunk_029_root_2).2,
    (chi101_chunk_030_root_2).2,
    (chi101_chunk_031_root_2).2,
    (chi101_chunk_032_root_2).2,
    (chi101_chunk_033_root_2).2,
    (chi101_chunk_034_root_2).2,
    (chi101_chunk_035_root_2).2,
    (chi101_chunk_036_root_2).2,
    (chi101_chunk_037_root_2).2,
    (chi101_chunk_038_root_2).2,
    (chi101_chunk_039_root_2).2,
    (chi101_chunk_040_root_2).2,
    (chi101_chunk_041_root_2).2,
    (chi101_chunk_042_root_2).2,
    (chi101_chunk_043_root_2).2,
    (chi101_chunk_044_root_2).2,
    (chi101_chunk_045_root_2).2,
    (chi101_chunk_046_root_2).2,
    (chi101_chunk_047_root_2).2,
    (chi101_chunk_048_root_2).2,
    (chi101_chunk_049_root_2).2,
    (chi101_chunk_050_root_2).2,
    (chi101_chunk_051_root_2).2,
    (chi101_chunk_052_root_2).2,
    (chi101_chunk_053_root_2).2,
    (chi101_chunk_054_root_2).2,
    (chi101_chunk_055_root_2).2,
    (chi101_chunk_056_root_2).2,
    (chi101_chunk_057_root_2).2,
    (chi101_chunk_058_root_2).2,
    (chi101_chunk_059_root_2).2,
    (chi101_chunk_060_root_2).2,
    (chi101_chunk_061_root_2).2,
    (chi101_chunk_062_root_2).2,
    (chi101_chunk_063_root_2).2,
    (chi101_chunk_064_root_2).2,
    (chi101_chunk_065_root_2).2,
    (chi101_chunk_066_root_2).2,
    (chi101_chunk_067_root_2).2,
    (chi101_chunk_068_root_2).2,
    (chi101_chunk_069_root_2).2,
    (chi101_chunk_070_root_2).2,
    (chi101_chunk_071_root_2).2,
    (chi101_chunk_072_root_2).2,
    (chi101_chunk_073_root_2).2,
    (chi101_chunk_074_root_2).2,
    (chi101_chunk_075_root_2).2,
    (chi101_chunk_076_root_2).2,
    (chi101_chunk_077_root_2).2,
    (chi101_chunk_078_root_2).2,
    (chi101_chunk_079_root_2).2,
    (chi101_chunk_080_root_2).2,
    (chi101_chunk_081_root_2).2,
    (chi101_chunk_082_root_2).2,
    (chi101_chunk_083_root_2).2,
    (chi101_chunk_084_root_2).2,
    (chi101_chunk_085_root_2).2,
    (chi101_chunk_086_root_2).2,
    (chi101_chunk_087_root_2).2,
    (chi101_chunk_088_root_2).2,
    (chi101_chunk_089_root_2).2,
    (chi101_chunk_090_root_2).2,
    (chi101_chunk_091_root_2).2,
    (chi101_chunk_092_root_2).2,
    (chi101_chunk_093_root_2).2,
    (chi101_chunk_094_root_2).2,
    (chi101_chunk_095_root_2).2,
    (chi101_chunk_096_root_2).2,
    (chi101_chunk_097_root_2).2,
    (chi101_chunk_098_root_2).2,
    (chi101_chunk_099_root_2).2,
    (chi101_chunk_100_root_2).2,
    (chi101_chunk_101_root_2).2,
    (chi101_chunk_102_root_2).2,
    (chi101_chunk_103_root_2).2,
    (chi101_chunk_104_root_2).2,
    (chi101_chunk_105_root_2).2,
    (chi101_chunk_106_root_2).2,
    (chi101_chunk_107_root_2).2,
    (chi101_chunk_108_root_2).2,
    (chi101_chunk_109_root_2).2,
    (chi101_chunk_110_root_2).2,
    (chi101_chunk_111_root_2).2,
    (chi101_chunk_112_root_2).2,
    (chi101_chunk_113_root_2).2,
    (chi101_chunk_114_root_2).2,
    (chi101_chunk_115_root_2).2,
    (chi101_chunk_116_root_2).2,
    (chi101_chunk_117_root_2).2,
    (chi101_chunk_118_root_2).2,
    (chi101_chunk_119_root_2).2,
    (chi101_chunk_120_root_2).2,
    (chi101_chunk_121_root_2).2,
    (chi101_chunk_122_root_2).2,
    (chi101_chunk_123_root_2).2,
    (chi101_chunk_124_root_2).2,
    (chi101_chunk_125_root_2).2,
    (chi101_chunk_126_root_2).2,
    (chi101_chunk_127_root_2).2,
    (chi101_chunk_128_root_2).2,
    (chi101_chunk_129_root_2).2,
    (chi101_chunk_130_root_2).2,
    (chi101_chunk_131_root_2).2,
    (chi101_chunk_132_root_2).2,
    (chi101_chunk_133_root_2).2,
    (chi101_chunk_134_root_2).2,
    (chi101_chunk_135_root_2).2,
    (chi101_chunk_136_root_2).2,
    (chi101_chunk_137_root_2).2,
    (chi101_chunk_138_root_2).2,
    (chi101_chunk_139_root_2).2,
    (chi101_chunk_140_root_2).2,
    (chi101_chunk_141_root_2).2,
    (chi101_chunk_142_root_2).2,
    (chi101_chunk_143_root_2).2,
    (chi101_chunk_144_root_2).2,
    (chi101_chunk_145_root_2).2,
    (chi101_chunk_146_root_2).2,
    (chi101_chunk_147_root_2).2,
    (chi101_chunk_148_root_2).2,
    (chi101_chunk_149_root_2).2,
    (chi101_chunk_150_root_2).2,
    (chi101_chunk_151_root_2).2,
    (chi101_chunk_152_root_2).2,
    (chi101_chunk_153_root_2).2,
    (chi101_chunk_154_root_2).2,
    (chi101_chunk_155_root_2).2,
    (chi101_chunk_156_root_2).2,
    (chi101_chunk_157_root_2).2]
  norm_num

theorem chi101_even_2 :
    Even (chi101_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root2Lower < 0))) := by
  rw [chi101_count_2]
  decide

/-- Lift the bounded certificates through the outer list of chunks. -/
theorem chi101_chunks_endpoint_3 : ∀ chunk ∈ chi101_chunks, ∀ p ∈ chunk,
    0 < intFactorNumerator p.1 p.2 root3Lower * intFactorNumerator p.1 p.2 root3Upper := by
  intro chunk hchunk
  simp only [chi101_chunks, List.mem_cons, List.mem_nil_iff] at hchunk
  rcases hchunk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hfalse

  · exact (chi101_chunk_000_root_3).1
  · exact (chi101_chunk_001_root_3).1
  · exact (chi101_chunk_002_root_3).1
  · exact (chi101_chunk_003_root_3).1
  · exact (chi101_chunk_004_root_3).1
  · exact (chi101_chunk_005_root_3).1
  · exact (chi101_chunk_006_root_3).1
  · exact (chi101_chunk_007_root_3).1
  · exact (chi101_chunk_008_root_3).1
  · exact (chi101_chunk_009_root_3).1
  · exact (chi101_chunk_010_root_3).1
  · exact (chi101_chunk_011_root_3).1
  · exact (chi101_chunk_012_root_3).1
  · exact (chi101_chunk_013_root_3).1
  · exact (chi101_chunk_014_root_3).1
  · exact (chi101_chunk_015_root_3).1
  · exact (chi101_chunk_016_root_3).1
  · exact (chi101_chunk_017_root_3).1
  · exact (chi101_chunk_018_root_3).1
  · exact (chi101_chunk_019_root_3).1
  · exact (chi101_chunk_020_root_3).1
  · exact (chi101_chunk_021_root_3).1
  · exact (chi101_chunk_022_root_3).1
  · exact (chi101_chunk_023_root_3).1
  · exact (chi101_chunk_024_root_3).1
  · exact (chi101_chunk_025_root_3).1
  · exact (chi101_chunk_026_root_3).1
  · exact (chi101_chunk_027_root_3).1
  · exact (chi101_chunk_028_root_3).1
  · exact (chi101_chunk_029_root_3).1
  · exact (chi101_chunk_030_root_3).1
  · exact (chi101_chunk_031_root_3).1
  · exact (chi101_chunk_032_root_3).1
  · exact (chi101_chunk_033_root_3).1
  · exact (chi101_chunk_034_root_3).1
  · exact (chi101_chunk_035_root_3).1
  · exact (chi101_chunk_036_root_3).1
  · exact (chi101_chunk_037_root_3).1
  · exact (chi101_chunk_038_root_3).1
  · exact (chi101_chunk_039_root_3).1
  · exact (chi101_chunk_040_root_3).1
  · exact (chi101_chunk_041_root_3).1
  · exact (chi101_chunk_042_root_3).1
  · exact (chi101_chunk_043_root_3).1
  · exact (chi101_chunk_044_root_3).1
  · exact (chi101_chunk_045_root_3).1
  · exact (chi101_chunk_046_root_3).1
  · exact (chi101_chunk_047_root_3).1
  · exact (chi101_chunk_048_root_3).1
  · exact (chi101_chunk_049_root_3).1
  · exact (chi101_chunk_050_root_3).1
  · exact (chi101_chunk_051_root_3).1
  · exact (chi101_chunk_052_root_3).1
  · exact (chi101_chunk_053_root_3).1
  · exact (chi101_chunk_054_root_3).1
  · exact (chi101_chunk_055_root_3).1
  · exact (chi101_chunk_056_root_3).1
  · exact (chi101_chunk_057_root_3).1
  · exact (chi101_chunk_058_root_3).1
  · exact (chi101_chunk_059_root_3).1
  · exact (chi101_chunk_060_root_3).1
  · exact (chi101_chunk_061_root_3).1
  · exact (chi101_chunk_062_root_3).1
  · exact (chi101_chunk_063_root_3).1
  · exact (chi101_chunk_064_root_3).1
  · exact (chi101_chunk_065_root_3).1
  · exact (chi101_chunk_066_root_3).1
  · exact (chi101_chunk_067_root_3).1
  · exact (chi101_chunk_068_root_3).1
  · exact (chi101_chunk_069_root_3).1
  · exact (chi101_chunk_070_root_3).1
  · exact (chi101_chunk_071_root_3).1
  · exact (chi101_chunk_072_root_3).1
  · exact (chi101_chunk_073_root_3).1
  · exact (chi101_chunk_074_root_3).1
  · exact (chi101_chunk_075_root_3).1
  · exact (chi101_chunk_076_root_3).1
  · exact (chi101_chunk_077_root_3).1
  · exact (chi101_chunk_078_root_3).1
  · exact (chi101_chunk_079_root_3).1
  · exact (chi101_chunk_080_root_3).1
  · exact (chi101_chunk_081_root_3).1
  · exact (chi101_chunk_082_root_3).1
  · exact (chi101_chunk_083_root_3).1
  · exact (chi101_chunk_084_root_3).1
  · exact (chi101_chunk_085_root_3).1
  · exact (chi101_chunk_086_root_3).1
  · exact (chi101_chunk_087_root_3).1
  · exact (chi101_chunk_088_root_3).1
  · exact (chi101_chunk_089_root_3).1
  · exact (chi101_chunk_090_root_3).1
  · exact (chi101_chunk_091_root_3).1
  · exact (chi101_chunk_092_root_3).1
  · exact (chi101_chunk_093_root_3).1
  · exact (chi101_chunk_094_root_3).1
  · exact (chi101_chunk_095_root_3).1
  · exact (chi101_chunk_096_root_3).1
  · exact (chi101_chunk_097_root_3).1
  · exact (chi101_chunk_098_root_3).1
  · exact (chi101_chunk_099_root_3).1
  · exact (chi101_chunk_100_root_3).1
  · exact (chi101_chunk_101_root_3).1
  · exact (chi101_chunk_102_root_3).1
  · exact (chi101_chunk_103_root_3).1
  · exact (chi101_chunk_104_root_3).1
  · exact (chi101_chunk_105_root_3).1
  · exact (chi101_chunk_106_root_3).1
  · exact (chi101_chunk_107_root_3).1
  · exact (chi101_chunk_108_root_3).1
  · exact (chi101_chunk_109_root_3).1
  · exact (chi101_chunk_110_root_3).1
  · exact (chi101_chunk_111_root_3).1
  · exact (chi101_chunk_112_root_3).1
  · exact (chi101_chunk_113_root_3).1
  · exact (chi101_chunk_114_root_3).1
  · exact (chi101_chunk_115_root_3).1
  · exact (chi101_chunk_116_root_3).1
  · exact (chi101_chunk_117_root_3).1
  · exact (chi101_chunk_118_root_3).1
  · exact (chi101_chunk_119_root_3).1
  · exact (chi101_chunk_120_root_3).1
  · exact (chi101_chunk_121_root_3).1
  · exact (chi101_chunk_122_root_3).1
  · exact (chi101_chunk_123_root_3).1
  · exact (chi101_chunk_124_root_3).1
  · exact (chi101_chunk_125_root_3).1
  · exact (chi101_chunk_126_root_3).1
  · exact (chi101_chunk_127_root_3).1
  · exact (chi101_chunk_128_root_3).1
  · exact (chi101_chunk_129_root_3).1
  · exact (chi101_chunk_130_root_3).1
  · exact (chi101_chunk_131_root_3).1
  · exact (chi101_chunk_132_root_3).1
  · exact (chi101_chunk_133_root_3).1
  · exact (chi101_chunk_134_root_3).1
  · exact (chi101_chunk_135_root_3).1
  · exact (chi101_chunk_136_root_3).1
  · exact (chi101_chunk_137_root_3).1
  · exact (chi101_chunk_138_root_3).1
  · exact (chi101_chunk_139_root_3).1
  · exact (chi101_chunk_140_root_3).1
  · exact (chi101_chunk_141_root_3).1
  · exact (chi101_chunk_142_root_3).1
  · exact (chi101_chunk_143_root_3).1
  · exact (chi101_chunk_144_root_3).1
  · exact (chi101_chunk_145_root_3).1
  · exact (chi101_chunk_146_root_3).1
  · exact (chi101_chunk_147_root_3).1
  · exact (chi101_chunk_148_root_3).1
  · exact (chi101_chunk_149_root_3).1
  · exact (chi101_chunk_150_root_3).1
  · exact (chi101_chunk_151_root_3).1
  · exact (chi101_chunk_152_root_3).1
  · exact (chi101_chunk_153_root_3).1
  · exact (chi101_chunk_154_root_3).1
  · exact (chi101_chunk_155_root_3).1
  · exact (chi101_chunk_156_root_3).1
  · exact (chi101_chunk_157_root_3).1
  · exact hfalse.elim

theorem chi101_endpoint_3 : ∀ p ∈ chi101_data,
    0 < intFactorNumerator p.1 p.2 root3Lower * intFactorNumerator p.1 p.2 root3Upper := by
  rw [chi101_data]
  exact List.forall_mem_flatten.mpr (chi101_chunks_endpoint_3)

/-- Sum the 158 independently decided chunk counts, without deciding the
40,000-factor flattened list in one proof. -/
theorem chi101_count_3 :
    chi101_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0)) =
      40202 := by
  simp only [chi101_data, List.countP_flatten, chi101_chunks,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    (chi101_chunk_000_root_3).2,
    (chi101_chunk_001_root_3).2,
    (chi101_chunk_002_root_3).2,
    (chi101_chunk_003_root_3).2,
    (chi101_chunk_004_root_3).2,
    (chi101_chunk_005_root_3).2,
    (chi101_chunk_006_root_3).2,
    (chi101_chunk_007_root_3).2,
    (chi101_chunk_008_root_3).2,
    (chi101_chunk_009_root_3).2,
    (chi101_chunk_010_root_3).2,
    (chi101_chunk_011_root_3).2,
    (chi101_chunk_012_root_3).2,
    (chi101_chunk_013_root_3).2,
    (chi101_chunk_014_root_3).2,
    (chi101_chunk_015_root_3).2,
    (chi101_chunk_016_root_3).2,
    (chi101_chunk_017_root_3).2,
    (chi101_chunk_018_root_3).2,
    (chi101_chunk_019_root_3).2,
    (chi101_chunk_020_root_3).2,
    (chi101_chunk_021_root_3).2,
    (chi101_chunk_022_root_3).2,
    (chi101_chunk_023_root_3).2,
    (chi101_chunk_024_root_3).2,
    (chi101_chunk_025_root_3).2,
    (chi101_chunk_026_root_3).2,
    (chi101_chunk_027_root_3).2,
    (chi101_chunk_028_root_3).2,
    (chi101_chunk_029_root_3).2,
    (chi101_chunk_030_root_3).2,
    (chi101_chunk_031_root_3).2,
    (chi101_chunk_032_root_3).2,
    (chi101_chunk_033_root_3).2,
    (chi101_chunk_034_root_3).2,
    (chi101_chunk_035_root_3).2,
    (chi101_chunk_036_root_3).2,
    (chi101_chunk_037_root_3).2,
    (chi101_chunk_038_root_3).2,
    (chi101_chunk_039_root_3).2,
    (chi101_chunk_040_root_3).2,
    (chi101_chunk_041_root_3).2,
    (chi101_chunk_042_root_3).2,
    (chi101_chunk_043_root_3).2,
    (chi101_chunk_044_root_3).2,
    (chi101_chunk_045_root_3).2,
    (chi101_chunk_046_root_3).2,
    (chi101_chunk_047_root_3).2,
    (chi101_chunk_048_root_3).2,
    (chi101_chunk_049_root_3).2,
    (chi101_chunk_050_root_3).2,
    (chi101_chunk_051_root_3).2,
    (chi101_chunk_052_root_3).2,
    (chi101_chunk_053_root_3).2,
    (chi101_chunk_054_root_3).2,
    (chi101_chunk_055_root_3).2,
    (chi101_chunk_056_root_3).2,
    (chi101_chunk_057_root_3).2,
    (chi101_chunk_058_root_3).2,
    (chi101_chunk_059_root_3).2,
    (chi101_chunk_060_root_3).2,
    (chi101_chunk_061_root_3).2,
    (chi101_chunk_062_root_3).2,
    (chi101_chunk_063_root_3).2,
    (chi101_chunk_064_root_3).2,
    (chi101_chunk_065_root_3).2,
    (chi101_chunk_066_root_3).2,
    (chi101_chunk_067_root_3).2,
    (chi101_chunk_068_root_3).2,
    (chi101_chunk_069_root_3).2,
    (chi101_chunk_070_root_3).2,
    (chi101_chunk_071_root_3).2,
    (chi101_chunk_072_root_3).2,
    (chi101_chunk_073_root_3).2,
    (chi101_chunk_074_root_3).2,
    (chi101_chunk_075_root_3).2,
    (chi101_chunk_076_root_3).2,
    (chi101_chunk_077_root_3).2,
    (chi101_chunk_078_root_3).2,
    (chi101_chunk_079_root_3).2,
    (chi101_chunk_080_root_3).2,
    (chi101_chunk_081_root_3).2,
    (chi101_chunk_082_root_3).2,
    (chi101_chunk_083_root_3).2,
    (chi101_chunk_084_root_3).2,
    (chi101_chunk_085_root_3).2,
    (chi101_chunk_086_root_3).2,
    (chi101_chunk_087_root_3).2,
    (chi101_chunk_088_root_3).2,
    (chi101_chunk_089_root_3).2,
    (chi101_chunk_090_root_3).2,
    (chi101_chunk_091_root_3).2,
    (chi101_chunk_092_root_3).2,
    (chi101_chunk_093_root_3).2,
    (chi101_chunk_094_root_3).2,
    (chi101_chunk_095_root_3).2,
    (chi101_chunk_096_root_3).2,
    (chi101_chunk_097_root_3).2,
    (chi101_chunk_098_root_3).2,
    (chi101_chunk_099_root_3).2,
    (chi101_chunk_100_root_3).2,
    (chi101_chunk_101_root_3).2,
    (chi101_chunk_102_root_3).2,
    (chi101_chunk_103_root_3).2,
    (chi101_chunk_104_root_3).2,
    (chi101_chunk_105_root_3).2,
    (chi101_chunk_106_root_3).2,
    (chi101_chunk_107_root_3).2,
    (chi101_chunk_108_root_3).2,
    (chi101_chunk_109_root_3).2,
    (chi101_chunk_110_root_3).2,
    (chi101_chunk_111_root_3).2,
    (chi101_chunk_112_root_3).2,
    (chi101_chunk_113_root_3).2,
    (chi101_chunk_114_root_3).2,
    (chi101_chunk_115_root_3).2,
    (chi101_chunk_116_root_3).2,
    (chi101_chunk_117_root_3).2,
    (chi101_chunk_118_root_3).2,
    (chi101_chunk_119_root_3).2,
    (chi101_chunk_120_root_3).2,
    (chi101_chunk_121_root_3).2,
    (chi101_chunk_122_root_3).2,
    (chi101_chunk_123_root_3).2,
    (chi101_chunk_124_root_3).2,
    (chi101_chunk_125_root_3).2,
    (chi101_chunk_126_root_3).2,
    (chi101_chunk_127_root_3).2,
    (chi101_chunk_128_root_3).2,
    (chi101_chunk_129_root_3).2,
    (chi101_chunk_130_root_3).2,
    (chi101_chunk_131_root_3).2,
    (chi101_chunk_132_root_3).2,
    (chi101_chunk_133_root_3).2,
    (chi101_chunk_134_root_3).2,
    (chi101_chunk_135_root_3).2,
    (chi101_chunk_136_root_3).2,
    (chi101_chunk_137_root_3).2,
    (chi101_chunk_138_root_3).2,
    (chi101_chunk_139_root_3).2,
    (chi101_chunk_140_root_3).2,
    (chi101_chunk_141_root_3).2,
    (chi101_chunk_142_root_3).2,
    (chi101_chunk_143_root_3).2,
    (chi101_chunk_144_root_3).2,
    (chi101_chunk_145_root_3).2,
    (chi101_chunk_146_root_3).2,
    (chi101_chunk_147_root_3).2,
    (chi101_chunk_148_root_3).2,
    (chi101_chunk_149_root_3).2,
    (chi101_chunk_150_root_3).2,
    (chi101_chunk_151_root_3).2,
    (chi101_chunk_152_root_3).2,
    (chi101_chunk_153_root_3).2,
    (chi101_chunk_154_root_3).2,
    (chi101_chunk_155_root_3).2,
    (chi101_chunk_156_root_3).2,
    (chi101_chunk_157_root_3).2]
  norm_num

theorem chi101_even_3 :
    Even (chi101_data.countP (fun p => decide (intFactorNumerator p.1 p.2 root3Lower < 0))) := by
  rw [chi101_count_3]
  decide


/-- The actual recovered chi110 ring-of-integers product is totally positive. -/
theorem chi110_integral_isTotallyPositive :
    New.IsTotallyPositive (chi110_integral : K28Cubic.K) := by
  unfold chi110_integral
  apply integralProduct_isTotallyPositive_of_generated_certificate
  · exact chi110_endpoint_1
  · exact chi110_endpoint_2
  · exact chi110_endpoint_3
  · exact chi110_even_1
  · exact chi110_even_2
  · exact chi110_even_3


/-- The actual recovered chi101 ring-of-integers product is totally positive. -/
theorem chi101_integral_isTotallyPositive :
    New.IsTotallyPositive (chi101_integral : K28Cubic.K) := by
  unfold chi101_integral
  apply integralProduct_isTotallyPositive_of_generated_certificate
  · exact chi101_endpoint_1
  · exact chi101_endpoint_2
  · exact chi101_endpoint_3
  · exact chi101_even_1
  · exact chi101_even_2
  · exact chi101_even_3



end
end Elkies28.K28PositivityPrototype


#print axioms Elkies28.K28PositivityPrototype.chi110_integral_isTotallyPositive
#print axioms Elkies28.K28PositivityPrototype.chi101_integral_isTotallyPositive
