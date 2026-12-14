import K28QuadraticRepresentation
import K28QuadraticPositivity
import K28Audit.AxiomCheck

open scoped NumberField Classical
open New NumberField IsDedekindDomain QuotientGroup IntermediateField Module

noncomputable section

namespace K28Backward

set_option maxHeartbeats 1000000

/-- The quadratic Kummer character forces even valuations whenever inertia
acts trivially, at an arbitrary finite place.

If the extension above an odd finite place were ramified, normalizing the
radicand by an even power of a uniformizer produces a square root `β` of a
uniformizer. Tame inertia sends `β` to its other root `-β`, contradicting the
assumed inertia invariance. -/
theorem even_valuation_of_quadQZChar_inertia_le
    {K : Type} [Field K] [EmbeddedNumberField K]
    {A : New.ClosurePlace} {v : New.FinPlace K}
    (hA : New.IsPlaceOver A v)
    {a : Kˣ}
    (hinertia : New.inertiaGroup Gal(New.Ω/K) A ≤
      New.QZChar.ker (New.quadQZChar a)) :
    Even ((v.valuation K a.val).log) := by
  classical
  by_contra hn
  obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hn
  obtain ⟨π, hπ_val, -⟩ := hA.exists_uniformiser Gal(New.Ω/K)
  let u : Kˣ := a * π ^ (2 * k + 2)
  have ha_ne : v.valuation K a.val ≠ 0 := (Valuation.ne_zero_iff _).2 a.ne_zero
  have hu_val : v.valuation K u.val = WithZero.exp (-1) := by
    dsimp only [u]
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hπ_val,
      ← WithZero.exp_log ha_ne, ← WithZero.exp_zsmul, ← WithZero.exp_add, hk]
    congr 1
    ring
  have hu : IsUniformiser A u.val := hA.isUniformiser_iff.mpr hu_val
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K New.Ω a.val) (by norm_num : 0 < 2)
  let β : New.Ω := r * algebraMap K New.Ω π.val ^ (k + 1)
  have hβ_sq : β ^ 2 = algebraMap K New.Ω u.val := by
    dsimp only [β, u]
    rw [mul_pow, hr, ← zpow_natCast, ← zpow_mul,
      show (k + 1) * (2 : ℕ) = 2 * k + 2 by push_cast; ring,
      Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀]
  have hβ_ne : β ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by norm_num : 2 ≠ 0)] at hβ_sq
    exact u.ne_zero ((algebraMap K New.Ω).injective (by simpa using hβ_sq.symm))
  let F := New.fixedFieldOf (New.decompGroup Gal(New.Ω/K) A)
  let uF : Fˣ := u.map (algebraMap K F).toMonoidHom
  have huF_val : uF.val = algebraMap K F u.val := rfl
  have huF : IsUniformiser A uF.val := hA.isUniformiser_map_fixedFieldOf_decompGroup Gal(New.Ω/K) hu
  have hβ_sqF : β ^ 2 = algebraMap F New.Ω uF.val := by
    rw [huF_val, ← IsScalarTower.algebraMap_apply K F New.Ω (x := u.val)]
    exact hβ_sq
  obtain ⟨g, hg_mem, hgβ⟩ :=
    (hA.isLocalGalois_decompGroup Gal(New.Ω/K)).exists_inertia_smul_eq_of_pow_eq
      (x := β) (y := -β) huF (by norm_num : 0 < 2) hβ_sqF (by simp [hβ_sqF])
  have hg_global : (g : Gal(New.Ω/K)) ∈ New.inertiaGroup Gal(New.Ω/K) A :=
    ⟨g.property, hg_mem.2⟩
  have hg_r : (g : Gal(New.Ω/K)) • r = r := by
    by_contra hne
    have hzero : (New.quadQZChar a : Gal(New.Ω/K) → New.QZ) g = 0 :=
      (New.QZChar.mem_ker_iff _).1 (hinertia hg_global)
    rw [New.quadQZChar_apply_of_sq_eq hr, if_neg hne] at hzero
    have hone : (1 : ZMod 2) = 0 :=
      New.QZ.ofZMod_injective (hzero.trans (map_zero _).symm)
    exact one_ne_zero hone
  have hgβ_fix : (g : Gal(New.Ω/K)) • β = β := by
    dsimp only [β]
    change (g : Gal(New.Ω/K)) (r * algebraMap K New.Ω π.val ^ (k + 1)) = _
    change (g : Gal(New.Ω/K)) r = r at hg_r
    rw [map_mul, map_zpow₀, hg_r, AlgEquiv.commutes]
  exact hβ_ne (CharZero.neg_eq_self_iff.mp (hgβ.symm.trans hgβ_fix))

/-- At an odd ideal-class place, the Kummer quadratic field is ramified only
at places of odd valuation of its Kummer radicand. -/
theorem even_valuation_of_classCharacter
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ2 : κ ^ (2 : ℕ) = 1)
    {α : classQuadraticH κ} {a : Kˣ}
    (hα : α ^ (2 : ℕ) = algebraMap K (classQuadraticH κ) a.val)
    (hαtop : K⟮α⟯ = ⊤)
    {v : FinPlace K} (h2 : (2 : 𝓞 K) ∉ v.asIdeal) :
    Even ((v.valuation K a.val).log) := by
  apply even_valuation_of_quadQZChar_inertia_le v.isPlaceOver_placeOver
  rw [← galoisQZOfClassCharacter_eq_quadQZChar hκ2 hα hαtop]
  exact galoisQZOfClassCharacter_inertia κ v

/-- An ordinary quadratic class character has no ramification at any finite
place, including the dyadic places.  The ideal after taking half of its
Kummer radical's divisor need not be principal. -/
theorem even_valuation_of_classCharacter_all_places
    {K : Type} [Field K] [EmbeddedNumberField K]
    {κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ} (hκ2 : κ ^ (2 : ℕ) = 1)
    {α : classQuadraticH κ} {a : Kˣ}
    (hα : α ^ (2 : ℕ) = algebraMap K (classQuadraticH κ) a.val)
    (hαtop : K⟮α⟯ = ⊤) (v : FinPlace K) :
    Even ((v.valuation K a.val).log) := by
  apply even_valuation_of_quadQZChar_inertia_le v.isPlaceOver_placeOver
  rw [← galoisQZOfClassCharacter_eq_quadQZChar hκ2 hα hαtop]
  exact galoisQZOfClassCharacter_inertia κ v

#print sig even_valuation_of_quadQZChar_inertia_le
#print sig even_valuation_of_classCharacter
#print sig even_valuation_of_classCharacter_all_places
assert_axioms_only even_valuation_of_quadQZChar_inertia_le
assert_axioms_only even_valuation_of_classCharacter
assert_axioms_only even_valuation_of_classCharacter_all_places

end K28Backward
