import K28KummerArtinBridge

/-!
# Residue certificates for quadratic Frobenius evaluation

A nonsquare residue at an odd finite place is a nonsquare in the completion.
Together with the uniformizer Hilbert-symbol formula this evaluates the
quadratic class character without enumerating a large support product.
-/

open NumberField IsDedekindDomain

namespace Elkies28.BigFrobenius

noncomputable section

-- Keep the ambient logarithm instances unchanged.
open New WithZero

variable {K : Type} [Field K] [NumberField K] [Algebra K Ω]

/-- A square root of an algebraic integer in a completion is integral. -/
theorem mem_locInt_of_sq_eq_algebraMap (v : FinPlace K) (x : 𝓞 K)
    {y : LocField v}
    (hy : algebraMap K (LocField v) (x : K) = y ^ 2) : y ∈ LocInt v := by
  rw [mem_LocInt, ← pow_le_one_iff (two_ne_zero : (2 : ℕ) ≠ 0), ← map_pow, ← hy,
    v_algebraMap_eq_intValuation]
  exact v.intValuation_le_one x

/-- Reduction modulo a finite place takes a completed square of an algebraic
integer to a square in its residue field. -/
theorem isSquare_residue_of_isSquare_algebraMap (v : FinPlace K) (x : 𝓞 K)
    (hx : IsSquare (algebraMap K (LocField v) (x : K))) :
    IsSquare (algebraMap (𝓞 K) (ResField v) x) := by
  rw [isSquare_iff_exists_sq] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  let yi : LocInt v := ⟨y, mem_locInt_of_sq_eq_algebraMap v x hy⟩
  let xi : LocInt v := ⟨algebraMap K (LocField v) (x : K), by
    rw [mem_LocInt, v_algebraMap_eq_intValuation]
    exact v.intValuation_le_one x⟩
  refine ⟨IsLocalRing.residue (LocInt v) yi, ?_⟩
  have hxy : xi = yi ^ 2 := by
    apply Subtype.ext
    exact hy
  change algebraMap (𝓞 K) (ResField v) x = _
  rw [← map_pow, ← hxy]
  rfl

/-- Contrapositive residue certificate: nonsquare modulo `v` implies
nonsquare in the completion. -/
theorem not_isSquare_algebraMap_of_not_isSquare_residue (v : FinPlace K) (x : 𝓞 K)
    (hx : ¬ IsSquare (algebraMap (𝓞 K) (ResField v) x)) :
    ¬ IsSquare (algebraMap K (LocField v) (x : K)) :=
  fun h => hx (isSquare_residue_of_isSquare_algebraMap v x h)

/-- The uniformizer Hilbert symbol is nontrivial for an even-valuation
algebraic integer with nonsquare residue at an odd place. -/
theorem hilbertSymbol_uniformizer_ne_one_of_not_isSquare_residue
    (v : FinPlace K) (a : Kˣ) (x : 𝓞 K) (hax : a.val = (x : K))
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (ha : Even (v.valuation K a.val).log)
    (hx : ¬ IsSquare (algebraMap (𝓞 K) (ResField v) x)) :
    hilbertSymbol v a (uniformizer v) ≠ 1 := by
  intro h
  have hs := (hilbertSymbol_uniformizer_eq_one_iff h2 ha).1 h
  rw [hax] at hs
  exact hx (isSquare_residue_of_isSquare_algebraMap v x hs)

/-- A nonsquare residue also evaluates the ordinary quadratic class character
on the class of the prime to the nontrivial `ZMod 2` bit. -/
theorem quadClassCharacter_classGroupMk_eq_one_of_not_isSquare_residue
    (S : Set (FinPlace K)) (a : Kˣ)
    (ha : IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap K (LocField v) a.val))
    (v : FinPlace K) (x : 𝓞 K) (hax : a.val = (x : K))
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (hval : Even (v.valuation K a.val).log)
    (hx : ¬ IsSquare (algebraMap (𝓞 K) (ResField v) x)) :
    Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq v.classGroupMk =
      Multiplicative.ofAdd 1 := by
  rw [Elkies28.KummerArtinBridge.quadClassCharacter,
    Elkies28.KummerArtinBridge.quadraticClassCharacter_classGroupMk]
  let q := Elkies28.KummerArtinBridge.quadraticIdeleCharacter
    (quadQZChar a) (Elkies28.KummerArtinBridge.two_nsmul_quadQZChar_apply a)
    (locIdele v (uniformizer v))
  have hq : q ≠ 1 := by
    intro hq
    apply hilbertSymbol_uniformizer_ne_one_of_not_isSquare_residue v a x hax h2 hval hx
    rw [hilbertSymbol_eq_one_iff, ← artinMap_locIdele,
      ← Elkies28.KummerArtinBridge.quadraticIdeleCharacter_eq_one_iff]
    exact hq
  have hb : q.toAdd = 1 := by
    have h0 : q.toAdd ≠ 0 := by
      intro h0
      apply hq
      change Multiplicative.ofAdd q.toAdd = Multiplicative.ofAdd 0
      rw [h0]
    generalize q.toAdd = b at h0 ⊢
    fin_cases b
    · exact (h0 rfl).elim
    · rfl
  change Multiplicative.ofAdd q.toAdd = Multiplicative.ofAdd 1
  rw [hb]

/-- Membership in the maximal ideal bounds the completed valuation. -/
theorem valued_algebraMap_sub_one_le_exp_neg_of_mem_pow
    (v : FinPlace K) (x : 𝓞 K) (n : ℕ)
    (hx : x - 1 ∈ v.asIdeal ^ n) :
    Valued.v (algebraMap K (LocField v) (x : K) - 1) ≤ exp (-(n : ℤ)) := by
  have heq : algebraMap K (LocField v) (x : K) - 1 =
      algebraMap K (LocField v) ((x - 1 : 𝓞 K) : K) := by simp
  rw [heq, v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
  exact (v.intValuation_le_pow_iff_mem (x - 1) n).mpr hx

/-- At an odd place, congruence to one modulo the maximal ideal gives a
completed square by Hensel's criterion. -/
theorem isSquare_algebraMap_of_mem_pow_of_odd
    (v : FinPlace K) (h2 : (2 : 𝓞 K) ∉ v.asIdeal)
    (x : 𝓞 K) (n : ℕ) (hn : 1 ≤ n)
    (hx : x - 1 ∈ v.asIdeal ^ n) :
    IsSquare (algebraMap K (LocField v) (x : K)) :=
  New.isSquare_of_v_sub_one_lt_one h2
    ((valued_algebraMap_sub_one_le_exp_neg_of_mem_pow v x n hx).trans_lt (by
      rw [← exp_zero, exp_lt_exp]
      omega))

/-- If multiplication by an integer square makes the residue one, the original
integer is a square in the completion.  A modular square root and its modular
inverse provide this compact certificate. -/
theorem isSquare_algebraMap_of_residue_mul_int_sq_eq_one
    (v : FinPlace K) (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (x : 𝓞 K) (t : ℤ)
    (hst : algebraMap (𝓞 K) (ResField v) x *
      (algebraMap ℤ (ResField v) t) ^ 2 = 1) :
    IsSquare (algebraMap K (LocField v) (x : K)) := by
  let y : 𝓞 K := x * (algebraMap ℤ (𝓞 K) t) ^ 2
  have htmem : algebraMap ℤ (𝓞 K) t ∉ v.asIdeal := by
    intro hm
    have ht0 := (New.algebraMap_ResField_eq_zero).2 hm
    rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 K) (ResField v) t] at ht0
    rw [ht0] at hst
    simp at hst
  have hm : y - 1 ∈ v.asIdeal := by
    apply (New.algebraMap_ResField_eq_zero).1
    simpa [y, IsScalarTower.algebraMap_apply, sub_eq_zero] using hst
  have hy := isSquare_algebraMap_of_mem_pow_of_odd v h2 y 1 (by omega) (by
    simpa using hm)
  rw [isSquare_iff_exists_sq] at hy ⊢
  obtain ⟨z, hz⟩ := hy
  have ht : algebraMap K (LocField v) (algebraMap ℤ K t) ≠ 0 := by
    intro hzero
    have hv := New.v_algebraMap_eq_one (w := v) htmem
    change Valued.v (algebraMap K (LocField v) (algebraMap ℤ K t)) = 1 at hv
    rw [hzero] at hv
    simp at hv
  refine ⟨z / algebraMap K (LocField v) (algebraMap ℤ K t), ?_⟩
  dsimp [y] at hz
  simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at hz
  field_simp [ht]
  exact hz

/-- A completed square gives trivial uniformizer Hilbert symbol and hence the
zero quadratic class-character bit. -/
theorem quadClassCharacter_classGroupMk_eq_zero_of_isSquare_residue
    (S : Set (FinPlace K)) (a : Kˣ)
    (ha : IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 K) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation K a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap K (LocField v) a.val))
    (v : FinPlace K) (x : 𝓞 K) (hax : a.val = (x : K))
    (h2 : (2 : 𝓞 K) ∉ v.asIdeal) (hval : Even (v.valuation K a.val).log)
    (t : ℤ)
    (hst : algebraMap (𝓞 K) (ResField v) x *
      (algebraMap ℤ (ResField v) t) ^ 2 = 1) :
    Elkies28.KummerArtinBridge.quadClassCharacter S a ha hodd heven hsq v.classGroupMk =
      Multiplicative.ofAdd 0 := by
  rw [Elkies28.KummerArtinBridge.quadClassCharacter,
    Elkies28.KummerArtinBridge.quadraticClassCharacter_classGroupMk]
  have hxloc : IsSquare (algebraMap K (LocField v) (x : K)) :=
    isSquare_algebraMap_of_residue_mul_int_sq_eq_one v h2 x t hst
  rw [← hax] at hxloc
  have hh : hilbertSymbol v a (uniformizer v) = 1 :=
    (hilbertSymbol_uniformizer_eq_one_iff h2 hval).2 hxloc
  have hq : Elkies28.KummerArtinBridge.quadraticIdeleCharacter
      (quadQZChar a) (Elkies28.KummerArtinBridge.two_nsmul_quadQZChar_apply a)
      (locIdele v (uniformizer v)) = 1 := by
    rw [Elkies28.KummerArtinBridge.quadraticIdeleCharacter_eq_one_iff, New.artinMap_locIdele]
    exact (New.hilbertSymbol_eq_one_iff v a (uniformizer v)).1 hh
  exact hq

#print axioms Elkies28.BigFrobenius.quadClassCharacter_classGroupMk_eq_one_of_not_isSquare_residue
#print axioms Elkies28.BigFrobenius.isSquare_algebraMap_of_residue_mul_int_sq_eq_one
#print axioms Elkies28.BigFrobenius.quadClassCharacter_classGroupMk_eq_zero_of_isSquare_residue

#print axioms Elkies28.BigFrobenius.mem_locInt_of_sq_eq_algebraMap
#print axioms Elkies28.BigFrobenius.isSquare_residue_of_isSquare_algebraMap
#print axioms Elkies28.BigFrobenius.not_isSquare_algebraMap_of_not_isSquare_residue
#print axioms Elkies28.BigFrobenius.hilbertSymbol_uniformizer_ne_one_of_not_isSquare_residue

end

end Elkies28.BigFrobenius
