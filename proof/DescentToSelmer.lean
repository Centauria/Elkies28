import LowerBoundLocal

open WeierstrassCurve

namespace ElkiesDescent

noncomputable section

variable {A M : Type*} [AddCommGroup A] [AddCommGroup M]
  [Module.Finite ℤ A] [Module (ZMod 2) M] [Fintype M]

/-- A finite-generation rank bound from any additive map whose kernel is `2A`.
The target is a finite F2-vector space; the image need not be all of it. -/
theorem finrank_le_finrank_zmod_two_of_ker_eq_two (f : A →+ M)
    (hf : ∀ x : A, f x = 0 ↔ ∃ y : A, y + y = x) :
    Module.finrank ℤ A ≤ Module.finrank (ZMod 2) M := by
  let φ := f.toIntLinearMap
  have hker : LinearMap.ker φ = LinearMap.range (LinearMap.lsmul ℤ A (2 : ℤ)) := by
    ext x
    change (f x = 0) ↔ ∃ y : A, (2 : ℤ) • y = x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (hf x).1 hx
      refine ⟨y, ?_⟩
      rw [ofNat_smul_eq_nsmul ℤ 2 y, two_nsmul y]
      exact hy
    · rintro ⟨y, hy⟩
      apply (hf x).2
      refine ⟨y, ?_⟩
      rw [← two_nsmul y, ← ofNat_smul_eq_nsmul ℤ 2 y]
      exact hy
  have hker' : (LinearMap.lsmul ℤ A (2 : ℤ)).range.toAddSubgroup =
      (LinearMap.ker φ).toAddSubgroup := congrArg (fun H : Submodule ℤ A => H.toAddSubgroup) hker.symm
  let e : ModN A 2 ≃+ (LinearMap.range φ) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker').trans φ.quotKerEquivRange.toAddEquiv
  have hc : Nat.card (ModN A 2) ≤ Nat.card M :=
    (Nat.card_le_card_of_injective e.toEquiv e.toEquiv.injective).trans
      (Nat.card_le_card_of_injective (LinearMap.range φ).subtype (LinearMap.range φ).subtype_injective)
  have hm : Nat.card M = 2 ^ Module.finrank (ZMod 2) M := by
    simpa using Module.natCard_eq_pow_finrank (K := ZMod 2) (V := M)
  rw [ModN.natCard_modN, hm] at hc
  have hp : 2 ^ Module.finrank ℤ A ≤
      2 ^ Module.finrank ℤ A * Nat.card (Submodule.torsionBy ℤ A ((2 : ℕ) : ℤ)) :=
    Nat.le_mul_of_pos_right _ Nat.card_pos
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (hp.trans hc)

end
end ElkiesDescent

namespace ElkiesDescent

noncomputable section Concrete

open WeierstrassCurve IsDedekindDomain

variable {F R : Type*} [Field F] [NumberField F] [DecidableEq F]
  {W : Affine F} [W.IsElliptic] [W.IsCharNeTwoNF]
  [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]

/-- Stoll's multiplicative descent map, transported to the additive closed Selmer group. -/
noncomputable def additiveMu (S : Set (HeightOneSpectrum R))
    (hW : ∀ v ∉ S, W.IsIntegralAt (v.valuation F))
    (hd : ∀ v ∉ S, v.valuation F W.f.discr = 1) :
    W.Point →+ Additive (W.selmerGroupA R S) where
  toFun P := ⟨Additive.ofMul (Affine.μ (W := W) (.ofAdd P)),
    W.range_μ_le_selmerGroupA R S hW hd ⟨.ofAdd P, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    exact map_one (Affine.μ (W := W))
  map_add' := by
    intro P Q
    apply Subtype.ext
    exact (Affine.μ (W := W)).map_mul _ _

/-!
This module gives the descent step from an elliptic curve's integer Mordell–Weil
rank to the finite closed Kummer/Selmer approximation, under the stated local
conditions.  It does not prove the Selmer-to-class-group inequality, construct the
kinetic cubic field of Elkies28, or discharge the class-group bound g ≤ 20.
-/
/-- Every element of the Selmer approximation has square one, hence it is an F2-module. -/
@[instance_reducible]
noncomputable def selmerZMod2Module (S : Set (HeightOneSpectrum R)) :
    Module (ZMod 2) (Additive (W.selmerGroupA R S)) :=
  AddCommGroup.zmodModule (n := 2) (G := Additive (W.selmerGroupA R S)) (fun x => by
    rw [two_nsmul]
    have hsquare : (Additive.toMul x) ^ 2 = 1 := by
      apply Subtype.ext
      simpa [pow_two] using
        (WeierstrassCurve.Affine.M.mul_self (W := W) (Additive.toMul x).1)
    simpa only [two_nsmul, ofMul_pow, ofMul_toMul, ofMul_one] using
      congrArg Additive.ofMul hsquare)

/-- The concrete descent inequality: the integer Mordell–Weil rank is bounded by the
F2-dimension of the finite closed Kummer/Selmer approximation. -/
theorem finrank_le_selmer_F2 (S : Set (HeightOneSpectrum R))
    (hW : ∀ v ∉ S, W.IsIntegralAt (v.valuation F))
    (hd : ∀ v ∉ S, v.valuation F W.f.discr = 1)
    (hS : S.Finite)
    [∀ (p : W.f.Factors), Finite (ClassGroup (W.ringOfIntegersFactor R p))]
    [∀ (p : W.f.Factors), IsMulFG (W.ringOfIntegersFactor R p)ˣ] :
    Module.finrank ℤ W.Point ≤
    letI : Module (ZMod 2) (Additive (W.selmerGroupA R S)) :=
      selmerZMod2Module (W := W) (R := R) S
    Module.finrank (ZMod 2) (Additive (W.selmerGroupA R S)) := by
  letI : Finite (W.selmerGroupA R S) := W.finite_selmerGroupA R S hS
  letI : Module (ZMod 2) (Additive (W.selmerGroupA R S)) :=
    selmerZMod2Module (W := W) (R := R) S
  letI : Fintype (W.selmerGroupA R S) := Fintype.ofFinite _
  letI : Module.Finite ℤ W.Point := Module.Finite.iff_addGroup_fg.mpr
    (WeierstrassCurve.Affine.fg_point_of_numberField (W := W))
  let φ := additiveMu (W := W) (R := R) S hW hd
  apply finrank_le_finrank_zmod_two_of_ker_eq_two φ
  intro P
  constructor
  · intro hP
    have hμ : Affine.μ (W := W) (.ofAdd P) = 1 := congrArg Subtype.val hP
    have hmem : Multiplicative.ofAdd P ∈
        (nsmulAddMonoidHom (α := W.Point) 2).range.toSubgroup := by
      rw [← Affine.ker_μ_eq (W := W)]
      exact hμ
    rw [Multiplicative.mem_toSubgroup, toAdd_ofAdd, AddMonoidHom.mem_range] at hmem
    obtain ⟨Q, hQ⟩ := hmem
    exact ⟨Q, by simpa only [nsmulAddMonoidHom_apply, two_nsmul] using hQ⟩
  · rintro ⟨Q, hQ⟩
    have hμ : Affine.μ (W := W) (.ofAdd P) = 1 := by
      rw [← MonoidHom.mem_ker, Affine.ker_μ_eq (W := W), Multiplicative.mem_toSubgroup,
        toAdd_ofAdd, AddMonoidHom.mem_range]
      exact ⟨Q, by simpa only [nsmulAddMonoidHom_apply, two_nsmul] using hQ⟩
    apply Subtype.ext
    exact hμ

#print axioms ElkiesDescent.finrank_le_finrank_zmod_two_of_ker_eq_two
#print axioms ElkiesDescent.finrank_le_selmer_F2

end Concrete
end ElkiesDescent
