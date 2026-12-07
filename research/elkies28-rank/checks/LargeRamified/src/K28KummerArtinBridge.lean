import K28LargeRamifiedClassCharacter
import LowerBoundLocal
import Lib.ClassField.Global.QuadraticHeckeFamily

open scoped nonZeroDivisors
open NumberField IsDedekindDomain

namespace Elkies28.KummerArtinBridge

noncomputable section

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- Descend a character of the ordinary ideal class group to the `S`-integer
class group.  The necessary and sufficient extra condition on the generators
used below is precisely that the primes in `S` have trivial character. -/
def descendExtended (S : Set (HeightOneSpectrum R))
    (κ : ClassGroup R →* Multiplicative (ZMod 2))
    (hS : ∀ v : HeightOneSpectrum R, v ∈ S → κ v.classGroupMk = 1) :
    ClassGroup (S.integer K) →* Multiplicative (ZMod 2) :=
  (ClassGroup.extendedHom R (S.integer K)).liftOfSurjective
    (SInteger.extendedHom_surjective K S) ⟨κ, by
      rw [SInteger.ker_extendedHom]
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hS v hv⟩

@[simp] lemma descendExtended_extendedHom (S : Set (HeightOneSpectrum R))
    (κ : ClassGroup R →* Multiplicative (ZMod 2))
    (hS : ∀ v : HeightOneSpectrum R, v ∈ S → κ v.classGroupMk = 1)
    (c : ClassGroup R) :
    descendExtended (K := K) S κ hS (ClassGroup.extendedHom R (S.integer K) c) = κ c := by
  apply MonoidHom.liftOfRightInverse_comp_apply

/-- Turn a character of the ideal class group into a character of invertible
fractional ideals.  This is the inverse of `Elkies28.classGroupChar`. -/
def fractionalIdealCharacter (κ : ClassGroup R →* Multiplicative (ZMod 2)) :
    (FractionalIdeal R⁰ K)ˣ →* Multiplicative (ZMod 2) :=
  κ.comp ((ClassGroup.equiv K).symm.toMonoidHom.comp
    (QuotientGroup.mk' (toPrincipalIdeal R K).range))

lemma fractionalIdealCharacter_principal
    (κ : ClassGroup R →* Multiplicative (ZMod 2)) :
    (toPrincipalIdeal R K).range ≤ (fractionalIdealCharacter κ).ker := by
  intro I hI
  simp only [MonoidHom.mem_ker, fractionalIdealCharacter, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff I).mpr hI]
  simp

@[simp] lemma fractionalIdealCharacter_apply
    (κ : ClassGroup R →* Multiplicative (ZMod 2)) (I : (FractionalIdeal R⁰ K)ˣ) :
    fractionalIdealCharacter κ I = κ (ClassGroup.mk K I) := rfl

/-- The round trip through `classGroupChar` is definitionally the original
character on every class; no additional principal-ideal hypothesis is needed. -/
lemma classGroupChar_fractionalIdealCharacter
    (κ : ClassGroup R →* Multiplicative (ZMod 2)) :
    Elkies28.classGroupChar (fractionalIdealCharacter (K := K) κ)
      (fractionalIdealCharacter_principal (K := K) κ) = κ := by
  ext c
  obtain ⟨q, rfl⟩ := (ClassGroup.equiv K).symm.surjective c
  obtain ⟨I, rfl⟩ := QuotientGroup.mk'_surjective (toPrincipalIdeal R K).range q
  simp [Elkies28.classGroupChar, fractionalIdealCharacter]

lemma classGroupChar_fractionalIdealCharacter_apply
    (κ : ClassGroup R →* Multiplicative (ZMod 2)) (c : ClassGroup R) :
    Elkies28.classGroupChar (fractionalIdealCharacter (K := K) κ)
      (fractionalIdealCharacter_principal (K := K) κ) c = κ c := by
  rw [classGroupChar_fractionalIdealCharacter]

/-- A class character as a linear functional on the class group modulo squares. -/
def localizedClassGroupFunctional (κ : ClassGroup R →* Multiplicative (ZMod 2)) :
    (Additive (ClassGroup R) ⧸
      (TwoRankQuotient.twoMap (Additive (ClassGroup R))).range) →ₗ[ZMod 2] ZMod 2 :=
  Elkies28.classGroupFunctional (K := K) (fractionalIdealCharacter (K := K) κ)
    (fractionalIdealCharacter_principal (K := K) κ)

lemma localizedClassGroupFunctional_modTwoQuot
    (κ : ClassGroup R →* Multiplicative (ZMod 2)) (c : ClassGroup R) :
    localizedClassGroupFunctional (K := K) κ
      (ClassRankMatrix.modTwoQuot (Additive (ClassGroup R)) (Additive.ofMul c)) =
        Multiplicative.toAdd (κ c) := by
  rw [localizedClassGroupFunctional, Elkies28.classGroupFunctional_modTwoQuot,
    classGroupChar_fractionalIdealCharacter_apply]

section QuadraticArtin

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Exponent two for a `ℚ/ℤ`-valued character descends to its abelian lift. -/
lemma two_nsmul_abelianLift (χ : New.QZChar G) (h2 : ∀ g, 2 • χ.val g = 0)
    (q : Additive (TopologicalAbelianization G)) :
    2 • (New.QZChar.abelianLift χ).toAdditiveLeft q = 0 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q.toMul
  exact h2 g

/-- The chosen `ZMod 2` value lifting one value of an exponent-two character. -/
private noncomputable def quadraticValue (χ : New.QZChar G) (h2 : ∀ g, 2 • χ.val g = 0)
    (q : Additive (TopologicalAbelianization G)) : ZMod 2 :=
  (New.QZ.exists_ofZMod (two_nsmul_abelianLift χ h2 q)).choose

private lemma ofZMod_quadraticValue (χ : New.QZChar G) (h2 : ∀ g, 2 • χ.val g = 0)
    (q : Additive (TopologicalAbelianization G)) :
    New.QZ.ofZMod 2 (quadraticValue χ h2 q) =
      (New.QZChar.abelianLift χ).toAdditiveLeft q :=
  (New.QZ.exists_ofZMod (two_nsmul_abelianLift χ h2 q)).choose_spec

/-- Choose the `ZMod 2`-valued lift of an exponent-two `ℚ/ℤ` character. -/
noncomputable def quadraticAbelianCharacter (χ : New.QZChar G) (h2 : ∀ g, 2 • χ.val g = 0) :
    Additive (TopologicalAbelianization G) →+ ZMod 2 where
  toFun := quadraticValue χ h2
  map_zero' := by
    apply New.QZ.ofZMod_injective (n := 2)
    rw [map_zero, ofZMod_quadraticValue, map_zero]
  map_add' q q' := by
    apply New.QZ.ofZMod_injective (n := 2)
    rw [map_add, ofZMod_quadraticValue, ofZMod_quadraticValue, ofZMod_quadraticValue, map_add]

lemma ofZMod_comp_quadraticAbelianCharacter (χ : New.QZChar G)
    (h2 : ∀ g, 2 • χ.val g = 0) :
    (New.QZ.ofZMod 2).comp (quadraticAbelianCharacter χ h2) =
      (New.QZChar.abelianLift χ).toAdditiveLeft := by
  apply AddMonoidHom.ext
  intro q
  exact ofZMod_quadraticValue χ h2 q

end QuadraticArtin

section IdeleClass

variable {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Field F] [NumberField F] [Algebra F New.Ω] [MulSemiringAction G New.Ω]
  [New.IsProGalois G F New.Ω]

/-- The finite-idele to ordinary-class-group map.  This is kept local to avoid
importing the analytic quadratic backward-construction files. -/
noncomputable def ideleClassHom (F : Type) [Field F] [NumberField F] :
    (New.𝔸f F)ˣ →* ClassGroup (𝓞 F) :=
  (ClassGroup.mk F).comp (New.exists_idele_divisor_hom (K := F)).choose

lemma ideleClassHom_ker (F : Type) [Field F] [NumberField F] :
    (ideleClassHom F).ker = New.principalIdele.range ⊔ New.idelesUnitOff ∅ := by
  let d := (New.exists_idele_divisor_hom (K := F)).choose
  have hd_ker := (New.exists_idele_divisor_hom (K := F)).choose_spec.2.1
  have hd_principal := (New.exists_idele_divisor_hom (K := F)).choose_spec.2.2.2
  have hmk (I : (FractionalIdeal (nonZeroDivisors (𝓞 F)) F)ˣ) :
      (ClassGroup.mk F) I = 1 ↔ I ∈ (toPrincipalIdeal (𝓞 F) F).range := by
    rw [← (ClassGroup.equiv F).map_eq_one_iff, ClassGroup.equiv_mk]
    simpa [FractionalIdeal.canonicalEquiv_self] using
      (QuotientGroup.eq_one_iff (N := (toPrincipalIdeal (𝓞 F) F).range) I)
  ext a
  change (ClassGroup.mk F) (d a) = 1 ↔ a ∈ _
  rw [hmk, Subgroup.mem_sup]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨New.principalIdele x, ⟨x, rfl⟩,
      (New.principalIdele x)⁻¹ * a, ?_, by group⟩
    rw [← hd_ker, MonoidHom.mem_ker, map_mul, map_inv, hd_principal, hx, inv_mul_cancel]
  · rintro ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩
    refine ⟨x, ?_⟩
    rw [map_mul, hd_principal]
    have hdu : d u = 1 := by
      rw [← MonoidHom.mem_ker, hd_ker]
      exact hu
    rw [hdu, mul_one]

lemma ideleClassHom_uniformizer (F : Type) [Field F] [NumberField F]
    (v : New.FinPlace F) :
    ideleClassHom F (New.locIdele v (New.uniformizer v)) = v.classGroupMk := by
  simp [ideleClassHom, (New.exists_idele_divisor_hom (K := F)).choose_spec.2.2.1 v,
    IsDedekindDomain.HeightOneSpectrum.classGroupMk]

lemma ideleClassHom_surjective (F : Type) [Field F] [NumberField F] :
    Function.Surjective (ideleClassHom F) := by
  have hgen : Subgroup.closure
      (HeightOneSpectrum.classGroupMk '' (Set.univ : Set (New.FinPlace F))) ≤
      (ideleClassHom F).range := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨v, _, rfl⟩
    exact ⟨New.locIdele v (New.uniformizer v), ideleClassHom_uniformizer F v⟩
  intro C
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective C
  have hc : ClassGroup.mk0 J ∈ Subgroup.closure
      (HeightOneSpectrum.classGroupMk '' (Set.univ : Set (New.FinPlace F))) := by
    rw [← ClassGroup.mk_mk0 F]
    apply FractionalIdeal.mk_mem_closure_of_count_eq_zero (T := Set.univ)
    intro v hv
    exact (hv (Set.mem_univ v)).elim
  exact hgen hc

/-- The idele character obtained by converting an exponent-two Galois character
to `ZMod 2` and composing with the global Artin map. -/
noncomputable def quadraticIdeleCharacter (χ : New.QZChar G) (h2 : ∀ g, 2 • χ.val g = 0) :
    (New.𝔸f F)ˣ →* Multiplicative (ZMod 2) :=
  (quadraticAbelianCharacter χ h2).toMultiplicative.comp (New.artinMap G)

lemma ofZMod_quadraticIdeleCharacter (χ : New.QZChar G) (h2 : ∀ g, 2 • χ.val g = 0)
    (a : (New.𝔸f F)ˣ) :
    Multiplicative.ofAdd (New.QZ.ofZMod 2 (quadraticIdeleCharacter χ h2 a).toAdd) =
      New.QZChar.abelianLift χ (New.artinMap G a) := by
  exact DFunLike.congr_fun (ofZMod_comp_quadraticAbelianCharacter χ h2)
    (Additive.ofMul (New.artinMap G a))

/-- Exact values are preserved by the quadratic `QZ`/`ZMod 2` conversion. -/
lemma quadraticIdeleCharacter_eq_iff (χ : New.QZChar G) (h2 : ∀ g, 2 • χ.val g = 0)
    (a : (New.𝔸f F)ˣ) (b : ZMod 2) :
    quadraticIdeleCharacter χ h2 a = Multiplicative.ofAdd b ↔
      New.QZChar.abelianLift χ (New.artinMap G a) =
        Multiplicative.ofAdd (New.QZ.ofZMod 2 b) := by
  constructor
  · intro h
    rw [← ofZMod_quadraticIdeleCharacter χ h2 a, h]
    rfl
  · intro h
    change Multiplicative.ofAdd (quadraticIdeleCharacter χ h2 a).toAdd =
      Multiplicative.ofAdd b
    apply Multiplicative.ofAdd.injective
    apply New.QZ.ofZMod_injective (n := 2)
    exact (congrArg Multiplicative.toAdd (ofZMod_quadraticIdeleCharacter χ h2 a)).trans
      (congrArg Multiplicative.toAdd h)

lemma quadraticIdeleCharacter_eq_one_iff (χ : New.QZChar G)
    (h2 : ∀ g, 2 • χ.val g = 0) (a : (New.𝔸f F)ˣ) :
    quadraticIdeleCharacter χ h2 a = 1 ↔
      New.QZChar.abelianLift χ (New.artinMap G a) = 1 := by
  simpa using quadraticIdeleCharacter_eq_iff χ h2 a 0

lemma quadraticIdeleCharacter_principal (χ : New.QZChar G)
    (h2 : ∀ g, 2 • χ.val g = 0)
    (h_conj : ∀ c : G, New.IsComplexConj c → χ.val c = 0) (x : Fˣ) :
    quadraticIdeleCharacter (F := F) χ h2 (New.principalIdele x) = 1 := by
  rw [quadraticIdeleCharacter_eq_one_iff]
  exact New.abelianLift_artinMap_principalIdele_eq_one χ x h_conj

lemma quadraticIdeleCharacter_units (χ : New.QZChar G)
    (h2 : ∀ g, 2 • χ.val g = 0)
    (h_inertia : ∀ (v : New.FinPlace F) (A : New.ClosurePlace),
      New.IsPlaceOver A v → New.inertiaGroup G A ≤ New.QZChar.ker χ)
    {a : (New.𝔸f F)ˣ} (ha : a ∈ New.idelesUnitOff (∅ : Set (New.FinPlace F))) :
    quadraticIdeleCharacter χ h2 a = 1 := by
  rw [quadraticIdeleCharacter_eq_one_iff, New.abelianLift_artinMap_eq_finprod]
  apply finprod_eq_one_of_forall_eq_one
  intro v
  exact (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le χ).2
    (h_inertia v (New.placeOver v) v.isPlaceOver_placeOver) _
    (New.mem_idelesUnitOff.1 ha v (by simp))

/-- Descend an idele character through `ideleClassHom`. -/
noncomputable def ordinaryClassCharacter (θ : (New.𝔸f F)ˣ →* Multiplicative (ZMod 2))
    (hθ : (ideleClassHom F).ker ≤ θ.ker) : ClassGroup (𝓞 F) →* Multiplicative (ZMod 2) :=
  (ideleClassHom F).liftOfSurjective (ideleClassHom_surjective F) ⟨θ, hθ⟩

@[simp] lemma ordinaryClassCharacter_ideleClassHom
    (θ : (New.𝔸f F)ˣ →* Multiplicative (ZMod 2))
    (hθ : (ideleClassHom F).ker ≤ θ.ker) (a : (New.𝔸f F)ˣ) :
    ordinaryClassCharacter θ hθ (ideleClassHom F a) = θ a := by
  apply MonoidHom.liftOfRightInverse_comp_apply

/-- Artin reciprocity plus inertia triviality gives a character of the ordinary
ideal class group. -/
noncomputable def quadraticClassCharacter (χ : New.QZChar G)
    (h2 : ∀ g, 2 • χ.val g = 0)
    (h_conj : ∀ c : G, New.IsComplexConj c → χ.val c = 0)
    (h_inertia : ∀ (v : New.FinPlace F) (A : New.ClosurePlace),
      New.IsPlaceOver A v → New.inertiaGroup G A ≤ New.QZChar.ker χ) :
    ClassGroup (𝓞 F) →* Multiplicative (ZMod 2) :=
  ordinaryClassCharacter (quadraticIdeleCharacter χ h2) (by
    rw [ideleClassHom_ker]
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact quadraticIdeleCharacter_principal χ h2 h_conj x
    · intro a ha
      exact quadraticIdeleCharacter_units χ h2 h_inertia ha)

lemma quadraticClassCharacter_classGroupMk (χ : New.QZChar G)
    (h2 : ∀ g, 2 • χ.val g = 0)
    (h_conj : ∀ c : G, New.IsComplexConj c → χ.val c = 0)
    (h_inertia : ∀ (v : New.FinPlace F) (A : New.ClosurePlace),
      New.IsPlaceOver A v → New.inertiaGroup G A ≤ New.QZChar.ker χ)
    (v : New.FinPlace F) :
    quadraticClassCharacter (F := F) χ h2 h_conj h_inertia v.classGroupMk =
      quadraticIdeleCharacter χ h2 (New.locIdele v (New.uniformizer v)) := by
  rw [← ideleClassHom_uniformizer F v, quadraticClassCharacter,
    ordinaryClassCharacter_ideleClassHom]

/-- Frobenius evaluation interface for the large-prime `110`/`101` certificates. -/
lemma quadraticClassCharacter_classGroupMk_eq_ofAdd (χ : New.QZChar G)
    (h2 : ∀ g, 2 • χ.val g = 0)
    (h_conj : ∀ c : G, New.IsComplexConj c → χ.val c = 0)
    (h_inertia : ∀ (v : New.FinPlace F) (A : New.ClosurePlace),
      New.IsPlaceOver A v → New.inertiaGroup G A ≤ New.QZChar.ker χ)
    (v : New.FinPlace F) (φ : G)
    (hsym : New.artinMap G (New.locIdele v (New.uniformizer v)) =
      ((φ⁻¹ : G) : TopologicalAbelianization G))
    {b : ZMod 2} (hb : χ.val φ = New.QZ.ofZMod 2 b) :
    quadraticClassCharacter (F := F) χ h2 h_conj h_inertia v.classGroupMk =
      Multiplicative.ofAdd b := by
  rw [quadraticClassCharacter_classGroupMk]
  apply (quadraticIdeleCharacter_eq_iff χ h2 _ b).2
  rw [hsym, New.QZChar.abelianLift_mk]
  have hxx : χ.val φ + χ.val φ = 0 := by
    simpa [two_nsmul] using h2 φ
  have hinv_neg : χ.val φ⁻¹ = -χ.val φ := by
    exact congrArg Multiplicative.toAdd (map_inv (New.QZChar.toHom χ) φ)
  have hinv : χ.val φ⁻¹ = χ.val φ :=
    hinv_neg.trans (neg_eq_of_add_eq_zero_left hxx)
  rw [hinv, hb]

end IdeleClass

section QuadraticKummer

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma two_nsmul_quadQZChar_apply (a : Fˣ) (g : Gal(New.Ω/F)) :
    2 • (New.quadQZChar a).val g = 0 := by
  exact congrFun (congrArg Subtype.val (New.two_nsmul_quadQZChar a)) g

/-- A local square makes every local quadratic Hilbert symbol trivial, hence
kills inertia, including at dyadic places. -/
lemma inertiaGroup_le_ker_quadQZChar_of_isSquare_loc {v : New.FinPlace F} {a : Fˣ}
    (ha : IsSquare (algebraMap F (New.LocField v) a.val))
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v) :
    New.inertiaGroup Gal(New.Ω/F) A ≤ New.QZChar.ker (New.quadQZChar a) := by
  apply (hA.artinAt_units_trivial_iff_inertiaGroup_le (New.quadQZChar a)).1
  intro b _
  exact (New.hilbertSymbol_eq_one_iff v a b).1
    (New.hilbertSymbol_eq_one_of_isSquare_loc ha)

/-- The exact local input needed from the Kummer certificate: odd places outside
`S` have even valuation, while every place in `S` is a local square. -/
lemma inertiaGroup_le_ker_quadQZChar_of_certificate (S : Set (New.FinPlace F)) (a : Fˣ)
    (hodd : ∀ v ∉ S, (2 : 𝓞 F) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation F a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap F (New.LocField v) a.val))
    (v : New.FinPlace F) (A : New.ClosurePlace) (hA : New.IsPlaceOver A v) :
    New.inertiaGroup Gal(New.Ω/F) A ≤ New.QZChar.ker (New.quadQZChar a) := by
  by_cases hv : v ∈ S
  · exact inertiaGroup_le_ker_quadQZChar_of_isSquare_loc (hsq v hv) hA
  · exact New.inertiaGroup_le_ker_quadQZChar (hodd v hv) (heven v hv) hA

/-- The forward Kummer/Artin character on the ordinary class group. -/
noncomputable def quadClassCharacter (S : Set (New.FinPlace F)) (a : Fˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 F) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation F a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap F (New.LocField v) a.val)) :
    ClassGroup (𝓞 F) →* Multiplicative (ZMod 2) :=
  quadraticClassCharacter (New.quadQZChar a) (two_nsmul_quadQZChar_apply a)
    (fun _ hc ↦ New.quadQZChar_eq_zero_of_isComplexConj ha hc)
    (inertiaGroup_le_ker_quadQZChar_of_certificate S a hodd heven hsq)

/-- Local squares on `S` also kill the classes of the primes in `S`, so the
character descends to the `S`-integer class group without an extra ray-class
quotient. -/
noncomputable def quadLocalizedClassCharacter (S : Set (New.FinPlace F)) (a : Fˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 F) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation F a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap F (New.LocField v) a.val)) :
    ClassGroup (S.integer F) →* Multiplicative (ZMod 2) :=
  descendExtended S (quadClassCharacter S a ha hodd heven hsq) (by
    intro v hv
    rw [quadClassCharacter, quadraticClassCharacter_classGroupMk,
      quadraticIdeleCharacter_eq_one_iff, New.artinMap_locIdele]
    exact (New.hilbertSymbol_eq_one_iff v a (New.uniformizer v)).1
      (New.hilbertSymbol_eq_one_of_isSquare_loc (hsq v hv)))

/-- The fractional-ideal character required by `classGroupFunctional`, now on
the actual localized ring. -/
noncomputable def quadFractionalIdealCharacter (S : Set (New.FinPlace F)) (a : Fˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 F) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation F a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap F (New.LocField v) a.val)) :
    (FractionalIdeal (S.integer F)⁰ F)ˣ →* Multiplicative (ZMod 2) :=
  fractionalIdealCharacter (quadLocalizedClassCharacter S a ha hodd heven hsq)

lemma quadFractionalIdealCharacter_principal (S : Set (New.FinPlace F)) (a : Fˣ)
    (ha : New.IsTotallyPositive a.val)
    (hodd : ∀ v ∉ S, (2 : 𝓞 F) ∉ v.asIdeal)
    (heven : ∀ v ∉ S, Even (v.valuation F a.val).log)
    (hsq : ∀ v ∈ S, IsSquare (algebraMap F (New.LocField v) a.val)) :
    (toPrincipalIdeal (S.integer F) F).range ≤
      (quadFractionalIdealCharacter S a ha hodd heven hsq).ker :=
  fractionalIdealCharacter_principal _

#print sig quadLocalizedClassCharacter
#print axioms quadLocalizedClassCharacter
#print sig quadFractionalIdealCharacter
#print axioms quadFractionalIdealCharacter
#print sig quadFractionalIdealCharacter_principal
#print axioms quadFractionalIdealCharacter_principal

end QuadraticKummer

end

end Elkies28.KummerArtinBridge
