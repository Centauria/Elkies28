import LayerOrbitReading

/-!
# Base-change Artin/Hecke data and modulus place rosters

This file isolates the part of the general-base-field comparison that is
independent of a particular cyclotomic extension: transport of unramifiedness
between closure places, the inertia-degree formula for a restricted character,
and the exact description of places above a rational modulus.
-/

noncomputable section

namespace DKSW.GeneralFComparison

open New New.OddPart NumberField
open scoped Pointwise BigOperators

section Restriction

variable {K L : Type} [Field K] [EmbeddedNumberField K]
  [Field L] [EmbeddedNumberField L] [Algebra K L] [IsScalarTower K L Ω]

/-- Inclusion of absolute Galois groups for an embedded tower of number fields,
bundled with its continuity proof. -/
noncomputable def absoluteGaloisRestriction : Gal(Ω/L) →ₜ* Gal(Ω/K) :=
  { AlgEquiv.restrictScalarsHom K with
    continuous_toFun := by
      change Continuous fun g : Gal(Ω/L) ↦ AlgEquiv.restrictScalarsHom K g
      exact (New.isOpenEmbedding_galois_restrict (Γ := Gal(Ω/K)) (Γ' := Gal(Ω/L))
        (K := K) (L := L) (Ω := Ω)
        (AlgEquiv.restrictScalarsHom K) (fun _ _ ↦ rfl)).continuous }

/-- Restriction of a continuous `Q/Z` character to the absolute Galois group
of the larger field in an actual embedded subextension. -/
noncomputable def restrictQZChar : QZChar Gal(Ω/K) →+ QZChar Gal(Ω/L) :=
  QZChar.comap (absoluteGaloisRestriction (K := K) (L := L))

@[simp] lemma toHom_restrictQZChar (χ : QZChar Gal(Ω/K)) (g : Gal(Ω/L)) :
    QZChar.toHom (restrictQZChar (K := K) (L := L) χ) g =
      QZChar.toHom χ (AlgEquiv.restrictScalarsHom K g) := rfl

@[simp] lemma map_conj_qz (χ : QZChar Gal(Ω/K)) (g x : Gal(Ω/K)) :
    QZChar.toHom χ (g * x * g⁻¹) = QZChar.toHom χ x := by
  simp only [map_mul, map_inv]
  calc
    QZChar.toHom χ g * QZChar.toHom χ x * (QZChar.toHom χ g)⁻¹ =
        QZChar.toHom χ x * QZChar.toHom χ g * (QZChar.toHom χ g)⁻¹ := by
      rw [mul_comm (QZChar.toHom χ g) (QZChar.toHom χ x)]
    _ = QZChar.toHom χ x := by simp [mul_assoc]

lemma toHom_eq_one_of_mem_ker {G : Type*} [Group G] [TopologicalSpace G]
    (χ : QZChar G) {g : G} (hg : g ∈ QZChar.ker χ) :
    QZChar.toHom χ g = 1 := by
  rw [QZChar.toHom_apply, ofAdd_eq_one]
  exact (QZChar.mem_ker_iff χ).1 hg

lemma mem_ker_of_toHom_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    (χ : QZChar G) {g : G} (hg : QZChar.toHom χ g = 1) :
    g ∈ QZChar.ker χ := by
  rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply]
  exact hg

/-- Unramifiedness does not depend on the chosen closure place over a finite
place. -/
lemma inertiaGroup_le_ker_of_isPlaceOver (χ : QZChar Gal(Ω/K))
    {v : FinPlace K} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (hunr : inertiaGroup Gal(Ω/K) (placeOver v) ≤ QZChar.ker χ) :
    inertiaGroup Gal(Ω/K) A ≤ QZChar.ker χ := by
  obtain ⟨g, hg⟩ := (v.isPlaceOver_placeOver).exists_smul Gal(Ω/K) hA
  have hga : g⁻¹ • A = placeOver v := by rw [← hg, inv_smul_smul]
  intro τ hτ
  have hτ' : g⁻¹ * τ * (g⁻¹)⁻¹ ∈ inertiaGroup Gal(Ω/K) (placeOver v) := by
    have h := hτ.conj g⁻¹
    rw [hga] at h
    exact h
  have hz := toHom_eq_one_of_mem_ker χ (hunr hτ')
  rw [map_conj_qz] at hz
  exact mem_ker_of_toHom_eq_one χ hz

/-- Evaluation of the Artin--Hecke character at an arbitrary closure place over
an unramified finite place, using any Frobenius at that closure place. -/
lemma artinHeckeChar_eq_of_frob_of_isPlaceOver (χ : QZChar Gal(Ω/K))
    {v : FinPlace K} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (hunr : inertiaGroup Gal(Ω/K) A ≤ QZChar.ker χ)
    {φ : Gal(Ω/K)} (hφ : IsFrob A v.q φ) :
    QZChar.artinHeckeChar χ v.asIdeal = (qzToComplex (QZChar.toHom χ φ) : ℂ) := by
  obtain ⟨φ₀, hφ₀⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/K)
  have hunr₀ : inertiaGroup Gal(Ω/K) (placeOver v) ≤ QZChar.ker χ := by
    obtain ⟨g, hg⟩ := (v.isPlaceOver_placeOver).exists_smul Gal(Ω/K) hA
    intro τ hτ
    have hτ' : g * τ * g⁻¹ ∈ inertiaGroup Gal(Ω/K) A := by
      have h := hτ.conj g
      rwa [hg] at h
    have hz := toHom_eq_one_of_mem_ker χ (hunr hτ')
    rw [map_conj_qz] at hz
    exact mem_ker_of_toHom_eq_one χ hz
  obtain ⟨g, hg⟩ := (v.isPlaceOver_placeOver).exists_smul Gal(Ω/K) hA
  have hgφ : IsFrob A v.q (g * φ₀ * g⁻¹) := by
    have h := hφ₀.conj g
    rwa [hg] at h
  have hdiff := hgφ.inv_mul_mem_inertiaGroup hφ
  have hz := toHom_eq_one_of_mem_ker χ (hunr hdiff)
  have hval : QZChar.toHom χ φ = QZChar.toHom χ φ₀ := by
    calc
      QZChar.toHom χ φ = QZChar.toHom χ (g * φ₀ * g⁻¹) *
          QZChar.toHom χ ((g * φ₀ * g⁻¹)⁻¹ * φ) := by simp
      _ = QZChar.toHom χ (g * φ₀ * g⁻¹) := by rw [hz, mul_one]
      _ = QZChar.toHom χ φ₀ := map_conj_qz χ g φ₀
  rw [QZChar.artinHeckeChar_prime_of_unramified χ hunr₀ hφ₀, hval]

/-- Restriction sends a Frobenius to a Frobenius at the same closure place and
with the same residue cardinality. -/
lemma isFrob_restrictScalars {A : ClosurePlace} {r : ℕ} {σ : Gal(Ω/L)}
    (hσ : IsFrob A r σ) : IsFrob A r (AlgEquiv.restrictScalarsHom K σ) := by
  refine ⟨?_, hσ.2⟩
  have hd := hσ.1
  rw [mem_decompGroup_iff] at hd ⊢
  exact hd

/-- **Local base-change formula with exact inertia bookkeeping.** At one common
closure place over `w` and `w.below K`, unramifiedness downstairs is inherited
by the restricted character, and its Artin value is the downstairs value raised
to the residue inertia degree. -/
lemma artinHeckeChar_restrict_eq_pow_of_isPlaceOver
    (χ : QZChar Gal(Ω/K)) {w : FinPlace L} {A : ClosurePlace}
    (hAw : IsPlaceOver A w) (hAv : IsPlaceOver A (w.below K))
    (hunr : inertiaGroup Gal(Ω/K) A ≤ QZChar.ker χ) :
    QZChar.artinHeckeChar (restrictQZChar (K := K) (L := L) χ) w.asIdeal =
      (QZChar.artinHeckeChar χ (w.below K).asIdeal) ^
        w.asIdeal.inertiaDeg (𝓞 K) := by
  have hunrL : inertiaGroup Gal(Ω/L) A ≤
      QZChar.ker (restrictQZChar (K := K) (L := L) χ) := by
    intro τ hτ
    apply mem_ker_of_toHom_eq_one
    apply toHom_eq_one_of_mem_ker χ
    apply hunr
    exact isFrob_restrictScalars (K := K) (L := L) hτ
  obtain ⟨φ, hφ⟩ := hAv.exists_isFrob Gal(Ω/K)
  obtain ⟨τ, hτ⟩ := hAw.exists_isFrob Gal(Ω/L)
  have hq : (w.below K).q ^ w.asIdeal.inertiaDeg (𝓞 K) = w.q :=
    Ideal.absNorm_pow_inertiaDeg (w.below K).asIdeal w.asIdeal
  have hφpow := hφ.pow (w.asIdeal.inertiaDeg (𝓞 K))
  rw [hq] at hφpow
  have hτres := isFrob_restrictScalars (K := K) (L := L) hτ
  have hdiff := hφpow.inv_mul_mem_inertiaGroup hτres
  have hz := toHom_eq_one_of_mem_ker χ (hunr hdiff)
  have hval : QZChar.toHom χ (AlgEquiv.restrictScalarsHom K τ) =
      QZChar.toHom χ (φ ^ w.asIdeal.inertiaDeg (𝓞 K)) := by
    calc
      QZChar.toHom χ (AlgEquiv.restrictScalarsHom K τ) =
          QZChar.toHom χ (φ ^ w.asIdeal.inertiaDeg (𝓞 K)) *
            QZChar.toHom χ ((φ ^ w.asIdeal.inertiaDeg (𝓞 K))⁻¹ *
              AlgEquiv.restrictScalarsHom K τ) := by simp
      _ = QZChar.toHom χ (φ ^ w.asIdeal.inertiaDeg (𝓞 K)) := by rw [hz, mul_one]
  rw [artinHeckeChar_eq_of_frob_of_isPlaceOver χ hAv hunr hφ,
    artinHeckeChar_eq_of_frob_of_isPlaceOver
      (restrictQZChar (K := K) (L := L) χ) hAw hunrL hτ,
    toHom_restrictQZChar, hval, map_pow, map_pow]
  simp only [Units.val_pow_eq_pow_val]

/-- Canonical-place form of the local base-change formula. -/
theorem artinHeckeChar_restrict_eq_pow
    (χ : QZChar Gal(Ω/K)) (w : FinPlace L)
    (hunr : inertiaGroup Gal(Ω/K) (placeOver (w.below K)) ≤ QZChar.ker χ) :
    QZChar.artinHeckeChar (restrictQZChar (K := K) (L := L) χ) w.asIdeal =
      (QZChar.artinHeckeChar χ (w.below K).asIdeal) ^
        w.asIdeal.inertiaDeg (𝓞 K) := by
  apply artinHeckeChar_restrict_eq_pow_of_isPlaceOver χ
    w.isPlaceOver_placeOver w.isPlaceOver_placeOver.isPlaceOver_below
  exact inertiaGroup_le_ker_of_isPlaceOver χ w.isPlaceOver_placeOver.isPlaceOver_below hunr

end Restriction

section ModulusRoster

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Ideal membership is exactly membership at the prime below a finite place. -/
lemma natCast_mem_iff_natCast_mem_below (w : FinPlace L) (M : ℕ) :
    (M : 𝓞 L) ∈ w.asIdeal ↔ (M : 𝓞 K) ∈ (w.below K).asIdeal := by
  rw [FinPlace.below, FinPlace.mem_comap]
  simp

/-- A finite set of base places has a finite inverse image among finite places. -/
lemma finite_below_preimage (S : Set (FinPlace K)) (hS : S.Finite) :
    (FinPlace.below K ⁻¹' S : Set (FinPlace L)).Finite := by
  have h := tendsto_place_comap_cofinite (algebraMap K L) hS.compl_mem_cofinite
  simpa [Filter.mem_cofinite] using h

/-- The full finite-place roster over a natural modulus is exactly the inverse
image of the same roster downstairs. -/
theorem natCast_mem_set_eq_below_preimage (M : ℕ) :
    {w : FinPlace L | (M : 𝓞 L) ∈ w.asIdeal} =
      FinPlace.below K ⁻¹' {v : FinPlace K | (M : 𝓞 K) ∈ v.asIdeal} := by
  ext w
  exact natCast_mem_iff_natCast_mem_below w M

/-- The corresponding honest finite-set/roster equality, including the proof
that the inverse-image roster is finite. -/
theorem finite_natCast_mem_toFinset_eq_below_preimage (M : ℕ) [NeZero M] :
    (finite_natCast_mem (K := L) M).toFinset =
      (finite_below_preimage (L := L) {v : FinPlace K | (M : 𝓞 K) ∈ v.asIdeal}
        (finite_natCast_mem M)).toFinset := by
  ext w
  rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  exact natCast_mem_iff_natCast_mem_below w M

end ModulusRoster

section RealBaseComparison

variable (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

local notation "F" => maximalRealSubfield E

/-- The rational dyadic modulus has exactly one finite place. -/
lemma modulusPlaces_two : modulusPlaces 2 = {ratPlace Nat.prime_two} := by
  ext v
  constructor
  · intro hv
    change (2 : 𝓞 ℚ) ∈ v.asIdeal at hv
    have hd : v.asIdeal ∣ (ratPlace Nat.prime_two).asIdeal := by
      change v.asIdeal ∣ Ideal.span {(2 : 𝓞 ℚ)}
      exact Ideal.dvd_span_singleton.2 hv
    exact v.ext ((prime_dvd_prime_iff_eq v.prime (ratPlace Nat.prime_two).prime).mp hd)
  · rintro rfl
    change (2 : 𝓞 ℚ) ∈ (ratPlace Nat.prime_two).asIdeal
    exact Ideal.subset_span rfl

/-- For positive modulus exponent, the rational `2^b` modulus roster is the
ordinary dyadic roster.  Positivity is essential: at `b = 0` the former is
empty and the latter is not. -/
lemma modulusPlaces_two_pow (b : ℕ) (hb : 0 < b) :
    modulusPlaces (2 ^ b) = modulusPlaces 2 := by
  ext v
  change ((2 ^ b : ℕ) : 𝓞 ℚ) ∈ v.asIdeal ↔ (2 : 𝓞 ℚ) ∈ v.asIdeal
  rw [Nat.cast_pow]
  exact v.isPrime.pow_mem_iff_mem b hb

/-- The literal dyadic roster on the real base of `E` is the entire fibre over
`modulusPlaces (2^b)`, not merely a set of degree-one places. -/
theorem dyadicPlaceSet_realBase_eq_preimage_modulusPlaces (b : ℕ) (hb : 0 < b) :
    {w : FinPlace F | (2 : 𝓞 F) ∈ w.asIdeal} =
      FinPlace.below ℚ ⁻¹' modulusPlaces (2 ^ b) := by
  rw [modulusPlaces_two_pow b hb]
  exact natCast_mem_set_eq_below_preimage (K := ℚ) (L := F) 2

/-- Finite-set form of the exact dyadic/modulus roster on the real base. -/
theorem finite_natCast_two_realBase_toFinset_eq_modulus_fibre (b : ℕ) (hb : 0 < b) :
    (finite_natCast_mem (K := F) 2).toFinset =
      (finite_below_preimage (L := F) (modulusPlaces (2 ^ b))
        (by rw [modulusPlaces_two_pow b hb]; exact modulusPlaces_finite)).toFinset := by
  ext w
  rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  change (2 : 𝓞 F) ∈ w.asIdeal ↔ w ∈ FinPlace.below ℚ ⁻¹' modulusPlaces (2 ^ b)
  rw [← dyadicPlaceSet_realBase_eq_preimage_modulusPlaces E b hb]
  rfl

/-- Singleton-fibre spelling of the real-base dyadic roster. -/
theorem dyadicPlaceSet_realBase_eq_singleton_fibre (b : ℕ) (hb : 0 < b) :
    {w : FinPlace F | (2 : 𝓞 F) ∈ w.asIdeal} =
      FinPlace.below ℚ ⁻¹' {ratPlace Nat.prime_two} := by
  rw [dyadicPlaceSet_realBase_eq_preimage_modulusPlaces E b hb,
    modulusPlaces_two_pow b hb, modulusPlaces_two]

/-- Literal finite dyadic roster as the finite fibre over `ratPlace 2`. -/
theorem finite_natCast_two_realBase_toFinset_eq_singleton_fibre :
    (finite_natCast_mem (K := F) 2).toFinset =
      (finite_below_preimage (L := F) {ratPlace Nat.prime_two}
        (Set.finite_singleton (ratPlace Nat.prime_two))).toFinset := by
  ext w
  rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  change (2 : 𝓞 F) ∈ w.asIdeal ↔ w ∈ FinPlace.below ℚ ⁻¹' {ratPlace Nat.prime_two}
  rw [← dyadicPlaceSet_realBase_eq_singleton_fibre E 1 Nat.zero_lt_one]
  rfl

/-- Every good rational prime has the exact relative-inertia formula on the
literal real base of `E`. -/
theorem artinHeckeChar_restrict_realBase {χ : QZChar Gal(Ω/ℚ)}
    (w : FinPlace F)
    (hunr : inertiaGroup Gal(Ω/ℚ) (placeOver (w.below ℚ)) ≤ QZChar.ker χ) :
    QZChar.artinHeckeChar (restrictQZChar (K := ℚ) (L := F) χ) w.asIdeal =
      (QZChar.artinHeckeChar χ (w.below ℚ).asIdeal) ^
        w.asIdeal.inertiaDeg (𝓞 ℚ) :=
  artinHeckeChar_restrict_eq_pow χ w hunr

variable {M q : ℕ} [NeZero M]

/-- Restriction of a modulus-`M` cyclotomic character to the actual real base,
evaluated above a rational smoothing prime coprime to `M`.  The exponent is
the actual relative inertia degree, not an assumed split or ramified value. -/
theorem artinHeckeChar_restrictCyclotomic_realBase_above_ratPlace
    (hqprime : q.Prime) (ψ : (ZMod M)ˣ →* Multiplicative QZ)
    (hqM : q.Coprime M) (w : FinPlace F) (hw : w.below ℚ = ratPlace hqprime) :
    QZChar.artinHeckeChar
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) w.asIdeal =
      (cyclotomicDirichletCharacter ψ (q : ZMod M)) ^
        w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  have hqnot : ¬q ∣ M := by
    intro hq
    have hg := hqM.gcd_eq_one
    rw [Nat.gcd_eq_left hq] at hg
    exact hqprime.ne_one hg
  have hMnot : (M : 𝓞 ℚ) ∉ (ratPlace hqprime).asIdeal := by
    rw [natCast_mem_finPlace_rat_iff, q_ratPlace]
    exact hqnot
  have hM : (placeOver (ratPlace hqprime)).valuation (M : Ω) = 1 :=
    (ratPlace hqprime).isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hMnot
  have hunr : inertiaGroup Gal(Ω/ℚ) (placeOver (ratPlace hqprime)) ≤
      QZChar.ker (cyclotomicQZChar ψ) := by
    intro g hg
    rw [QZChar.mem_ker_iff]
    have hcyc := cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg hM
    change (ψ (cyclotomicCharMod Ω M g)).toAdd = 0
    rw [hcyc, map_one]
    rfl
  have hunr' : inertiaGroup Gal(Ω/ℚ) (placeOver (w.below ℚ)) ≤
      QZChar.ker (cyclotomicQZChar ψ) := by simpa only [hw] using hunr
  rw [artinHeckeChar_restrict_eq_pow (K := ℚ) (L := F) (cyclotomicQZChar ψ) w hunr',
    hw, cyclotomic_artinHeckeChar_ratPlace hqprime ψ hqM]

/-- Full true-base smoothing-factor comparison above an independent rational
prime `q`.  This includes both the Artin value and the norm of the finite
place, with no missing residue-degree power. -/
theorem one_sub_restrictCyclotomic_mul_q_realBase_above_ratPlace
    (hqprime : q.Prime) (ψ : (ZMod M)ˣ →* Multiplicative QZ)
    (hqM : q.Coprime M) (w : FinPlace F) (hw : w.below ℚ = ratPlace hqprime) :
    1 - QZChar.artinHeckeChar
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) w.asIdeal *
        (w.q : ℂ) =
      1 - (cyclotomicDirichletCharacter ψ (q : ZMod M)) ^
        w.asIdeal.inertiaDeg (𝓞 ℚ) * (q : ℂ) ^ w.asIdeal.inertiaDeg (𝓞 ℚ) := by
  rw [artinHeckeChar_restrictCyclotomic_realBase_above_ratPlace E hqprime ψ hqM w hw]
  have hq : (w.below ℚ).q ^ w.asIdeal.inertiaDeg (𝓞 ℚ) = w.q :=
    Ideal.absNorm_pow_inertiaDeg (w.below ℚ).asIdeal w.asIdeal
  rw [hw, q_ratPlace] at hq
  rw [← hq]
  push_cast
  ring

/-- At a relative-degree-one smoothing place the exact rational factor is
recovered literally.  This is the local condition needed for a direct, rather
than norm-powered, comparison with m5's rational reading. -/
theorem one_sub_restrictCyclotomic_mul_q_realBase_of_inertiaDeg_eq_one
    (hqprime : q.Prime) (ψ : (ZMod M)ˣ →* Multiplicative QZ)
    (hqM : q.Coprime M) (w : FinPlace F) (hw : w.below ℚ = ratPlace hqprime)
    (hf : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) :
    1 - QZChar.artinHeckeChar
        (restrictQZChar (K := ℚ) (L := F) (cyclotomicQZChar ψ)) w.asIdeal *
        (w.q : ℂ) =
      1 - QZChar.artinHeckeChar (cyclotomicQZChar ψ) (ratPlace hqprime).asIdeal *
        (q : ℂ) := by
  rw [one_sub_restrictCyclotomic_mul_q_realBase_above_ratPlace E hqprime ψ hqM w hw,
    cyclotomic_artinHeckeChar_ratPlace hqprime ψ hqM, hf, pow_one, pow_one]

end RealBaseComparison

end DKSW.GeneralFComparison

#print axioms DKSW.GeneralFComparison.inertiaGroup_le_ker_of_isPlaceOver
#print axioms DKSW.GeneralFComparison.artinHeckeChar_eq_of_frob_of_isPlaceOver
#print axioms DKSW.GeneralFComparison.artinHeckeChar_restrict_eq_pow_of_isPlaceOver
#print axioms DKSW.GeneralFComparison.artinHeckeChar_restrict_eq_pow
#print axioms DKSW.GeneralFComparison.natCast_mem_set_eq_below_preimage
#print axioms DKSW.GeneralFComparison.finite_natCast_mem_toFinset_eq_below_preimage
#print axioms DKSW.GeneralFComparison.modulusPlaces_two_pow
#print axioms DKSW.GeneralFComparison.dyadicPlaceSet_realBase_eq_preimage_modulusPlaces
#print axioms DKSW.GeneralFComparison.finite_natCast_two_realBase_toFinset_eq_modulus_fibre
#print axioms DKSW.GeneralFComparison.modulusPlaces_two
#print axioms DKSW.GeneralFComparison.dyadicPlaceSet_realBase_eq_singleton_fibre
#print axioms DKSW.GeneralFComparison.finite_natCast_two_realBase_toFinset_eq_singleton_fibre
#print axioms DKSW.GeneralFComparison.artinHeckeChar_restrict_realBase
#print axioms DKSW.GeneralFComparison.artinHeckeChar_restrictCyclotomic_realBase_above_ratPlace
#print axioms DKSW.GeneralFComparison.one_sub_restrictCyclotomic_mul_q_realBase_above_ratPlace
#print axioms DKSW.GeneralFComparison.one_sub_restrictCyclotomic_mul_q_realBase_of_inertiaDeg_eq_one
