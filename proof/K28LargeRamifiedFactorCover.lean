import K28BigPrimeDecomposition
import K28LargeRamifiedDecompositions

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module
open scoped nonZeroDivisors

namespace Elkies28.LargeRamifiedFactorCover

noncomputable section

open Elkies28.FactorRingTransport Elkies28.K28RepeatedLiteral

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- A K28 maximal-order prime, transported to the literal normalized-factor integers. -/
noncomputable def ofK28 (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    HeightOneSpectrum FactorIntegers :=
  HeightOneSpectrum.comap (factorIntegersRingEquiv_K28 : FactorIntegers →+* 𝓞 K28Cubic.K)
    factorIntegersRingEquiv_K28.surjective v

lemma ofK28_asIdeal (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    (ofK28 v).asIdeal = v.asIdeal.comap
      (factorIntegersRingEquiv_K28 : FactorIntegers →+* 𝓞 K28Cubic.K) := rfl

lemma ringEquiv_int (z : ℤ) :
    factorIntegersRingEquiv_K28 (algebraMap ℤ FactorIntegers z) =
      algebraMap ℤ (𝓞 K28Cubic.K) z := by
  simp only [algebraMap_int_eq]
  exact map_intCast factorIntegersRingEquiv_K28 z

lemma ofK28_liesOver {p : Ideal ℤ} {v : HeightOneSpectrum (𝓞 K28Cubic.K)}
    (hv : v.asIdeal.LiesOver p) : (ofK28 v).asIdeal.LiesOver p := by
  letI : v.asIdeal.LiesOver p := hv
  exact Ideal.comap_liesOver v.asIdeal p (AlgEquiv.ofRingEquiv ringEquiv_int)

lemma map_liesOver {p : Ideal ℤ} {v : HeightOneSpectrum FactorIntegers}
    (hv : v.asIdeal.LiesOver p) :
    (v.asIdeal.map (factorIntegersRingEquiv_K28 : FactorIntegers →+* 𝓞 K28Cubic.K)).LiesOver p := by
  letI : v.asIdeal.LiesOver p := hv
  exact Ideal.map_equiv_liesOver v.asIdeal p (AlgEquiv.ofRingEquiv ringEquiv_int)

lemma eq_ofK28_of_map_eq {v : HeightOneSpectrum FactorIntegers}
    {w : HeightOneSpectrum (𝓞 K28Cubic.K)}
    (h : v.asIdeal.map (factorIntegersRingEquiv_K28 : FactorIntegers →+* 𝓞 K28Cubic.K) =
      w.asIdeal) : v = ofK28 w := by
  apply HeightOneSpectrum.ext
  rw [ofK28_asIdeal]
  have hc := congrArg (Ideal.comap
    (factorIntegersRingEquiv_K28 : FactorIntegers →+* 𝓞 K28Cubic.K)) h
  simpa only [Ideal.comap_map_of_bijective
    (factorIntegersRingEquiv_K28 : FactorIntegers →+* 𝓞 K28Cubic.K)
    factorIntegersRingEquiv_K28.bijective] using hc

/-- Transport of membership in an ordinary integer prime fibre to the literal factor ring. -/
lemma ofK28_under_place (p : ℕ) (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hw : w.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)) :
    (ofK28 w).under (𝓞 ℚ) = place p hp := by
  have hw' : w.asIdeal.LiesOver
      (Ideal.span {(Rat.HeightOneSpectrum.natGenerator (place p hp) : ℤ)}) := by
    simpa only [natGenerator_place] using hw.2
  have h := (PrimeThreeLiteral.liesOver_iff_span_natGenerator
    (place p hp) (ofK28 w).asIdeal).mpr (ofK28_liesOver hw')
  exact HeightOneSpectrum.ext h.over.symm

/-- A literal prime over a two-element K28 Kummer fibre is one of its two transported primes. -/
lemma eq_ofK28_of_under_place (p : ℕ) (hp : p.Prime)
    (w u : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hpair : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) = {w.asIdeal, u.asIdeal})
    (v : HeightOneSpectrum FactorIntegers) (hv : v.under (𝓞 ℚ) = place p hp) :
    v = ofK28 w ∨ v = ofK28 u := by
  have hbase : v.asIdeal.LiesOver (place p hp).asIdeal := by
    refine ⟨?_⟩
    exact (congrArg HeightOneSpectrum.asIdeal hv).symm
  have hspan := (PrimeThreeLiteral.liesOver_iff_span_natGenerator
    (place p hp) v.asIdeal).mp hbase
  rw [natGenerator_place] at hspan
  have hmap : v.asIdeal.map
      (factorIntegersRingEquiv_K28 : FactorIntegers →+* 𝓞 K28Cubic.K) ∈
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
    refine ⟨?_, map_liesOver hspan⟩
    letI : v.asIdeal.IsPrime := v.isPrime
    exact Ideal.map_isPrime_of_equiv factorIntegersRingEquiv_K28
  rw [hpair] at hmap
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmap
  rcases hmap with h | h
  · exact Or.inl (eq_ofK28_of_map_eq h)
  · exact Or.inr (eq_ofK28_of_map_eq h)

/-- The three rational primes whose fibres are removed from the full bad-prime localization. -/
def newPlaces : Set (HeightOneSpectrum FactorIntegers) :=
  {v | v.under (𝓞 ℚ) = place 20650099 (by norm_num) ∨
    v.under (𝓞 ℚ) = place ElkiesBK.P1 Elkies28.Pratt.prime_P1 ∨
    v.under (𝓞 ℚ) = place ElkiesBK.P2 Elkies28.Pratt.prime_P2}

/-- The six actual transported primes in those three fibres. -/
def sixPlaces : Set (HeightOneSpectrum FactorIntegers) :=
  {ofK28 Elkies28.BigPrimeKummer.w, ofK28 Elkies28.BigPrimeKummer.u,
   ofK28 Elkies28.LargeRamifiedDecompositions.P1.w,
   ofK28 Elkies28.LargeRamifiedDecompositions.P1.u,
   ofK28 Elkies28.LargeRamifiedDecompositions.P2.w,
   ofK28 Elkies28.LargeRamifiedDecompositions.P2.u}

lemma ofK28_w20650099_under :
    (ofK28 Elkies28.BigPrimeKummer.w).under (𝓞 ℚ) = place 20650099 (by norm_num) := by
  apply ofK28_under_place
  change (Elkies28.BigPrimeKummer.ramifiedPrime).1 ∈
    (Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K)
  exact Elkies28.BigPrimeKummer.ramifiedPrime.2

lemma ofK28_u20650099_under :
    (ofK28 Elkies28.BigPrimeKummer.u).under (𝓞 ℚ) = place 20650099 (by norm_num) := by
  apply ofK28_under_place
  change (Elkies28.BigPrimeKummer.simplePrime).1 ∈
    (Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K)
  exact Elkies28.BigPrimeKummer.simplePrime.2

lemma ofK28_wP1_under :
    (ofK28 Elkies28.LargeRamifiedDecompositions.P1.w).under (𝓞 ℚ) =
      place ElkiesBK.P1 Elkies28.Pratt.prime_P1 := by
  apply ofK28_under_place
  rw [Elkies28.LargeRamifiedDecompositions.P1.primesOver_eq_pair]
  simp

lemma ofK28_uP1_under :
    (ofK28 Elkies28.LargeRamifiedDecompositions.P1.u).under (𝓞 ℚ) =
      place ElkiesBK.P1 Elkies28.Pratt.prime_P1 := by
  apply ofK28_under_place
  rw [Elkies28.LargeRamifiedDecompositions.P1.primesOver_eq_pair]
  simp

lemma ofK28_wP2_under :
    (ofK28 Elkies28.LargeRamifiedDecompositions.P2.w).under (𝓞 ℚ) =
      place ElkiesBK.P2 Elkies28.Pratt.prime_P2 := by
  apply ofK28_under_place
  rw [Elkies28.LargeRamifiedDecompositions.P2.primesOver_eq_pair]
  simp

lemma ofK28_uP2_under :
    (ofK28 Elkies28.LargeRamifiedDecompositions.P2.u).under (𝓞 ℚ) =
      place ElkiesBK.P2 Elkies28.Pratt.prime_P2 := by
  apply ofK28_under_place
  rw [Elkies28.LargeRamifiedDecompositions.P2.primesOver_eq_pair]
  simp

/-- The three large rational fibres are exactly the six displayed primes on the literal ring. -/
theorem newPlaces_eq_sixPlaces : newPlaces = sixPlaces := by
  ext v
  constructor
  · intro hv
    rcases hv with hv | hv | hv
    · rcases eq_ofK28_of_under_place 20650099 (by norm_num)
          Elkies28.BigPrimeKummer.w Elkies28.BigPrimeKummer.u
          Elkies28.BigPrimeKummer.primesOver_20650099_eq_pair v hv with rfl | rfl <;>
        simp [sixPlaces]
    · rcases eq_ofK28_of_under_place ElkiesBK.P1 Elkies28.Pratt.prime_P1
          Elkies28.LargeRamifiedDecompositions.P1.w Elkies28.LargeRamifiedDecompositions.P1.u
          Elkies28.LargeRamifiedDecompositions.P1.primesOver_eq_pair v hv with rfl | rfl <;>
        simp [sixPlaces]
    · rcases eq_ofK28_of_under_place ElkiesBK.P2 Elkies28.Pratt.prime_P2
          Elkies28.LargeRamifiedDecompositions.P2.w Elkies28.LargeRamifiedDecompositions.P2.u
          Elkies28.LargeRamifiedDecompositions.P2.primesOver_eq_pair v hv with rfl | rfl <;>
        simp [sixPlaces]
  · intro hv
    simp only [sixPlaces, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ofK28_w20650099_under
    · exact Or.inl ofK28_u20650099_under
    · exact Or.inr (Or.inl ofK28_wP1_under)
    · exact Or.inr (Or.inl ofK28_uP1_under)
    · exact Or.inr (Or.inr ofK28_wP2_under)
    · exact Or.inr (Or.inr ofK28_uP2_under)

/-- The three large rational places as a subset of the literal bad-prime set. -/
def largeRationalPlaces : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {place 20650099 (by norm_num), place ElkiesBK.P1 Elkies28.Pratt.prime_P1,
    place ElkiesBK.P2 Elkies28.Pratt.prime_P2}

/-- The literal 26-place bad-prime set used by the final SelmerUnitClass hypothesis. -/
def fullPlaces : Set (HeightOneSpectrum FactorIntegers) :=
  Elkies28.NormalFactor.FactorPrimesAbove ElkiesDescent.e28Normal
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor

/-- The complementary rational bad-prime support. -/
def smallRationalPlaces : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) \ largeRationalPlaces

/-- Remove precisely the three large rational fibres, retaining every other bad prime. -/
def smallPlaces : Set (HeightOneSpectrum FactorIntegers) := fullPlaces \ newPlaces

lemma smallPlaces_subset_full : smallPlaces ⊆ fullPlaces := Set.diff_subset

/-- The retained localization is literally the primes above the complementary rational support. -/
theorem smallPlaces_eq_factorPrimesAbove :
    smallPlaces = Elkies28.NormalFactor.FactorPrimesAbove ElkiesDescent.e28Normal
      smallRationalPlaces Elkies28.E28Norm.e28Factor := by
  ext v
  constructor
  · rintro ⟨hvfull, hvnew⟩
    apply (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
      smallRationalPlaces v).mpr
    refine ⟨(HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) v).mp hvfull, ?_⟩
    intro hlarge
    apply hvnew
    simpa [newPlaces, largeRationalPlaces] using hlarge
  · intro hv
    have hv' := (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
      smallRationalPlaces v).mp hv
    constructor
    · exact (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) v).mpr hv'.1
    · intro hvnew
      apply hv'.2
      simpa [newPlaces, largeRationalPlaces] using hvnew

lemma newPlaces_subset_full : newPlaces ⊆ fullPlaces := by
  intro v hv
  apply (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) v).mpr
  rcases hv with hv | hv | hv
  · rw [hv]
    exact Elkies28.K28RepeatedLiteral.Big20650099.place_mem
  · rw [hv]
    exact Elkies28.K28RepeatedLiteral.BigP1.place_mem
  · rw [hv]
    exact Elkies28.K28RepeatedLiteral.BigP2.place_mem

lemma full_diff_small : fullPlaces \ smallPlaces = newPlaces := by
  ext v
  constructor
  · intro hv
    by_contra hnv
    exact hv.2 ⟨hv.1, hnv⟩
  · intro hv
    exact ⟨newPlaces_subset_full hv, fun hsmall => hsmall.2 hv⟩

/-- Ramified and companion prime families, on the literal normalized-factor integers. -/
def vr : Fin 3 → HeightOneSpectrum FactorIntegers :=
  ![ofK28 Elkies28.BigPrimeKummer.w,
    ofK28 Elkies28.LargeRamifiedDecompositions.P1.w,
    ofK28 Elkies28.LargeRamifiedDecompositions.P2.w]

def vu : Fin 3 → HeightOneSpectrum FactorIntegers :=
  ![ofK28 Elkies28.BigPrimeKummer.u,
    ofK28 Elkies28.LargeRamifiedDecompositions.P1.u,
    ofK28 Elkies28.LargeRamifiedDecompositions.P2.u]

lemma sixPlaces_eq_range_union : sixPlaces = Set.range vr ∪ Set.range vu := by
  ext v
  simp only [sixPlaces, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
    Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inr ⟨2, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i <;>
      simp [vr, vu]

/-- The actual `hcover` input for the literal `FactorPrimesAbove(...).integer`. -/
theorem largeRamified_hcover :
    ((fun v : HeightOneSpectrum FactorIntegers => Additive.ofMul
        (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField) v.classGroupMk)) ''
        (fullPlaces \ smallPlaces)) =
      Set.range (fun i => Additive.ofMul
        (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField) (vr i).classGroupMk)) ∪
      Set.range (fun i => Additive.ofMul
        (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField) (vu i).classGroupMk)) := by
  rw [full_diff_small, newPlaces_eq_sixPlaces, sixPlaces_eq_range_union]
  simp only [Set.image_union]
  rw [← Set.range_comp', ← Set.range_comp']

/-- Evaluation of the class-group equivalence on a transported prime class. -/
lemma factorClassGroupEquiv_ofK28 (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    factorClassGroupEquiv_K28 (ofK28 v).classGroupMk = v.classGroupMk := by
  rw [factorClassGroupEquiv_K28, HeightOneSpectrum.classGroupMk_eq_mk0,
    HeightOneSpectrum.classGroupMk_eq_mk0, ClassGroup.mulEquiv_mk0]
  apply congrArg (fun I : (Ideal (𝓞 K28Cubic.K))⁰ => ClassGroup.mk0 I)
  apply Subtype.ext
  exact Ideal.map_comap_eq_self_of_equiv factorIntegersRingEquiv_K28 v.asIdeal

lemma ofK28_sq_mul_relation (w u : HeightOneSpectrum (𝓞 K28Cubic.K))
    (h : w.classGroupMk ^ 2 * u.classGroupMk = 1) :
    (ofK28 w).classGroupMk ^ 2 * (ofK28 u).classGroupMk = 1 := by
  apply factorClassGroupEquiv_K28.injective
  rw [map_mul, map_pow, map_one, factorClassGroupEquiv_ofK28,
    factorClassGroupEquiv_ofK28, h]

lemma ofK28_extendedHom_two_nsmul_add_eq_zero
    (w u : HeightOneSpectrum (𝓞 K28Cubic.K))
    (h : w.classGroupMk ^ 2 * u.classGroupMk = 1) :
    (2 : ℕ) • Additive.ofMul
        (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
          (ofK28 w).classGroupMk) +
      Additive.ofMul
        (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
          (ofK28 u).classGroupMk) = 0 := by
  change Additive.ofMul
    ((ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
        (ofK28 w).classGroupMk) ^ 2 *
      ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField)
        (ofK28 u).classGroupMk) = Additive.ofMul 1
  rw [← map_pow, ← map_mul, ofK28_sq_mul_relation w u h, map_one]

/-- All three actual principal relations after transport and localization. -/
theorem largeRamified_hrel : ∀ i,
    (2 : ℕ) • Additive.ofMul
        (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField) (vr i).classGroupMk) +
      Additive.ofMul
        (ClassGroup.extendedHom FactorIntegers (smallPlaces.integer FactorField) (vu i).classGroupMk) = 0 := by
  intro i
  fin_cases i
  · exact ofK28_extendedHom_two_nsmul_add_eq_zero _ _
      Elkies28.BigPrimeKummer.classGroupMk_ramified_sq_mul_simple_eq_one
  · exact ofK28_extendedHom_two_nsmul_add_eq_zero _ _
      Elkies28.LargeRamifiedDecompositions.P1.classGroupMk_ramified_sq_mul_simple_eq_one
  · exact ofK28_extendedHom_two_nsmul_add_eq_zero _ _
      Elkies28.LargeRamifiedDecompositions.P2.classGroupMk_ramified_sq_mul_simple_eq_one

#print axioms Elkies28.LargeRamifiedFactorCover.newPlaces_eq_sixPlaces
#print axioms Elkies28.LargeRamifiedFactorCover.largeRamified_hcover
#print axioms Elkies28.LargeRamifiedFactorCover.largeRamified_hrel

end
end Elkies28.LargeRamifiedFactorCover
