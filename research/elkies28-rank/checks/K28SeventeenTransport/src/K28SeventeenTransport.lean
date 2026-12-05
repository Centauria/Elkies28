import K28SmallS0Bridge
import IntermediateFibres
import LocalizedClassInterface

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

/-!
# The actual normalized-factor fibre above 17

The maximal-order primes are constructed by Kummer--Dedekind from the displayed
factorization of `deltaPoly` modulo 17.  The simple and repeated factors are
kept in the order `X+4` (multiplicity two) and `X+9` (multiplicity one).
No order other than the full ring of integers is used.
-/

namespace Elkies28.SeventeenFibre

noncomputable section

open Elkies28.IntermediatePrimes

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

local instance : (Ideal.span {(17 : ℤ)}).IsMaximal :=
  Int.ideal_span_isMaximal_of_prime 17

/-- Integral lift of the repeated modular factor `X+4`. -/
def Qr : ℤ[X] := X + C 4

/-- Integral lift of the simple modular factor `X+9`. -/
def Qs : ℤ[X] := X + C 9

lemma Qr_map : Qr.map (Int.castRingHom (ZMod 17)) = X + C 4 := by
  simp only [Qr, Polynomial.map_add, Polynomial.map_X, map_ofNat]
  norm_num

lemma Qs_map : Qs.map (Int.castRingHom (ZMod 17)) = X + C 9 := by
  simp only [Qs, Polynomial.map_add, Polynomial.map_X, map_ofNat]
  norm_num

lemma factors_ne : (X + C 4 : (ZMod 17)[X]) ≠ X + C 9 := by
  intro h
  have h' := congrArg (Polynomial.eval 0) h
  norm_num only [eval_add, eval_X, eval_C, zero_add] at h'
  exact (by decide : (4 : ZMod 17) ≠ 9) h'

lemma Qr_mem : Qr.map (Int.castRingHom (ZMod 17)) ∈
    RingOfIntegers.monicFactorsMod delta 17 := by
  change Qr.map (Int.castRingHom (ZMod 17)) ∈
    (normalizedFactors ((minpoly ℤ delta).map (Int.castRingHom (ZMod 17)))).toFinset
  rw [minpoly_delta, normalizedFactors_deltaPoly_seventeen, Qr_map]
  simp [seventeenFactors]

lemma Qs_mem : Qs.map (Int.castRingHom (ZMod 17)) ∈
    RingOfIntegers.monicFactorsMod delta 17 := by
  change Qs.map (Int.castRingHom (ZMod 17)) ∈
    (normalizedFactors ((minpoly ℤ delta).map (Int.castRingHom (ZMod 17)))).toFinset
  rw [minpoly_delta, normalizedFactors_deltaPoly_seventeen, Qs_map]
  simp [seventeenFactors]

/-- The actual maximal-order prime attached to the repeated factor. -/
noncomputable def ramifiedPrime :
    (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
      ⟨Qr.map (Int.castRingHom (ZMod 17)), Qr_mem⟩

/-- The actual maximal-order prime attached to the simple factor. -/
noncomputable def simplePrime :
    (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
  (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod
    not_seventeen_dvd_exponent_delta).symm
      ⟨Qs.map (Int.castRingHom (ZMod 17)), Qs_mem⟩

/-- The repeated-factor prime as a finite place of the full ring of integers. -/
noncomputable def w : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := ramifiedPrime.1
  isPrime := ramifiedPrime.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by norm_num) ramifiedPrime.2

/-- The simple-factor prime as a finite place of the full ring of integers. -/
noncomputable def u : HeightOneSpectrum (𝓞 K28Cubic.K) where
  asIdeal := simplePrime.1
  isPrime := simplePrime.2.1
  ne_bot := Ideal.ne_bot_of_mem_primesOver (by norm_num) simplePrime.2

lemma w_eq_span : w.asIdeal =
    Ideal.span {(17 : 𝓞 K28Cubic.K), aeval delta Qr} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_seventeen_dvd_exponent_delta Qr_mem

lemma u_eq_span : u.asIdeal =
    Ideal.span {(17 : 𝓞 K28Cubic.K), aeval delta Qs} := by
  exact NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span
    not_seventeen_dvd_exponent_delta Qs_mem

lemma w_ramification : w.asIdeal.ramificationIdx ℤ = 2 := by
  change (ramifiedPrime.1 : Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 2
  dsimp only [ramifiedPrime]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta Qr_mem, Qr_map, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-4 : ZMod 17))),
    normalizedFactors_deltaPoly_seventeen,
    (monic_X_add_C (4 : ZMod 17)).normalize_eq_self]
  simp [seventeenFactors] <;> decide

lemma u_ramification : u.asIdeal.ramificationIdx ℤ = 1 := by
  change (simplePrime.1 : Ideal (𝓞 K28Cubic.K)).ramificationIdx ℤ = 1
  dsimp only [simplePrime]
  rw [NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta Qs_mem, Qs_map, minpoly_delta,
    multiplicity_eq_count_normalizedFactors (by
      simpa only [sub_eq_add_neg, C_neg, neg_neg] using
        (irreducible_X_sub_C (-9 : ZMod 17))),
    normalizedFactors_deltaPoly_seventeen,
    (monic_X_add_C (9 : ZMod 17)).normalize_eq_self]
  simp [seventeenFactors, factors_ne.symm]

lemma w_inertia : w.asIdeal.inertiaDeg ℤ = 1 := by
  change (ramifiedPrime.1 : Ideal (𝓞 K28Cubic.K)).inertiaDeg ℤ = 1
  dsimp only [ramifiedPrime]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta Qr_mem, Qr_map, natDegree_X_add_C]

lemma u_inertia : u.asIdeal.inertiaDeg ℤ = 1 := by
  change (simplePrime.1 : Ideal (𝓞 K28Cubic.K)).inertiaDeg ℤ = 1
  dsimp only [simplePrime]
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'
    not_seventeen_dvd_exponent_delta Qs_mem, Qs_map, natDegree_X_add_C]

lemma w_ne_u : w.asIdeal ≠ u.asIdeal := by
  intro h
  have he := congrArg (fun I : Ideal (𝓞 K28Cubic.K) => I.ramificationIdx ℤ) h
  rw [w_ramification, u_ramification] at he
  omega

/-- The two named maximal-order primes exhaust the fibre above 17. -/
theorem primesOver_eq_pair :
    (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) = {w.asIdeal, u.asIdeal} := by
  have hw : w.asIdeal ∈ (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    ramifiedPrime.2
  have hu : u.asIdeal ∈ (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) :=
    simplePrime.2
  have hcard : ((Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K)).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact card_primesOver_seventeen
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl
    · exact hw
    · exact hu
  · rw [hcard, Set.ncard_pair w_ne_u]
  · exact IsDedekindDomain.primesOver_finite _ _

/-- The exact ideal decomposition `(17) = w²u` in the full ring of integers. -/
theorem span_eq_ramified_sq_mul_simple :
    Ideal.span {(17 : 𝓞 K28Cubic.K)} = w.asIdeal ^ 2 * u.asIdeal := by
  have hfactor := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝓞 K28Cubic.K) (p := Ideal.span {(17 : ℤ)}) (by simp)
  rw [Ideal.map_span] at hfactor
  simp only [Set.image_singleton] at hfactor
  simp only [primesOver_eq_pair] at hfactor
  simpa [w_ne_u, w_ramification, u_ramification] using hfactor

/-- The ordinary maximal-order class relation induced by `(17) = w²u`. -/
theorem classGroupMk_ramified_sq_mul_simple_eq_one :
    w.classGroupMk ^ 2 * u.classGroupMk = 1 := by
  change (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ^ 2 *
    ClassGroup.mk0 ⟨u.asIdeal, mem_nonZeroDivisors_of_ne_zero u.ne_bot⟩ = 1
  rw [← map_pow, ← map_mul, ClassGroup.mk0_eq_one_iff]
  change (w.asIdeal ^ 2 * u.asIdeal).IsPrincipal
  rw [← span_eq_ramified_sq_mul_simple]
  infer_instance

end
end Elkies28.SeventeenFibre

namespace Elkies28.SeventeenFibre.Factor

noncomputable section

open scoped Classical
open Elkies28.FactorRingTransport
open Elkies28.K28SmallLocalization
open Elkies28.LargeRamifiedFactorCover
open Elkies28.SeventeenFibre

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The repeated-factor prime on the literal normalized-factor integers. -/
noncomputable def fw : HeightOneSpectrum FactorIntegers := ofK28 w

/-- The simple-factor prime on the literal normalized-factor integers. -/
noncomputable def fu : HeightOneSpectrum FactorIntegers := ofK28 u

/-- Every place above the literal rational prime 17. -/
def fibre : Set (HeightOneSpectrum FactorIntegers) :=
  {v | v.under (𝓞 ℚ) = Elkies28.K28RepeatedLiteral.place 17 (by norm_num)}

lemma fw_under : fw.under (𝓞 ℚ) =
    Elkies28.K28RepeatedLiteral.place 17 (by norm_num) := by
  exact ofK28_under_place 17 (by norm_num) w ramifiedPrime.2

lemma fu_under : fu.under (𝓞 ℚ) =
    Elkies28.K28RepeatedLiteral.place 17 (by norm_num) := by
  exact ofK28_under_place 17 (by norm_num) u simplePrime.2

/-- The normalized-factor mapping is exhaustive, not merely a pair of examples. -/
theorem fibre_eq_pair : fibre = {fw, fu} := by
  ext v
  constructor
  · intro hv
    exact eq_ofK28_of_under_place 17 (by norm_num) w u primesOver_eq_pair v hv
  · intro hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact fw_under
    · exact fu_under

private lemma seventeen_small : rationalPlace 17 (by norm_num) ∈ smallRationalPrimes := by
  simp [smallRationalPrimes, natGenerator_rationalPlace]

lemma fw_mem_smallBadPlaces : fw ∈ smallBadPlaces := by
  exact transported_mem_smallBadPlaces 17 (by norm_num) w ramifiedPrime.2.2 seventeen_small

lemma fu_mem_smallBadPlaces : fu ∈ smallBadPlaces := by
  exact transported_mem_smallBadPlaces 17 (by norm_num) u simplePrime.2.2 seventeen_small

lemma fw_mem_smallPlaces : fw ∈ Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rw [← smallBadPlaces_eq_smallPlaces]
  exact fw_mem_smallBadPlaces

lemma fu_mem_smallPlaces : fu ∈ Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rw [← smallBadPlaces_eq_smallPlaces]
  exact fu_mem_smallBadPlaces

/-- The entire 17-fibre is contained in the literal `smallPlaces` set. -/
theorem fibre_subset_smallPlaces :
    fibre ⊆ Elkies28.LargeRamifiedFactorCover.smallPlaces := by
  rw [fibre_eq_pair]
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact fw_mem_smallPlaces
  · exact fu_mem_smallPlaces

/-- Ideal-class relation on the literal normalized-factor integers. -/
theorem factor_class_relation : fw.classGroupMk ^ 2 * fu.classGroupMk = 1 := by
  exact ofK28_sq_mul_relation w u classGroupMk_ramified_sq_mul_simple_eq_one

/-- The simple class is already redundant modulo squares on the ordinary
normalized-factor class group. -/
theorem simple_mem_twoSpan_empty :
    Additive.ofMul fu.classGroupMk ∈
      F2Duality.twoSpan (Additive (ClassGroup FactorIntegers)) ∅ := by
  refine Elkies28.LocalizedClassInterface.mem_twoSpan_empty_of_two_nsmul_add_eq_zero
    (r := Additive.ofMul fw.classGroupMk) (u := Additive.ofMul fu.classGroupMk) ?_
  change Additive.ofMul (fw.classGroupMk ^ 2 * fu.classGroupMk) = Additive.ofMul 1
  exact congrArg Additive.ofMul factor_class_relation

/-- Inserting the simple prime does not change any ordinary square-class span. -/
theorem twoSpan_insert_simple (T : Set (Additive (ClassGroup FactorIntegers))) :
    F2Duality.twoSpan (Additive (ClassGroup FactorIntegers))
      (insert (Additive.ofMul fu.classGroupMk) T) =
    F2Duality.twoSpan (Additive (ClassGroup FactorIntegers)) T := by
  apply Elkies28.LocalizedClassInterface.twoSpan_insert_eq_of_mem
  exact F2Duality.twoSpan_mono _ (Set.empty_subset T) simple_mem_twoSpan_empty

/-- The same exact relation after extension to the literal small localization. -/
theorem small_extendedHom_relation :
    (2 : ℕ) • Additive.ofMul
        (ClassGroup.extendedHom FactorIntegers
          (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer FactorField)
          fw.classGroupMk) +
      Additive.ofMul
        (ClassGroup.extendedHom FactorIntegers
          (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer FactorField)
          fu.classGroupMk) = 0 := by
  exact ofK28_extendedHom_two_nsmul_add_eq_zero w u
    classGroupMk_ramified_sq_mul_simple_eq_one

/-- The simple localized class is redundant modulo squares. -/
theorem small_simple_mem_twoSpan_empty :
    Additive.ofMul
      (ClassGroup.extendedHom FactorIntegers
        (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer FactorField)
        fu.classGroupMk) ∈
      F2Duality.twoSpan
        (Additive (ClassGroup
          (Elkies28.LargeRamifiedFactorCover.smallPlaces.integer FactorField))) ∅ := by
  exact Elkies28.LocalizedClassInterface.mem_twoSpan_empty_of_two_nsmul_add_eq_zero
    small_extendedHom_relation

end
end Elkies28.SeventeenFibre.Factor

#print sig Elkies28.SeventeenFibre.primesOver_eq_pair
#print sig Elkies28.SeventeenFibre.span_eq_ramified_sq_mul_simple
#print sig Elkies28.SeventeenFibre.Factor.fibre_eq_pair
#print sig Elkies28.SeventeenFibre.Factor.fibre_subset_smallPlaces
#print sig Elkies28.SeventeenFibre.Factor.factor_class_relation
#print sig Elkies28.SeventeenFibre.Factor.simple_mem_twoSpan_empty
#print sig Elkies28.SeventeenFibre.Factor.twoSpan_insert_simple
#print sig Elkies28.SeventeenFibre.Factor.small_extendedHom_relation
#print sig Elkies28.SeventeenFibre.Factor.small_simple_mem_twoSpan_empty

#print axioms Elkies28.SeventeenFibre.primesOver_eq_pair
#print axioms Elkies28.SeventeenFibre.span_eq_ramified_sq_mul_simple
#print axioms Elkies28.SeventeenFibre.Factor.fibre_eq_pair
#print axioms Elkies28.SeventeenFibre.Factor.fibre_subset_smallPlaces
#print axioms Elkies28.SeventeenFibre.Factor.factor_class_relation
#print axioms Elkies28.SeventeenFibre.Factor.simple_mem_twoSpan_empty
#print axioms Elkies28.SeventeenFibre.Factor.twoSpan_insert_simple
#print axioms Elkies28.SeventeenFibre.Factor.small_extendedHom_relation
#print axioms Elkies28.SeventeenFibre.Factor.small_simple_mem_twoSpan_empty
