import NonScalar.ClassRowFinal
import NonScalar.SmallPlaceDistinct
import NonScalar.ScaledFactorization
import NonScalar.GeneratedPilotScaled.Ordinary

/-!
# Assembly of the actual scaled pilot prime-power products

The finite lists already carry their own index order.  Pairwise distinctness is
proved by separating the fifteen small places, the three auxiliary quadratic
places, and the genuinely certified ordinary positions.  No global injectivity
of the 92,641-place family is asserted.  Norm evaluation likewise uses the
actual ordinary certificates and the small-place absolute-norm theorems.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.PilotScaledAssembly

open Elkies28.K28CompactRoot Elkies28.K28OrdinaryPresentation
open Elkies28.NonScalar.ClassRowFinal
open Elkies28.NonScalar.SmallPlaceDistinct

noncomputable section

/-- The retained branch of the actual extended family. -/
theorem extendedPrime_eq_ordinaryPrime (i : Fin 92641) (hi : i.val < 92638) :
    extendedPrime i = ordinaryPrime ⟨i.val, hi⟩ := by
  simp [ClassRowFinal.extendedPrime, hi]

/-- The first fifteen coordinates are exactly the bounded small-place family. -/
theorem extendedPrime_eq_smallPlace {i : Fin 92641} (hi : i.val < 15) :
    extendedPrime i = smallPlace ⟨i.val, hi⟩ := by
  change extendedPrime (Fin.castAdd 92626 ⟨i.val, hi⟩) = smallPlace ⟨i.val, hi⟩
  generalize (⟨i.val, hi⟩ : Fin 15) = j
  fin_cases j <;>
    simp [ClassRowFinal.extendedPrime, SmallPlaceDistinct.smallPlace]

/-- The last three coordinates are exactly the auxiliary quadratic family. -/
theorem extendedPrime_eq_auxiliaryPlace {i : Fin 92641} (hi : 92638 ≤ i.val) :
    extendedPrime i = auxiliaryPlace ⟨i.val - 92638, by omega⟩ := by
  simp [ClassRowFinal.extendedPrime, SmallPlaceDistinct.auxiliaryPlace,
    Nat.not_lt.mpr hi]

/-- Ordinary membership in one of the generated finite lists gives the actual
retained coordinate and its equality with the extended family. -/
theorem exists_extendedPrime_ordinary_of_mem {positions : List (Fin 92638)}
    {i : Fin 92641} (hi : i.val ∈ positions.map Fin.val) :
    ∃ j, j ∈ positions ∧ i = Fin.castAdd 3 j ∧ extendedPrime i = ordinaryPrime j := by
  obtain ⟨j, hj, hji⟩ := List.mem_map.mp hi
  have hcast : i = Fin.castAdd 3 j := Fin.ext hji.symm
  refine ⟨j, hj, hcast, ?_⟩
  rw [hcast]
  exact ClassRowFinal.extendedPrime_castAdd j

/-- Recover a genuine RootCert from the generated list equality. -/
theorem ordinary_cert_of_mem {positions : List (Fin 92638)}
    {certificates : List RootCert}
    (hmap : positions.map ordinaryPrime = certificates.map primeOfCert)
    {j : Fin 92638} (hj : j ∈ positions) :
    ∃ c, c ∈ certificates ∧ ordinaryPrime j = primeOfCert c := by
  have hm : ordinaryPrime j ∈ positions.map ordinaryPrime :=
    List.mem_map.mpr ⟨j, hj, rfl⟩
  rw [hmap] at hm
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
  exact ⟨c, hc, hce.symm⟩

/-- Pairwise distinctness of a sorted scaled list.  The ordinary certificates
are used only at coordinates actually occurring in that list. -/
theorem pairwise_extendedPrime_of_sorted
    (xs : List (Fin 92641 × ℕ))
    (positions : List (Fin 92638)) (certificates : List RootCert)
    (hsorted : xs.Pairwise fun a b => a.1 < b.1)
    (hcoverage : ∀ p ∈ xs, p.1.val < 15 ∨ 92638 ≤ p.1.val ∨
      p.1.val ∈ positions.map Fin.val)
    (hnodup : positions.Nodup)
    (hmap : positions.map ordinaryPrime = certificates.map primeOfCert)
    (hkeys : certificates.Pairwise fun c d =>
      GeneratedPilotScaled.rootKey c ≠ GeneratedPilotScaled.rootKey d)
    (hp : ∀ c ∈ certificates, 29 ≤ c.p) :
    xs.Pairwise fun a b => extendedPrime a.1 ≠ extendedPrime b.1 := by
  have hvalues : (positions.map ordinaryPrime).Nodup := by
    rw [hmap]
    exact GeneratedPilotScaled.pairwise_primeOfCert_of_pairwise_rootKey
      certificates hkeys
  have hinj := (List.nodup_map_iff_inj_on hnodup).mp hvalues
  refine hsorted.imp_of_mem ?_
  intro a b ha hb hab
  have habne : a.1 ≠ b.1 := ne_of_lt hab
  rcases hcoverage a ha with haS | haRest
  · rcases hcoverage b hb with hbS | hbRest
    · rw [extendedPrime_eq_smallPlace haS, extendedPrime_eq_smallPlace hbS]
      apply smallPlace_pairwise_ne
      intro h
      exact habne (Fin.ext (congrArg (fun j : Fin 15 => j.val) h))
    · rcases hbRest with hbA | hbO
      · rw [extendedPrime_eq_smallPlace haS, extendedPrime_eq_auxiliaryPlace hbA]
        exact smallPlace_ne_auxiliaryPlace _ _
      · obtain ⟨j, hj, _, hja⟩ := exists_extendedPrime_ordinary_of_mem hbO
        obtain ⟨c, hc, hce⟩ := ordinary_cert_of_mem hmap hj
        rw [extendedPrime_eq_smallPlace haS, hja]
        exact (ordinaryPrime_ne_smallPlace_of_cert j c hce _ (hp c hc)).symm
  · rcases haRest with haA | haO
    · rcases hcoverage b hb with hbS | hbRest
      · rw [extendedPrime_eq_auxiliaryPlace haA, extendedPrime_eq_smallPlace hbS]
        exact (smallPlace_ne_auxiliaryPlace _ _).symm
      · rcases hbRest with hbA | hbO
        · rw [extendedPrime_eq_auxiliaryPlace haA, extendedPrime_eq_auxiliaryPlace hbA]
          apply auxiliaryPlace_pairwise_ne
          intro h
          apply habne
          apply Fin.ext
          have hval := congrArg (fun j : Fin 3 => j.val) h
          dsimp only at hval
          omega
        · obtain ⟨j, hj, _, hja⟩ := exists_extendedPrime_ordinary_of_mem hbO
          obtain ⟨c, hc, hce⟩ := ordinary_cert_of_mem hmap hj
          rw [extendedPrime_eq_auxiliaryPlace haA, hja]
          exact (ordinaryPrime_ne_auxiliaryPlace_of_cert j c hce _ (hp c hc)).symm
    · rcases hcoverage b hb with hbS | hbRest
      · obtain ⟨j, hj, _, hja⟩ := exists_extendedPrime_ordinary_of_mem haO
        obtain ⟨c, hc, hce⟩ := ordinary_cert_of_mem hmap hj
        rw [hja, extendedPrime_eq_smallPlace hbS]
        exact ordinaryPrime_ne_smallPlace_of_cert j c hce _ (hp c hc)
      · rcases hbRest with hbA | hbO
        · obtain ⟨j, hj, _, hja⟩ := exists_extendedPrime_ordinary_of_mem haO
          obtain ⟨c, hc, hce⟩ := ordinary_cert_of_mem hmap hj
          rw [hja, extendedPrime_eq_auxiliaryPlace hbA]
          exact ordinaryPrime_ne_auxiliaryPlace_of_cert j c hce _ (hp c hc)
        · obtain ⟨j, hj, hai, hja⟩ := exists_extendedPrime_ordinary_of_mem haO
          obtain ⟨k, hk, hbi, hkb⟩ := exists_extendedPrime_ordinary_of_mem hbO
          rw [hja, hkb]
          intro heq
          have hjk : j = k := hinj j hj k hk heq
          apply habne
          exact hai.trans ((congrArg (Fin.castAdd 3) hjk).trans hbi.symm)

/-- Norm of the actual integral product, before evaluating individual primes. -/
theorem absNorm_integralPrimePowerProduct
    (v : Fin 92641 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (xs : List (Fin 92641 × ℕ)) :
    (K28NonScalar.integralPrimePowerProduct v xs).absNorm =
      (xs.map fun x => (v x.1).asIdeal.absNorm ^ x.2).prod := by
  rw [ScaledFactorization.integralPrimePowerProduct_eq_primePowerProduct]
  rw [K28NonScalar.Factorization.absNorm_primePowerProduct]
  simp only [List.map_map, Function.comp_def]

/-- Absolute norm on any of the first fifteen extended coordinates. -/
theorem extendedPrime_absNorm_of_small {i : Fin 92641} (hi : i.val < 15) :
    (extendedPrime i).asIdeal.absNorm =
      smallRationalPrime ⟨i.val, hi⟩ := by
  rw [extendedPrime_eq_smallPlace hi, smallPlace_absNorm,
    smallColumn_rationalPrime]

@[simp] theorem extendedPrime_absNorm_92638 :
    (extendedPrime ⟨92638, by decide⟩).asIdeal.absNorm = 49 := by
  rw [ClassRowFinal.extendedPrime_aux_92638]
  exact PilotPrimeSemantics.auxiliary_seven_absNorm

@[simp] theorem extendedPrime_absNorm_92639 :
    (extendedPrime ⟨92639, by decide⟩).asIdeal.absNorm = 121 := by
  rw [ClassRowFinal.extendedPrime_aux_92639]
  exact PilotPrimeSemantics.auxiliary_eleven_absNorm

@[simp] theorem extendedPrime_absNorm_92640 :
    (extendedPrime ⟨92640, by decide⟩).asIdeal.absNorm = 169 := by
  rw [ClassRowFinal.extendedPrime_aux_92640]
  exact PilotPrimeSemantics.auxiliary_thirteen_absNorm

private theorem seven_vOne_eq_column008 :
    Elkies28.K28SmallResidueTwo.Seven.vOne = Elkies28.K28Special.column008.prime := by
  apply HeightOneSpectrum.ext
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact Elkies28.K28SmallResidueTwo.Seven.vOne_eq_span.trans
    (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28PrimeSeven.eta 7
      (Elkies28.K28Special.Qadd 4)
      Elkies28.K28PrimeSeven.not_seven_dvd_exponent_eta Elkies28.K28Special.Seven.mem4).symm

private theorem eleven_vOne_eq_column009 :
    Elkies28.K28SmallResidueTwo.Eleven.vOne = Elkies28.K28Special.column009.prime := by
  apply HeightOneSpectrum.ext
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact Elkies28.K28SmallResidueTwo.Eleven.vOne_eq_span.trans
    (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28EtaGenerator.eta 11
      (Elkies28.K28Special.Qadd 3)
      Elkies28.K28PrimeElevenThirteen.Eleven.not_dvd_exponent Elkies28.K28Special.Eleven.mem3).symm

private theorem thirteen_vOne_eq_column010 :
    Elkies28.K28SmallResidueTwo.Thirteen.vOne = Elkies28.K28Special.column010.prime := by
  apply HeightOneSpectrum.ext
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact Elkies28.K28SmallResidueTwo.Thirteen.vOne_eq_span.trans
    (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28EtaGenerator.eta 13
      (Elkies28.K28Special.Qadd 9)
      Elkies28.K28PrimeElevenThirteen.Thirteen.not_dvd_exponent Elkies28.K28Special.Thirteen.mem9).symm

/-- The common denominator is exactly the existing principal `c1` product.
This proof uses only the actual generated denominator list and named special
columns; it does not import the separate row-16 sparse development. -/
theorem pilotDenominator_factorization :
    K28NonScalar.integralPrimePowerProduct extendedPrime
      GeneratedPilotScaled.pilotDenominatorList =
        Ideal.span {(K28Cubic.c1 : 𝓞 K28Cubic.K)} := by
  simp only [K28NonScalar.integralPrimePowerProduct,
    GeneratedPilotScaled.pilotDenominatorList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00000]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00001]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00005]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00006]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00007]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00008]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00009]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00010]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00011]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00012]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00013]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00014]
  simp only [Elkies28.K28Special.column000, Elkies28.K28Special.column001,
    Elkies28.K28Column.ofPrime, Elkies28.K28Special.Two.thetaAddOnePrime,
    Elkies28.K28DyadicRelation.dyadicThetaPrime]
  rw [← seven_vOne_eq_column008, ← eleven_vOne_eq_column009,
    ← thirteen_vOne_eq_column010,
    ClassRowFinal.extendedPrime_aux_92638,
    ClassRowFinal.extendedPrime_aux_92639, ClassRowFinal.extendedPrime_aux_92640,
    Elkies28.NonScalar.span_c1_factorization]
  ring

end
