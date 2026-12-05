import K28SmallLocalization
import PrimeThreeLiteral

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28SmallLocalization

noncomputable section

open scoped Classical
open Elkies28.FactorRingTransport
open Elkies28.K28SmallResidueTwo
open Elkies28.K28SmallResidueTwo.Factor

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The literal rational height-one place attached to a prime number. -/
noncomputable def rationalPlace (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩

lemma natGenerator_rationalPlace (p : ℕ) (hp : p.Prime) :
    Rat.HeightOneSpectrum.natGenerator (rationalPlace p hp) = p := by
  exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)

lemma rationalPlace_mem_badPrimes (p : ℕ) (hp : p.Prime)
    (hd : p ∣ 2 * ElkiesBK.ΔZ) :
    rationalPlace p hp ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
  rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd,
    natGenerator_rationalPlace]
  exact hd

/-- Contraction of a transported K28 prime to the rational integers is
functorial and is therefore the same prime ideal `(p)`. -/
lemma transported_under_rationalPlace_ideal (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    ((factorHeightOneSpectrumEquiv_K28.symm v).asIdeal.under (𝓞 ℚ)) =
      (rationalPlace p hp).asIdeal := by
  apply Elkies28.PrimeThreeLiteral.map_intEquiv_injective
  rw [← Elkies28.PrimeThreeLiteral.under_intEquiv_map]
  rw [← Rat.HeightOneSpectrum.span_natGenerator, natGenerator_rationalPlace]
  change Ideal.comap (algebraMap ℤ FactorIntegers)
    (Ideal.comap (factorIntegersRingEquiv_K28 : FactorIntegers →+* 𝓞 K28Cubic.K)
      v.asIdeal) = Ideal.span {(p : ℤ)}
  rw [Ideal.comap_comap]
  have he : (factorIntegersRingEquiv_K28 : FactorIntegers →+* 𝓞 K28Cubic.K).comp
      (algebraMap ℤ FactorIntegers) = algebraMap ℤ (𝓞 K28Cubic.K) :=
    RingHom.ext_int _ _
  rw [he]
  exact hv.over.symm

/-- The normalized factor transport sends a prime over `p` to the fibre over
the literal rational place `p`. -/
lemma transported_under_rationalPlace (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) :
    (factorHeightOneSpectrumEquiv_K28.symm v).under (𝓞 ℚ) = rationalPlace p hp := by
  apply HeightOneSpectrum.ext
  exact transported_under_rationalPlace_ideal p hp v hv

/-- All places above the twelve rational bad places, on the actual normalized
factor integral closure. -/
abbrev allBadPlaces : Set (HeightOneSpectrum FactorIntegers) :=
  Elkies28.NormalFactor.FactorPrimesAbove ElkiesDescent.e28Normal
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor

lemma transported_mem_allBadPlaces (p : ℕ) (hp : p.Prime)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hbad : rationalPlace p hp ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :
    factorHeightOneSpectrumEquiv_K28.symm v ∈ allBadPlaces := by
  apply (HeightOneSpectrum.mem_primesAbove_iff (𝓞 ℚ) FactorIntegers
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (factorHeightOneSpectrumEquiv_K28.symm v)).mpr
  rw [transported_under_rationalPlace p hp v hv]
  exact hbad

private lemma seven_bad : rationalPlace 7 (by norm_num) ∈
    ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  rationalPlace_mem_badPrimes 7 (by norm_num) (by
    norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2])

private lemma eleven_bad : rationalPlace 11 (by norm_num) ∈
    ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  rationalPlace_mem_badPrimes 11 (by norm_num) (by
    norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2])

private lemma thirteen_bad : rationalPlace 13 (by norm_num) ∈
    ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  rationalPlace_mem_badPrimes 13 (by norm_num) (by
    norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2])

/-- The six explicit primes are members of the literal bad-place set. -/
theorem sevenVOne_mem_allBadPlaces : sevenVOne ∈ allBadPlaces :=
  transported_mem_allBadPlaces 7 (by norm_num) Seven.vOne Seven.primeOne.2.2 seven_bad

theorem sevenVTwo_mem_allBadPlaces : sevenVTwo ∈ allBadPlaces :=
  transported_mem_allBadPlaces 7 (by norm_num) Seven.vTwo Seven.primeTwo.2.2 seven_bad

theorem elevenVOne_mem_allBadPlaces : elevenVOne ∈ allBadPlaces :=
  transported_mem_allBadPlaces 11 (by norm_num) Eleven.vOne Eleven.primeOne.2.2 eleven_bad

theorem elevenVTwo_mem_allBadPlaces : elevenVTwo ∈ allBadPlaces :=
  transported_mem_allBadPlaces 11 (by norm_num) Eleven.vTwo Eleven.primeTwo.2.2 eleven_bad

theorem thirteenVOne_mem_allBadPlaces : thirteenVOne ∈ allBadPlaces :=
  transported_mem_allBadPlaces 13 (by norm_num) Thirteen.vOne Thirteen.primeOne.2.2 thirteen_bad

theorem thirteenVTwo_mem_allBadPlaces : thirteenVTwo ∈ allBadPlaces :=
  transported_mem_allBadPlaces 13 (by norm_num) Thirteen.vTwo Thirteen.primeTwo.2.2 thirteen_bad

end
end Elkies28.K28SmallLocalization

#print sig Elkies28.K28SmallLocalization.transported_under_rationalPlace
#print sig Elkies28.K28SmallLocalization.sevenVTwo_mem_allBadPlaces
#print axioms Elkies28.K28SmallLocalization.transported_under_rationalPlace
#print axioms Elkies28.K28SmallLocalization.sevenVOne_mem_allBadPlaces
#print axioms Elkies28.K28SmallLocalization.sevenVTwo_mem_allBadPlaces
#print axioms Elkies28.K28SmallLocalization.elevenVOne_mem_allBadPlaces
#print axioms Elkies28.K28SmallLocalization.elevenVTwo_mem_allBadPlaces
#print axioms Elkies28.K28SmallLocalization.thirteenVOne_mem_allBadPlaces
#print axioms Elkies28.K28SmallLocalization.thirteenVTwo_mem_allBadPlaces
