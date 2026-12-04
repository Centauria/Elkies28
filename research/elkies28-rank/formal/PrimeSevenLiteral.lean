import K28PrimeSeven
import PrimeThreeLiteral

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.PrimeSevenLiteral

noncomputable section

open Elkies28.FactorRingTransport
open Elkies28.K28PrimeSeven

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The rational height-one place canonically associated to `7`. -/
noncomputable def v7 : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨7, by norm_num⟩

 theorem natGenerator_v7 : Rat.HeightOneSpectrum.natGenerator v7 = 7 := by
  exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply
    ⟨7, by norm_num⟩)

 theorem v7_mem_badPrimes : v7 ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
  rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd, natGenerator_v7]
  norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2]

 theorem card_underFiber_v7 :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v7} = 2 := by
  calc
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v7} =
        Nat.card ((Ideal.span {(Rat.HeightOneSpectrum.natGenerator v7 : ℤ)}).primesOver
          (𝓞 K28Cubic.K)) :=
      Elkies28.PrimeThreeLiteral.card_underFiber_eq_K28_span_natGenerator v7
    _ = Nat.card ((Ideal.span {(7 : ℤ)}).primesOver (𝓞 K28Cubic.K)) := by
      simp only [natGenerator_v7, Nat.cast_ofNat]
    _ = 2 := card_primesOver_seven

/-- `v7` as an element of the literal bad-prime indexing set. -/
noncomputable def v7bad : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  ⟨v7, v7_mem_badPrimes⟩

/-- The actual normalized-factor under-fibre above the bad place seven has
exactly two elements. -/
 theorem card_underFiber_v7bad :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v7bad.1} = 2 :=
  card_underFiber_v7

#print axioms Elkies28.PrimeSevenLiteral.natGenerator_v7
#print axioms Elkies28.PrimeSevenLiteral.v7_mem_badPrimes
#print axioms Elkies28.PrimeSevenLiteral.card_underFiber_v7
#print axioms Elkies28.PrimeSevenLiteral.card_underFiber_v7bad

end
end Elkies28.PrimeSevenLiteral
