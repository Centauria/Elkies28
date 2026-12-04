import K28PrimeFive
import PrimeThreeLiteral

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.PrimeFiveLiteral

noncomputable section

open Elkies28.FactorRingTransport
open Elkies28.K28PrimeFive

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The rational height-one place canonically associated to `5`. -/
noncomputable def v5 : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨5, by norm_num⟩

 theorem natGenerator_v5 : Rat.HeightOneSpectrum.natGenerator v5 = 5 := by
  exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply
    ⟨5, by norm_num⟩)

 theorem v5_mem_badPrimes : v5 ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
  rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd, natGenerator_v5]
  norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2]

 theorem card_underFiber_v5 :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v5} = 3 := by
  calc
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v5} =
        Nat.card ((Ideal.span {(Rat.HeightOneSpectrum.natGenerator v5 : ℤ)}).primesOver
          (𝓞 K28Cubic.K)) :=
      Elkies28.PrimeThreeLiteral.card_underFiber_eq_K28_span_natGenerator v5
    _ = Nat.card ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K)) := by
      simp only [natGenerator_v5, Nat.cast_ofNat]
    _ = 3 := card_primesOver_five

/-- `v5` as an element of the literal bad-prime indexing set. -/
noncomputable def v5bad : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  ⟨v5, v5_mem_badPrimes⟩

/-- The actual normalized-factor under-fibre above the bad place five has
exactly three elements. -/
 theorem card_underFiber_v5bad :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v5bad.1} = 3 :=
  card_underFiber_v5

#print axioms Elkies28.PrimeFiveLiteral.natGenerator_v5
#print axioms Elkies28.PrimeFiveLiteral.v5_mem_badPrimes
#print axioms Elkies28.PrimeFiveLiteral.card_underFiber_v5
#print axioms Elkies28.PrimeFiveLiteral.card_underFiber_v5bad

end
end Elkies28.PrimeFiveLiteral
