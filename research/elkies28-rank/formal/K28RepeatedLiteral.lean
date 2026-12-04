import K28RepeatedRoots
import PrimeThreeLiteral

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace Elkies28.K28RepeatedLiteral

noncomputable section

open Elkies28.FactorRingTransport Elkies28.PrimeThreeLiteral
open Elkies28.K28RepeatedRoots


local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The rational height-one place attached to a named prime. -/
noncomputable def place (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩

theorem natGenerator_place (p : ℕ) (hp : p.Prime) :
    Rat.HeightOneSpectrum.natGenerator (place p hp) = p :=
  congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)

/-- If a named-prime K28 certificate is available, the corresponding literal
normalized-factor under-fibre has the same cardinality. -/
theorem card_underFiber_place_two (p : ℕ) (hp : p.Prime)
    (hcard : Nat.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2) :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = place p hp} = 2 := by
  calc
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = place p hp} =
        Nat.card ((Ideal.span {(Rat.HeightOneSpectrum.natGenerator (place p hp) : ℤ)}).primesOver
          (𝓞 K28Cubic.K)) := card_underFiber_eq_K28_span_natGenerator (place p hp)
    _ = 2 := by rw [natGenerator_place]; exact hcard

namespace Big48463

theorem place_mem : place 48463 (by norm_num) ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
  rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd, natGenerator_place]
  norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2]

noncomputable def vbad : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  ⟨place 48463 (by norm_num), place_mem⟩

theorem card_underFiber_vbad :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = vbad.1} = 2 :=
  card_underFiber_place_two 48463 (by norm_num) Big48463.card_primesOver

#print axioms Elkies28.K28RepeatedLiteral.Big48463.card_underFiber_vbad

end Big48463

namespace Big20650099

theorem place_mem : place 20650099 (by norm_num) ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
  rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd, natGenerator_place]
  norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2]

noncomputable def vbad : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  ⟨place 20650099 (by norm_num), place_mem⟩

theorem card_underFiber_vbad :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = vbad.1} = 2 :=
  card_underFiber_place_two 20650099 (by norm_num) Big20650099.card_primesOver

#print axioms Elkies28.K28RepeatedLiteral.Big20650099.card_underFiber_vbad

end Big20650099

namespace BigP1

theorem place_mem : place ElkiesBK.P1 Elkies28.Pratt.prime_P1 ∈
    ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
  rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd, natGenerator_place]
  norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2]

noncomputable def vbad : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  ⟨place ElkiesBK.P1 Elkies28.Pratt.prime_P1, place_mem⟩

theorem card_underFiber_vbad :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = vbad.1} = 2 :=
  card_underFiber_place_two ElkiesBK.P1 Elkies28.Pratt.prime_P1 BigP1.card_primesOver

#print axioms Elkies28.K28RepeatedLiteral.BigP1.card_underFiber_vbad

end BigP1

namespace BigP2

theorem place_mem : place ElkiesBK.P2 Elkies28.Pratt.prime_P2 ∈
    ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
  rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd, natGenerator_place]
  norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2]

noncomputable def vbad : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  ⟨place ElkiesBK.P2 Elkies28.Pratt.prime_P2, place_mem⟩

theorem card_underFiber_vbad :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = vbad.1} = 2 :=
  card_underFiber_place_two ElkiesBK.P2 Elkies28.Pratt.prime_P2 BigP2.card_primesOver

#print axioms Elkies28.K28RepeatedLiteral.BigP2.card_underFiber_vbad

end BigP2
end
end Elkies28.K28RepeatedLiteral
