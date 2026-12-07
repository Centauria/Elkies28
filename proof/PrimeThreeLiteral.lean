import K28PrimeThree
import FactorRingTransport
import PrimeAboveFibres
import BadPrimePlaces

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.PrimeThreeLiteral

noncomputable section

open Elkies28.FactorRingTransport
open Elkies28.K28PrimeThree

/-- Transport prime ideals over `ℤ` through a ring equivalence. -/
noncomputable def primesOverRingEquiv {B C : Type*} [CommRing B] [CommRing C]
    [Algebra ℤ B] [Algebra ℤ C] (e : B ≃+* C)
    (he : ∀ z : ℤ, e (algebraMap ℤ B z) = algebraMap ℤ C z) (p : Ideal ℤ) :
    p.primesOver B ≃ p.primesOver C :=
  Set.BijOn.equiv (fun Q : Ideal B => Ideal.map (e : B →+* C) Q)
    ⟨fun Q hQ => by
        letI : Q.IsPrime := hQ.1
        letI : Q.LiesOver p := hQ.2
        exact ⟨Ideal.map_isPrime_of_equiv e,
          Ideal.map_equiv_liesOver Q p (AlgEquiv.ofRingEquiv he)⟩,
      fun Q₁ hQ₁ Q₂ hQ₂ h => by
        have h' := congrArg (Ideal.comap (e : B →+* C)) h
        simpa only [Ideal.comap_map_of_bijective (e : B →+* C) e.bijective] using h',
      fun P hP => by
        letI : P.IsPrime := hP.1
        letI : P.LiesOver p := hP.2
        have heSymm : ∀ z : ℤ, e.symm (algebraMap ℤ C z) = algebraMap ℤ B z := by
          intro z
          apply e.injective
          rw [e.apply_symm_apply, he]
        let Q : Ideal B := Ideal.map (e.symm : C →+* B) P
        have hQprime : Q.IsPrime := Ideal.map_isPrime_of_equiv e.symm
        have hQover : Q.LiesOver p :=
          Ideal.map_equiv_liesOver P p (AlgEquiv.ofRingEquiv heSymm)
        exact ⟨Q, ⟨hQprime, hQover⟩, Ideal.map_of_equiv e.symm⟩⟩

/-- The actual factor ring and K28 maximal order have isomorphic prime fibres
above the same rational integer ideal. -/
noncomputable def factorPrimesOverEquiv_K28 (p : Ideal ℤ) :
    p.primesOver FactorIntegers ≃ p.primesOver (𝓞 K28Cubic.K) :=
  primesOverRingEquiv factorIntegersRingEquiv_K28 (fun z => by
    simp only [algebraMap_int_eq]
    exact map_intCast factorIntegersRingEquiv_K28 z) p

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- The rational height-one place canonically associated to `3`. -/
noncomputable def v3 : HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm ⟨3, by norm_num⟩

 theorem natGenerator_v3 : Rat.HeightOneSpectrum.natGenerator v3 = 3 := by
  exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply
    ⟨3, by norm_num⟩)

 theorem v3_mem_badPrimes : v3 ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) := by
  rw [Elkies28.BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd, natGenerator_v3]
  norm_num [ElkiesBK.ΔZ, ElkiesBK.C, ElkiesBK.P1, ElkiesBK.P2]

/-- The literal place ideal and `(3)` are identified by the canonical rational
integer equivalence. -/
theorem under_intEquiv_comap (Q : Ideal FactorIntegers) :
    Q.under ℤ = (Q.under (𝓞 ℚ)).comap
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm := by
  change Ideal.comap (algebraMap ℤ FactorIntegers) Q =
    Ideal.comap (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom
      (Ideal.comap (algebraMap (𝓞 ℚ) FactorIntegers) Q)
  rw [Ideal.comap_comap]
  congr 1
  exact RingHom.ext_int _ _

 theorem span_three_eq_v3_map :
    Ideal.span {(3 : ℤ)} = v3.asIdeal.map
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
  simpa only [natGenerator_v3, Nat.cast_ofNat] using
    (Rat.HeightOneSpectrum.span_natGenerator v3)

 theorem under_intEquiv_map (Q : Ideal FactorIntegers) :
    Q.under ℤ = (Q.under (𝓞 ℚ)).map
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
  calc
    Q.under ℤ = (Q.under (𝓞 ℚ)).comap
        (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm := under_intEquiv_comap Q
    _ = (Q.under (𝓞 ℚ)).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) :=
      (Ideal.map_comap_of_equiv (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).symm

 theorem map_intEquiv_injective {I J : Ideal (𝓞 ℚ)}
    (h : I.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) =
      J.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))) : I = J := by
  have h' := congrArg (Ideal.comap (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))) h
  simpa only [Ideal.comap_map_of_bijective _
    (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective] using h'

 theorem liesOver_v3_iff_three (Q : Ideal FactorIntegers) :
    Q.LiesOver v3.asIdeal ↔ Q.LiesOver (Ideal.span {(3 : ℤ)}) := by
  constructor
  · intro h
    refine ⟨?_⟩
    calc
      Ideal.span {(3 : ℤ)} = v3.asIdeal.map
          (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := span_three_eq_v3_map
      _ = (Q.under (𝓞 ℚ)).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := congrArg
        (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))) h.over
      _ = Q.under ℤ := (under_intEquiv_map Q).symm
  · intro h
    refine ⟨?_⟩
    apply map_intEquiv_injective
    calc
      v3.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) =
          Ideal.span {(3 : ℤ)} := span_three_eq_v3_map.symm
      _ = Q.under ℤ := h.over
      _ = (Q.under (𝓞 ℚ)).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) :=
        under_intEquiv_map Q

/-- Identity map on prime ideals, changing only the presentation of the base
ideal under the canonical rational-integer equivalence. -/
noncomputable def primesOverV3EquivThree :
    v3.asIdeal.primesOver FactorIntegers ≃
      (Ideal.span {(3 : ℤ)}).primesOver FactorIntegers :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun Q => by
    change Q.IsPrime ∧ Q.LiesOver v3.asIdeal ↔
      Q.IsPrime ∧ Q.LiesOver (Ideal.span {(3 : ℤ)})
    rw [liesOver_v3_iff_three])

/-- Over an arbitrary rational height-one place, lying over its ideal is
equivalent to lying over the integer ideal generated by its canonical prime. -/
theorem liesOver_iff_span_natGenerator (v : HeightOneSpectrum (𝓞 ℚ))
    (Q : Ideal FactorIntegers) :
    Q.LiesOver v.asIdeal ↔
      Q.LiesOver (Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)}) := by
  constructor
  · intro h
    refine ⟨?_⟩
    calc
      Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)} =
          v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) :=
        Rat.HeightOneSpectrum.span_natGenerator v
      _ = (Q.under (𝓞 ℚ)).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := congrArg
        (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))) h.over
      _ = Q.under ℤ := (under_intEquiv_map Q).symm
  · intro h
    refine ⟨?_⟩
    apply map_intEquiv_injective
    calc
      v.asIdeal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) =
          Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)} :=
        (Rat.HeightOneSpectrum.span_natGenerator v).symm
      _ = Q.under ℤ := h.over
      _ = (Q.under (𝓞 ℚ)).map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) :=
        under_intEquiv_map Q

/-- Change the base presentation of a prime fibre from a literal rational
height-one place to its canonical integer prime. -/
noncomputable def primesOverEquivSpanNatGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.primesOver FactorIntegers ≃
      (Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)}).primesOver FactorIntegers :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun Q => by
    change Q.IsPrime ∧ Q.LiesOver v.asIdeal ↔ Q.IsPrime ∧
      Q.LiesOver (Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)})
    rw [liesOver_iff_span_natGenerator])

/-- Uniform transport of every literal under-fibre to the corresponding K28
prime-ideal fibre over the ordinary integer span.  This is the naturality step
needed before feeding any K28 splitting certificate into the 26-place sum. -/
theorem card_underFiber_eq_K28_span_natGenerator (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v} =
      Nat.card ((Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)}).primesOver
        (𝓞 K28Cubic.K)) := by
  calc
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v} =
        Nat.card (v.asIdeal.primesOver FactorIntegers) :=
      Nat.card_congr (Elkies28.UnitSquares.underFiberEquivPrimesOver v)
    _ = Nat.card ((Ideal.span
        {(Rat.HeightOneSpectrum.natGenerator v : ℤ)}).primesOver FactorIntegers) :=
      Nat.card_congr (primesOverEquivSpanNatGenerator v)
    _ = _ := Nat.card_congr (factorPrimesOverEquiv_K28 _)

/-- The actual literal `under`-fibre of the normalized factor over the bad
place `v3` has exactly three elements. -/
theorem card_underFiber_v3 :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v3} = 3 := by
  calc
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v3} =
        Nat.card (v3.asIdeal.primesOver FactorIntegers) :=
      Nat.card_congr (Elkies28.UnitSquares.underFiberEquivPrimesOver v3)
    _ = Nat.card ((Ideal.span {(3 : ℤ)}).primesOver FactorIntegers) :=
      Nat.card_congr primesOverV3EquivThree
    _ = Nat.card ((Ideal.span {(3 : ℤ)}).primesOver (𝓞 K28Cubic.K)) :=
      Nat.card_congr (factorPrimesOverEquiv_K28 (Ideal.span {(3 : ℤ)}))
    _ = 3 := card_primesOver_three

/-- `v3` as an element of the literal bad-prime indexing set. -/
noncomputable def v3bad : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) :=
  ⟨v3, v3_mem_badPrimes⟩

 theorem card_underFiber_v3bad :
    Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v3bad.1} = 3 :=
  card_underFiber_v3

#print axioms Elkies28.PrimeThreeLiteral.primesOverRingEquiv
#print axioms Elkies28.PrimeThreeLiteral.factorPrimesOverEquiv_K28
#print axioms Elkies28.PrimeThreeLiteral.liesOver_iff_span_natGenerator
#print axioms Elkies28.PrimeThreeLiteral.card_underFiber_eq_K28_span_natGenerator
#print axioms Elkies28.PrimeThreeLiteral.card_underFiber_v3
#print axioms Elkies28.PrimeThreeLiteral.card_underFiber_v3bad

end
end Elkies28.PrimeThreeLiteral
