/-
Controlled exhaustive summation over the twelve literal Elkies bad places.

The final theorem uses the proved cardinality at 3.  The other eleven fibre
cardinalities remain explicit hypotheses; no PARI/GP splitting value is used.
-/
import PrimeThreeLiteral

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.BadPrimeFibreSum

noncomputable section

open Elkies28.BadPrimePlaces
open Elkies28.PrimeThreeLiteral
open Elkies28.FactorRingTransport
open Elkies28.NormalFactor

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- Cardinality of the actual literal normalized-factor under-fibre. -/
def fibreCard (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
  Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v}

/-- A bad rational height-one place associated to an explicit prime. -/
noncomputable def badPlace (p : BadPrimePlaces.RationalPrime) :
    HeightOneSpectrum (𝓞 ℚ) :=
  Rat.HeightOneSpectrum.primesEquiv.symm p

/-- The actual twelve-element bad-place indexing set is equivalent to the
subtype of the already audited explicit list of rational primes. -/
noncomputable def badPrimesEquivList :
    ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) ≃
      {p : BadPrimePlaces.RationalPrime // p ∈ badPrimeList.toFinset} :=
  Equiv.subtypeEquiv
    (show HeightOneSpectrum (𝓞 ℚ) ≃ BadPrimePlaces.RationalPrime from
      Rat.HeightOneSpectrum.primesEquiv) (fun v => by
    change v ∈ ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ) ↔
      (show BadPrimePlaces.RationalPrime from
        Rat.HeightOneSpectrum.primesEquiv v) ∈ badPrimeList.toFinset
    rw [List.mem_toFinset, BadPrimePlaces.mem_badPrimeList_iff_dvd]
    exact BadPrimePlaces.mem_badPrimes_iff_natGenerator_dvd)

/-- Exhaust the literal bad-place sum by the audited twelve-entry list. -/
theorem sum_fibreCard_eq_list_sum :
    (letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ), fibreCard v.1) =
      (badPrimeList.map (fun p => fibreCard (badPlace p))).sum := by
  letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
  calc
    (∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ), fibreCard v.1) =
        ∑ p : {p : BadPrimePlaces.RationalPrime // p ∈ badPrimeList.toFinset},
          fibreCard (badPlace p.1) := by
      apply Fintype.sum_equiv badPrimesEquivList
      intro v
      change fibreCard v.1 = fibreCard
        (Rat.HeightOneSpectrum.primesEquiv.symm
          (Rat.HeightOneSpectrum.primesEquiv v.1))
      rw [Equiv.symm_apply_apply]
    _ = ∑ p ∈ badPrimeList.toFinset, fibreCard (badPlace p) := by
      exact Finset.sum_coe_sort badPrimeList.toFinset (fun p => fibreCard (badPlace p))
    _ = (badPrimeList.map (fun p => fibreCard (badPlace p))).sum := by
      exact List.sum_toFinset (fun p => fibreCard (badPlace p)) badPrimeList_nodup

/-- The same literal bad-place sum, written as twelve auditable terms. -/
theorem sum_fibreCard_eq_twelve_terms :
    (letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ), fibreCard v.1) =
      fibreCard (badPlace ⟨2, by norm_num⟩) +
      fibreCard (badPlace ⟨3, by norm_num⟩) +
      fibreCard (badPlace ⟨5, by norm_num⟩) +
      fibreCard (badPlace ⟨7, by norm_num⟩) +
      fibreCard (badPlace ⟨11, by norm_num⟩) +
      fibreCard (badPlace ⟨13, by norm_num⟩) +
      fibreCard (badPlace ⟨17, by norm_num⟩) +
      fibreCard (badPlace ⟨19, by norm_num⟩) +
      fibreCard (badPlace ⟨48463, by norm_num⟩) +
      fibreCard (badPlace ⟨20650099, by norm_num⟩) +
      fibreCard (badPlace ⟨ElkiesBK.P1, Elkies28.Pratt.prime_P1⟩) +
      fibreCard (badPlace ⟨ElkiesBK.P2, Elkies28.Pratt.prime_P2⟩) := by
  rw [sum_fibreCard_eq_list_sum]
  simp only [badPrimeList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- The explicit place at 3 is definitionally the previously constructed bad
place, up to proof irrelevance and the rational-prime equivalence. -/
theorem badPlace_three_eq_v3bad :
    badPlace ⟨3, by norm_num⟩ = v3bad.1 := by
  apply Rat.HeightOneSpectrum.primesEquiv.injective
  calc
    Rat.HeightOneSpectrum.primesEquiv (badPlace ⟨3, by norm_num⟩) =
        ⟨3, by norm_num⟩ := Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _
    _ = Rat.HeightOneSpectrum.primesEquiv v3bad.1 := by
      apply Subtype.ext
      exact natGenerator_v3.symm

/-- The three-element certificate at 3 in the explicit-list presentation. -/
theorem fibreCard_badPlace_three :
    fibreCard (badPlace ⟨3, by norm_num⟩) = 3 := by
  rw [badPlace_three_eq_v3bad]
  simpa only [fibreCard] using card_underFiber_v3bad

/-- Controlled completion of the full literal under-fibre sum.  The numerical
value at 3 is proved in `PrimeThreeLiteral`; every other value is an explicit
remaining input, rather than an asserted GP computation. -/
theorem sum_fibreCard_eq_26_of_remaining_eleven
    (h2 : fibreCard (badPlace ⟨2, by norm_num⟩) = 2)
    (h5 : fibreCard (badPlace ⟨5, by norm_num⟩) = 3)
    (h7 : fibreCard (badPlace ⟨7, by norm_num⟩) = 2)
    (h11 : fibreCard (badPlace ⟨11, by norm_num⟩) = 2)
    (h13 : fibreCard (badPlace ⟨13, by norm_num⟩) = 2)
    (h17 : fibreCard (badPlace ⟨17, by norm_num⟩) = 2)
    (h19 : fibreCard (badPlace ⟨19, by norm_num⟩) = 2)
    (h48463 : fibreCard (badPlace ⟨48463, by norm_num⟩) = 2)
    (h20650099 : fibreCard (badPlace ⟨20650099, by norm_num⟩) = 2)
    (hP1 : fibreCard (badPlace ⟨ElkiesBK.P1, Elkies28.Pratt.prime_P1⟩) = 2)
    (hP2 : fibreCard (badPlace ⟨ElkiesBK.P2, Elkies28.Pratt.prime_P2⟩) = 2) :
    (letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ),
        Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v.1} = 26) := by
  letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
  change (∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ), fibreCard v.1) = 26
  rw [sum_fibreCard_eq_twelve_terms, h2, fibreCard_badPlace_three,
    h5, h7, h11, h13, h17, h19, h48463, h20650099, hP1, hP2]

/-- Canonical rational prime of an explicit-list place. -/
theorem natGenerator_badPlace (p : BadPrimePlaces.RationalPrime) :
    Rat.HeightOneSpectrum.natGenerator (badPlace p) = p.1 :=
  congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p)

/-- A list-presented literal under-fibre is the corresponding ordinary K28
prime fibre over the integer span of its canonical prime. -/
theorem fibreCard_badPlace_eq_K28_span (p : BadPrimePlaces.RationalPrime) :
    fibreCard (badPlace p) =
      Nat.card ((Ideal.span {(p.1 : ℤ)}).primesOver (𝓞 K28Cubic.K)) := by
  unfold fibreCard
  rw [card_underFiber_eq_K28_span_natGenerator, natGenerator_badPlace]

/-- Direct controlled aggregator for certificates on the actual ordinary K28
maximal order.  The three-element K28 certificate at 3 is already a theorem;
only the other eleven numerical splitting inputs are assumed. -/
theorem sum_fibreCard_eq_26_of_K28_remaining_eleven
    (h2 : Nat.card ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h5 : Nat.card ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 3)
    (h7 : Nat.card ((Ideal.span {(7 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h11 : Nat.card ((Ideal.span {(11 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h13 : Nat.card ((Ideal.span {(13 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h17 : Nat.card ((Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h19 : Nat.card ((Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h48463 : Nat.card ((Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h20650099 : Nat.card
      ((Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (hP1 : Nat.card
      ((Ideal.span {(ElkiesBK.P1 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (hP2 : Nat.card
      ((Ideal.span {(ElkiesBK.P2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2) :
    (letI : Fintype (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) :=
      (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ)).fintype
      ∑ v : ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ),
        Nat.card {w : HeightOneSpectrum FactorIntegers // w.under (𝓞 ℚ) = v.1} = 26) := by
  apply sum_fibreCard_eq_26_of_remaining_eleven <;>
    simp_all only [fibreCard_badPlace_eq_K28_span, Nat.cast_ofNat]

/-- The numerical input `T.ncard = 26`, on the actual literal
`FactorPrimesAbove` set, controlled by the eleven remaining ordinary K28
splitting certificates.  This theorem does not assert any of those eleven
certificates and does not claim the total rank goal. -/
theorem ncard_primesAbove_eq_26_of_K28_remaining_eleven
    (h2 : Nat.card ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h5 : Nat.card ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 3)
    (h7 : Nat.card ((Ideal.span {(7 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h11 : Nat.card ((Ideal.span {(11 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h13 : Nat.card ((Ideal.span {(13 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h17 : Nat.card ((Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h19 : Nat.card ((Ideal.span {(19 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h48463 : Nat.card ((Ideal.span {(48463 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (h20650099 : Nat.card
      ((Ideal.span {(20650099 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (hP1 : Nat.card
      ((Ideal.span {(ElkiesBK.P1 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2)
    (hP2 : Nat.card
      ((Ideal.span {(ElkiesBK.P2 : ℤ)}).primesOver (𝓞 K28Cubic.K)) = 2) :
    (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
      Elkies28.E28Norm.e28Factor).ncard = 26 := by
  rw [Elkies28.UnitSquares.ncard_primesAbove_eq_sum_fibres
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))]
  exact sum_fibreCard_eq_26_of_K28_remaining_eleven
    h2 h5 h7 h11 h13 h17 h19 h48463 h20650099 hP1 hP2

#print axioms Elkies28.BadPrimeFibreSum.ncard_primesAbove_eq_26_of_K28_remaining_eleven
#print axioms Elkies28.BadPrimeFibreSum.natGenerator_badPlace
#print axioms Elkies28.BadPrimeFibreSum.fibreCard_badPlace_eq_K28_span
#print axioms Elkies28.BadPrimeFibreSum.sum_fibreCard_eq_26_of_K28_remaining_eleven
#print axioms Elkies28.BadPrimeFibreSum.badPrimesEquivList
#print axioms Elkies28.BadPrimeFibreSum.sum_fibreCard_eq_list_sum
#print axioms Elkies28.BadPrimeFibreSum.sum_fibreCard_eq_twelve_terms
#print axioms Elkies28.BadPrimeFibreSum.badPlace_three_eq_v3bad
#print axioms Elkies28.BadPrimeFibreSum.fibreCard_badPlace_three
#print axioms Elkies28.BadPrimeFibreSum.sum_fibreCard_eq_26_of_remaining_eleven

end
end Elkies28.BadPrimeFibreSum
