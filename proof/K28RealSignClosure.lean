/-
Controlled exhaustive summation over the twelve literal Elkies bad places.

The final theorem uses the proved cardinality at 3.  The other eleven fibre
cardinalities remain explicit hypotheses; no PARI/GP splitting value is used.
-/
import PrimeThreeLiteral
import K28PrimeTwo
import K28PrimeFive
import K28PrimeSeven
import K28PrimeElevenThirteen
import IntermediateFibres
import K28RepeatedRoots
import UnitRankTransport
import K28RealKummerKill

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.BadPrimeFibreSum

noncomputable section

open Elkies28.BadPrimePlaces
open SelmerUnitClass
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

namespace Elkies28.PrimeAbove26

noncomputable section

open Elkies28.NormalFactor Elkies28.FactorRingTransport

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : Module.IsTorsionFree (𝓞 ℚ) FactorIntegers :=
  ElkiesDescent.e28Normal.instIsTorsionFreeRingOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

/-- All twelve literal bad rational fibres, including the dyadic and the two huge
ramified primes, are instantiated here.  This is not a conditional fibre sum. -/
theorem ncard_primesAbove_eq_26 :
    (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
      Elkies28.E28Norm.e28Factor).ncard = 26 := by
  exact Elkies28.BadPrimeFibreSum.ncard_primesAbove_eq_26_of_K28_remaining_eleven
    Elkies28.K28PrimeTwo.card_primesOver_two
    Elkies28.K28PrimeFive.card_primesOver_five
    Elkies28.K28PrimeSeven.card_primesOver_seven
    Elkies28.K28PrimeElevenThirteen.Eleven.card_primesOver
    Elkies28.K28PrimeElevenThirteen.Thirteen.card_primesOver
    Elkies28.IntermediatePrimes.card_primesOver_seventeen
    Elkies28.IntermediatePrimes.card_primesOver_nineteen
    Elkies28.K28RepeatedRoots.Big48463.card_primesOver
    Elkies28.K28RepeatedRoots.Big20650099.card_primesOver
    Elkies28.K28RepeatedRoots.BigP1.card_primesOver
    Elkies28.K28RepeatedRoots.BigP2.card_primesOver

#print axioms Elkies28.BadPrimeFibreSum.Elkies28.PrimeAbove26.ncard_primesAbove_eq_26

end
end Elkies28.PrimeAbove26

namespace Elkies28.BadPrimeFibreProgress

open Elkies28.E28Norm

noncomputable section

local instance : Fact (Irreducible (e28Factor : Polynomial ℚ)) :=
  ⟨e28Factor.irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) e28Factor)
    (AdjoinRoot (e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) e28Factor

theorem ncard_primesAbove_eq_26 :
    (FactorPrimesAbove ElkiesDescent.e28Normal
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).ncard = 26 :=
  Elkies28.BadPrimeFibreSum.Elkies28.PrimeAbove26.ncard_primesAbove_eq_26

theorem dimE28UnitSquare_eq_29 : dimE28UnitSquare = 29 :=
  dimE28UnitSquare_eq_29_of_ringEquiv_K28_and_ncard
    Elkies28.FactorRingTransport.factorIntegersRingEquiv_K28
    ncard_primesAbove_eq_26

open Elkies28.ScalarNormImage in
theorem dimNormSel_le_sixteen_add_localized_class :
    dimNormSel ≤ 16 + classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
          (AdjoinRoot (e28Factor : Polynomial ℚ))) :=
  dimNormSel_le_sixteen_add_localized_class_of_unit_data dimE28UnitSquare_eq_29
    (thirteen_le_dimUnitNormRange Elkies28.BadPrimePlaces.ncard_badPrimes)

#print axioms Elkies28.BadPrimeFibreProgress.dimE28UnitSquare_eq_29
#print axioms Elkies28.BadPrimeFibreProgress.dimNormSel_le_sixteen_add_localized_class

end
end Elkies28.BadPrimeFibreProgress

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

open Polynomial WeierstrassCurve IsDedekindDomain

namespace Elkies28.RealSignClosure

noncomputable section

open Elkies28.RealDescent Elkies28.NormalFactor SelmerUnitClass NumberField
open Elkies28.DerivativeWitness

local instance : Fact (Irreducible ElkiesDescent.e28Normal.f) :=
  ⟨Elkies28.E28Norm.e28Normal_f_irreducible⟩

local instance : IsDedekindDomain
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) Elkies28.E28Norm.e28Factor) :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing
    (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) Elkies28.E28Norm.e28Factor)
    (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance (p : ElkiesDescent.e28Normal.f.Factors) :
    Finite (ClassGroup (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)) :=
  NumberField.finite_classGroup_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

local instance (p : ElkiesDescent.e28Normal.f.Factors) :
    IsMulFG (ElkiesDescent.e28Normal.ringOfIntegersFactor (𝓞 ℚ) p)ˣ :=
  NumberField.fg_units_integralClosure ℚ (AdjoinRoot (p : Polynomial ℚ))

local instance : Finite Elkies28.E28Norm.NormSel :=
  Elkies28.KummerNorm.finite_normRestricted
    (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
    (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
    (ElkiesDescent.e28Normal.finite_badPrimes (𝓞 ℚ))

/-- The normalized RHS cubic as a `Cubic` record. -/
def rhsCubic (W : Affine ℚ) : Cubic ℚ := ⟨1, W.a₂, W.a₄, W.a₆⟩

lemma rhsCubic_toPoly (W : Affine ℚ) : (rhsCubic W).toPoly = W.f := by
  simp [rhsCubic, Cubic.toPoly, Affine.f]

lemma rhsCubic_discr (W : Affine ℚ) : (rhsCubic W).discr = W.f.discr := by
  rw [W.discr_f]
  simp [rhsCubic, Cubic.discr]

/-- The two larger real roots of a monic cubic with three real roots. -/
lemma discr_pos_of_three_ordered_roots {W : Affine ℚ} (r₁ rMid rLarge : ℝ)
    (h12 : r₁ < rMid) (h23 : rMid < rLarge)
    (hroots : ((rhsCubic W).map (algebraMap ℚ ℝ)).roots = {r₁, rMid, rLarge}) :
    0 < W.f.discr := by
  have hd := Cubic.discr_eq_prod_three_roots (P := rhsCubic W)
    (φ := algebraMap ℚ ℝ) (by simp [rhsCubic]) (x := r₁) (y := rMid) (z := rLarge) hroots
  rw [rhsCubic_discr] at hd
  have hne : ((1 : ℝ) * 1 * (r₁ - rMid) * (r₁ - rLarge) * (rMid - rLarge)) ≠ 0 := by
    simp only [one_mul, mul_ne_zero_iff, sub_ne_zero]
    exact ⟨⟨ne_of_lt h12, ne_of_lt (h12.trans h23)⟩, ne_of_lt h23⟩
  have hp : 0 < ((1 : ℝ) * 1 * (r₁ - rMid) * (r₁ - rLarge) * (rMid - rLarge)) ^ 2 :=
    sq_pos_of_ne_zero hne
  have hc : (0 : ℝ) < (W.f.discr : ℝ) := by
    change 0 < (algebraMap ℚ ℝ) W.f.discr
    rw [hd]
    simpa [rhsCubic] using hp
  exact_mod_cast hc

/-- The normalized cubic has all three real roots, so its discriminant is positive. -/
lemma e28_discr_pos : 0 < ElkiesDescent.e28Normal.f.discr := by
  obtain ⟨r₁, rMid, rLarge, h12, h23, hr1, hr2, hr3⟩ := e28_three_real_roots
  apply discr_pos_of_three_ordered_roots r₁ rMid rLarge h12 h23
  rw [Cubic.map_roots, rhsCubic_toPoly]
  let p := ElkiesDescent.e28Normal.f.map (algebraMap ℚ ℝ)
  let S : Finset ℝ := {r₁, rMid, rLarge}
  have hn13 : r₁ ≠ rLarge := by linarith
  have hcard : S.card = 3 := by
    simp [S, h12.ne, h23.ne, hn13, h12.ne', h23.ne', hn13.symm]
  have hpdeg : p.natDegree = 3 := by
    dsimp only [p]
    rw [ElkiesDescent.e28Normal.monic_f.natDegree_map,
      ElkiesDescent.e28Normal.natDegree_f]
  have hp0 : p ≠ 0 := (ElkiesDescent.e28Normal.monic_f.map _).ne_zero
  have hS : ∀ x ∈ S, p.eval x = 0 := by
    intro z hz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · simpa [p, Polynomial.eval₂_eq_eval_map] using hr1
    · simpa [p, Polynomial.eval₂_eq_eval_map] using hr2
    · simpa [p, Polynomial.eval₂_eq_eval_map] using hr3
  have hroots : p.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS
      (by omega) hp0
  change p.roots = ({r₁, rMid, rLarge} : Multiset ℝ)
  rw [hroots]
  simp [S, h12.ne, h23.ne, hn13]

/-- Evaluation of the normalized derivative in a real root. -/
lemma rootEmb_sub_root (W : Affine ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    [Fact (Irreducible W.f)] (r : ℝ)
    (hr : W.f.eval₂ (algebraMap ℚ ℝ) r = 0) (x : ℚ) :
    rootEmb W.f r hr (AdjoinRoot.mk W.f (C x - X)) = (x : ℝ) - r := by
  simp [rootEmb, rootEmb_root]

/-- A unit with negative image under both characters has sign `ofAdd 1`. -/
lemma embeddingPairSign_neg {K : Type*} [Field K] (σ₂ σ₃ : K →+* ℝ) (u : Kˣ)
    (hneg : σ₂ (u : K) * σ₃ (u : K) < 0) :
    embeddingPairSign σ₂ σ₃ (QuotientGroup.mk u) = Multiplicative.ofAdd 1 := by
  simp only [embeddingPairSign, squareCharacter, MonoidHom.comp_apply,
    QuotientGroup.lift_mk, signUnit]
  exact if_neg hneg.not_gt

lemma embeddingPairSign_pos {K : Type*} [Field K] (σ₂ σ₃ : K →+* ℝ) (u : Kˣ)
    (hpos : 0 < σ₂ (u : K) * σ₃ (u : K)) :
    embeddingPairSign σ₂ σ₃ (QuotientGroup.mk u) = 1 := by
  simp only [embeddingPairSign, squareCharacter, MonoidHom.comp_apply,
    QuotientGroup.lift_mk, signUnit]
  exact if_pos hpos

/-- Evaluation of the normalized derivative in a real root. -/
lemma rootEmb_normalizedDeriv (W : Affine ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    [Fact (Irreducible W.f)] (r : ℝ)
    (hr : W.f.eval₂ (algebraMap ℚ ℝ) r = 0) :
    rootEmb W.f r hr (normalizedDeriv W) =
      W.f.derivative.eval₂ (algebraMap ℚ ℝ) r /
        (Algebra.norm ℚ (derivRoot W)) := by
  rw [normalizedDeriv, map_div₀, rootEmb_derivRoot]
  simp [rootEmb, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  rfl

/-- The sign functional at the middle and largest roots, together with a proof
that the normalized derivative has negative product there. -/
lemma normalizedDeriv_signs {r₁ rMid rLarge : ℝ} (h12 : r₁ < rMid) (h23 : rMid < rLarge)
    (hr1 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (hr2 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) rMid = 0)
    (hr3 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) rLarge = 0) :
    0 < rootEmb ElkiesDescent.e28Normal.f rMid hr2
        (normalizedDeriv ElkiesDescent.e28Normal) ∧
      rootEmb ElkiesDescent.e28Normal.f rLarge hr3
        (normalizedDeriv ElkiesDescent.e28Normal) < 0 := by
  let W := ElkiesDescent.e28Normal
  have hnorm : Algebra.norm ℚ (derivRoot W) < 0 :=
    (norm_derivRoot ElkiesDescent.e28Normal).trans_lt (neg_lt_zero.mpr e28_discr_pos)
  have hcast : ((Algebra.norm ℚ (derivRoot W) : ℚ) : ℝ) < 0 := by
    exact_mod_cast hnorm
  constructor
  · rw [rootEmb_normalizedDeriv]
    exact div_pos_of_neg_of_neg
      (derivative_signs_at_three_roots W.monic_f W.natDegree_f h12 h23 hr1 hr2 hr3).1
      hcast
  · rw [rootEmb_normalizedDeriv]
    exact div_neg_of_pos_of_neg
      (derivative_signs_at_three_roots W.monic_f W.natDegree_f h12 h23 hr1 hr2 hr3).2
      hcast

/-- The preferred pair of real sign characters, on the actual `NormSel`. -/
noncomputable def pairSignFunctional {rMid rLarge : ℝ}
    (hr2 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) rMid = 0)
    (hr3 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) rLarge = 0) :
    Elkies28.E28Norm.NormSel →ₗ[ZMod 2] ZMod 2 :=
  letI : Fact (Irreducible ElkiesDescent.e28Normal.f) :=
    ⟨Elkies28.E28Norm.e28Normal_f_irreducible⟩
  normSignFunctional (rootEmb ElkiesDescent.e28Normal.f rMid hr2)
    (rootEmb ElkiesDescent.e28Normal.f rLarge hr3)

/-- The normalized derivative witnesses nonzeroness of the sign functional. -/
lemma pairSignFunctional_ne_zero {r₁ rMid rLarge : ℝ} (h12 : r₁ < rMid) (h23 : rMid < rLarge)
    (hr1 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (hr2 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) rMid = 0)
    (hr3 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) rLarge = 0) :
    pairSignFunctional hr2 hr3 ≠ 0 := by
  have hs := normalizedDeriv_signs h12 h23 hr1 hr2 hr3
  have hsign : embeddingPairSign (rootEmb ElkiesDescent.e28Normal.f rMid hr2)
      (rootEmb ElkiesDescent.e28Normal.f rLarge hr3)
      (QuotientGroup.mk (normalizedDerivUnit ElkiesDescent.e28Normal)) =
      Multiplicative.ofAdd 1 :=
    embeddingPairSign_neg _ _ _ (mul_neg_of_pos_of_neg hs.1 hs.2)
  intro hz
  have he := LinearMap.congr_fun hz derivativeNormClass
  dsimp [pairSignFunctional, normSignFunctional, AddMonoidHom.toZModLinearMap,
    MonoidHom.toAdditive, Function.comp_def] at he
  change (Multiplicative.toAdd (embeddingPairSign
    (rootEmb ElkiesDescent.e28Normal.f rMid hr2)
    (rootEmb ElkiesDescent.e28Normal.f rLarge hr3)
    (QuotientGroup.mk (normalizedDerivUnit ElkiesDescent.e28Normal))) : ZMod 2) = 0 at he
  rw [hsign] at he
  norm_num at he

/-- The real sign functional kills every point of the normalized curve. -/
lemma pairSignFunctional_normMu {r₁ rMid rLarge : ℝ} (h12 : r₁ < rMid) (h23 : rMid < rLarge)
    (hr1 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (hr2 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) rMid = 0)
    (hr3 : ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) rLarge = 0)
    (P : ElkiesDescent.e28Normal.Point) : pairSignFunctional hr2 hr3 (Elkies28.E28Norm.normMu P) = 0 := by
  cases P with
  | zero =>
    change pairSignFunctional hr2 hr3 (Elkies28.E28Norm.normMu 0) = 0
    rw [map_zero, map_zero]
  | some x y hxy =>
    have hx : ElkiesDescent.e28Normal.f.eval x ≠ 0 := K28NormForm.cubicX_no_rat_root x
    have hp : 0 < ((x : ℝ) - rMid) * ((x : ℝ) - rLarge) := by
      apply point_pair_pos ElkiesDescent.e28Normal.monic_f
        ElkiesDescent.e28Normal.natDegree_f h12 h23 hr1 hr2 hr3
      · exact (ElkiesDescent.e28Normal.equation_iff_eval_f_eq_sq x y).mp hxy.1
      · exact hx
    change (Multiplicative.toAdd (embeddingPairSign
      (rootEmb ElkiesDescent.e28Normal.f rMid hr2)
      (rootEmb ElkiesDescent.e28Normal.f rLarge hr3)
      (ElkiesDescent.e28Normal.μX x)) : ZMod 2) = 0
    rw [ElkiesDescent.e28Normal.μX_of_eval_f_ne_zero hx, embeddingPairSign_mk]
    simp only [IsUnit.unit_spec, rootEmb_sub_root]
    simp [hp]

/-- The actual Elkies candidate has a nonzero sign character killing the whole
Kummer image. Only the remaining localized class-rank bound is conditional. -/
theorem exists_pairSignFunctional_killing_normMu :
    ∃ φ : Elkies28.E28Norm.NormSel →ₗ[ZMod 2] ZMod 2,
      φ ≠ 0 ∧ ∀ P, φ (Elkies28.E28Norm.normMu P) = 0 := by
  obtain ⟨r₁, rMid, rLarge, h12, h23, hr1, hr2, hr3⟩ := e28_three_real_roots
  exact ⟨pairSignFunctional hr2 hr3,
    pairSignFunctional_ne_zero h12 h23 hr1 hr2 hr3,
    pairSignFunctional_normMu h12 h23 hr1 hr2 hr3⟩

/-- The Kummer image is a proper subspace: it has dimension at least 28 and
is killed by a nonzero functional. -/
theorem twenty_nine_le_dimNormSel : 29 ≤ Elkies28.E28Norm.dimNormSel := by
  obtain ⟨φ, hφ, hkill⟩ := exists_pairSignFunctional_killing_normMu
  have heqRank : Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point =
      Module.finrank ℤ ElkiesDescent.e28Normal.Point :=
    (WeierstrassCurve.Affine.Point.equivVariableChange
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ)
      EllipticCurveRank.WeierstrassCurve.elkies28.toCharNeTwoNF).toIntLinearEquiv.finrank_eq.symm
  have hlow : 28 ≤ Module.finrank (ZMod 2) Elkies28.E28Norm.kummerImage := by
    rw [Elkies28.E28Norm.finrank_kummerImage, ← heqRank]
    exact OMA.solution
  by_contra h
  have hV : Module.finrank (ZMod 2) Elkies28.E28Norm.NormSel ≤ 28 := by
    change Elkies28.E28Norm.dimNormSel ≤ 28
    omega
  have hle : Module.finrank (ZMod 2) Elkies28.E28Norm.kummerImage ≤
      Module.finrank (ZMod 2) Elkies28.E28Norm.NormSel :=
    Submodule.finrank_le _
  have heq : Module.finrank (ZMod 2) Elkies28.E28Norm.kummerImage =
      Module.finrank (ZMod 2) Elkies28.E28Norm.NormSel := by omega
  have htop : Elkies28.E28Norm.kummerImage = ⊤ :=
    Submodule.eq_top_of_finrank_eq heq
  apply hφ
  ext x
  have hx : x ∈ Elkies28.E28Norm.kummerImage := by rw [htop]; trivial
  change x ∈ LinearMap.range Elkies28.E28Norm.normMu.toIntLinearMap at hx
  obtain ⟨P, rfl⟩ := hx
  exact hkill P

/-- Consequently the genuinely localized class rank is at least thirteen. -/
theorem thirteen_le_localized_class :
    13 ≤ classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) := by
  have hlo := twenty_nine_le_dimNormSel
  have hup := Elkies28.E28Norm.dimNormSel_le_sixteen_add_localized_class_of_26_places
    Elkies28.BadPrimeFibreSum.Elkies28.PrimeAbove26.ncard_primesAbove_eq_26
  omega

/-- In particular, the earlier direct `g_S ≤ 12` route is impossible. -/
theorem localized_class_not_le_twelve : ¬ classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) ≤ 12 := by
  have h := thirteen_le_localized_class
  omega

/-- After the actual 26-place count, only `g_S ≤ 13` remains to obtain the
sharp upper rank bound through the real sign character. -/
theorem rank_elkies28_le_28_of_localized_class13
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) ≤ 13) :
    Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point ≤ 28 := by
  obtain ⟨φ, hφ, hkill⟩ := exists_pairSignFunctional_killing_normMu
  exact Elkies28.E28Norm.rank_elkies28_le_28_of_26_places_and_localized_class13_of_kummer_kill
    Elkies28.BadPrimeFibreSum.Elkies28.PrimeAbove26.ncard_primesAbove_eq_26 hg φ hφ hkill

/-- The equivalent exact-rank reduction, with only `g_S ≤ 13` left over. -/
theorem rank_elkies28_eq_28_of_localized_class13
    (hg : classTorsionRank2
      ((FactorPrimesAbove ElkiesDescent.e28Normal
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot (Elkies28.E28Norm.e28Factor : Polynomial ℚ))) ≤ 13) :
    Module.finrank ℤ
      (EllipticCurveRank.WeierstrassCurve.elkies28 : Affine ℚ).Point = 28 :=
  le_antisymm (rank_elkies28_le_28_of_localized_class13 hg) OMA.solution

#print axioms Elkies28.RealSignClosure.e28_discr_pos
#print axioms Elkies28.RealSignClosure.normalizedDeriv_signs
#print axioms Elkies28.RealSignClosure.pairSignFunctional_ne_zero
#print axioms Elkies28.RealSignClosure.pairSignFunctional_normMu
#print axioms Elkies28.RealSignClosure.exists_pairSignFunctional_killing_normMu
#print axioms Elkies28.RealSignClosure.twenty_nine_le_dimNormSel
#print axioms Elkies28.RealSignClosure.thirteen_le_localized_class
#print axioms Elkies28.RealSignClosure.localized_class_not_le_twelve
#print axioms Elkies28.RealSignClosure.rank_elkies28_le_28_of_localized_class13
#print axioms Elkies28.RealSignClosure.rank_elkies28_eq_28_of_localized_class13

end
end Elkies28.RealSignClosure
