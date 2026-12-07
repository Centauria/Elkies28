import P17Prime
import P17Chi110Root8Full
import P17Chi101Root8Full
import P17SolChi110Root13
import P17SolChi101Root13
import K28SmallSquareCertificates

open NumberField IsDedekindDomain Polynomial UniqueFactorizationMonoid
open Elkies28.IntermediatePrimes Elkies28.ValuationCompleteness.Delta17

namespace SeventeenCertificate.Sol

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private lemma monicFactor_eq8_or13 (q : (ZMod 17)[X])
    (hq : q ∈ RingOfIntegers.monicFactorsMod delta 17) :
    q = deltaQ8.map (Int.castRingHom (ZMod 17)) ∨
      q = deltaQ13.map (Int.castRingHom (ZMod 17)) := by
  change q ∈ (normalizedFactors ((minpoly ℤ delta).map (Int.castRingHom (ZMod 17)))).toFinset at hq
  rw [Multiset.mem_toFinset, minpoly_delta, normalizedFactors_deltaPoly_seventeen] at hq
  have h8 : deltaQ8.map (Int.castRingHom (ZMod 17)) = X + C 9 := by
    rw [deltaQ8_map, sub_eq_add_neg, ← C_neg, show -deltaRoot8 = 9 from by decide]
  have h13 : deltaQ13.map (Int.castRingHom (ZMod 17)) = X + C 4 := by
    rw [deltaQ13_map, sub_eq_add_neg, ← C_neg, show -deltaRoot13 = 4 from by decide]
  rw [h8, h13]
  simp only [seventeenFactors, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hq
  rcases hq with h | h | h
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl h

/-- The two certificates cover the entire actual maximal-order fibre above 17. -/
theorem eq8_or13_of_liesOver_seventeen (u : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hu : u.asIdeal.LiesOver (Ideal.span {(17 : ℤ)})) : u = deltaPrime8 ∨ u = deltaPrime13 := by
  let T : (Ideal.span {(17 : ℤ)}).primesOver (𝓞 K28Cubic.K) := ⟨u.asIdeal, u.isPrime, hu⟩
  let Q := primesOverSeventeenEquiv T
  rcases monicFactor_eq8_or13 Q.1 Q.2 with h | h
  · left
    have hQ : Q = ⟨deltaQ8.map (Int.castRingHom (ZMod 17)), deltaQ8_mem⟩ := Subtype.ext h
    have hT := (primesOverSeventeenEquiv.symm_apply_apply T).symm.trans
      (congrArg primesOverSeventeenEquiv.symm hQ)
    exact HeightOneSpectrum.ext (congrArg Subtype.val hT)
  · right
    have hQ : Q = ⟨deltaQ13.map (Int.castRingHom (ZMod 17)), deltaQ13_mem⟩ := Subtype.ext h
    have hT := (primesOverSeventeenEquiv.symm_apply_apply T).symm.trans
      (congrArg primesOverSeventeenEquiv.symm hQ)
    exact HeightOneSpectrum.ext (congrArg Subtype.val hT)

#print axioms eq8_or13_of_liesOver_seventeen
end SeventeenCertificate.Sol

namespace Elkies28.K28KummerCertificates

open Elkies28.K28KummerWitnessData
open SeventeenCertificate Elkies28.ValuationCompleteness.Delta17

noncomputable section

/-- Both genuine Kummer witnesses are squares on the full maximal-order fibre above 17. -/
theorem chi110_squareOfSeventeen : squareOnFibre chi110_integral 17 := by
  intro v _ hv
  rcases Sol.eq8_or13_of_liesOver_seventeen v (liesOver_of_below_eq v hv) with rfl | rfl
  · exact SimpleRoot8.root8_chi110_isSquare_at_v
  · exact Sol.Root13.root13_chi110_isSquare_at_w

theorem chi101_squareOfSeventeen : squareOnFibre chi101_integral 17 := by
  intro v _ hv
  rcases Sol.eq8_or13_of_liesOver_seventeen v (liesOver_of_below_eq v hv) with rfl | rfl
  · exact SimpleRoot8.root8_chi101_isSquare_at_v
  · exact Sol.Root13.root13_chi101_isSquare_at_w

#print sig chi110_squareOfSeventeen
#print sig chi101_squareOfSeventeen
#print axioms chi110_squareOfSeventeen
#print axioms chi101_squareOfSeventeen

end
end Elkies28.K28KummerCertificates
