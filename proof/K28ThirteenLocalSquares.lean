import P13SolImports
import P13SolBridge
import P13SolNumeric

open NumberField IsDedekindDomain

namespace Elkies28.ThirteenLocalSquares

noncomputable section

open K28SmallResidueTwo.Thirteen K28KummerWitnessData K28KummerCertificates

/-- The assertion is in the actual local field at `v`. -/
abbrev localSquare (v : HeightOneSpectrum O) (x : O) : Prop :=
  IsSquare (algebraMap K28Cubic.K (New.LocField v) (algebraMap O K28Cubic.K x))

theorem chi110_vOne : localSquare vOne chi110_integral := by
  apply isSquare_one_of_stats chi110_chunks 5 8
  · rw [chi110_stats]; decide
  · decide

theorem chi110_vTwo : localSquare vTwo chi110_integral := by
  apply isSquare_two_of_stats chi110_chunks (7,1) (9,2)
  · rw [chi110_stats]; decide
  · decide

theorem chi101_vOne : localSquare vOne chi101_integral := by
  apply isSquare_one_of_stats chi101_chunks 6 11
  · rw [chi101_stats]; decide
  · decide

theorem chi101_vTwo : localSquare vTwo chi101_integral := by
  apply isSquare_two_of_stats chi101_chunks (2,10) (4,3)
  · rw [chi101_stats]; decide
  · decide

/-- Exhaustion of the actual height-one primes over thirteen. -/
theorem actual_thirteen_cases {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)})) : v = vOne ∨ v = vTwo := by
  have hm : v.asIdeal ∈ (Ideal.span {(13 : ℤ)}).primesOver O := ⟨v.isPrime, hv⟩
  rw [primesOverThirteen_eq_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  exact hm.imp HeightOneSpectrum.ext HeightOneSpectrum.ext

/-- No `smallKPlaces` condition: the square holds at every actual prime over 13. -/
theorem chi110_integral_square_over_thirteen (v : HeightOneSpectrum O)
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)})) : localSquare v chi110_integral := by
  rcases actual_thirteen_cases hv with rfl | rfl
  · exact chi110_vOne
  · exact chi110_vTwo

/-- No `smallKPlaces` condition: the square holds at every actual prime over 13. -/
theorem chi101_integral_square_over_thirteen (v : HeightOneSpectrum O)
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)})) : localSquare v chi101_integral := by
  rcases actual_thirteen_cases hv with rfl | rfl
  · exact chi101_vOne
  · exact chi101_vTwo

/-- Direct input for `allSmallSquares_of_nine_fibres`. -/
theorem chi110_squareOnThirteen : squareOnFibre chi110_integral 13 := by
  intro v _ h
  exact chi110_integral_square_over_thirteen v (liesOver_of_below_eq v h)

/-- Direct input for `allSmallSquares_of_nine_fibres`. -/
theorem chi101_squareOnThirteen : squareOnFibre chi101_integral 13 := by
  intro v _ h
  exact chi101_integral_square_over_thirteen v (liesOver_of_below_eq v h)

#print sig chi110_vOne
#print sig chi110_vTwo
#print sig chi101_vOne
#print sig chi101_vTwo
#print sig actual_thirteen_cases
#print sig chi110_integral_square_over_thirteen
#print sig chi101_integral_square_over_thirteen
#print sig chi110_squareOnThirteen
#print sig chi101_squareOnThirteen
#print axioms chi110_vOne
#print axioms chi110_vTwo
#print axioms chi101_vOne
#print axioms chi101_vTwo
#print axioms actual_thirteen_cases
#print axioms chi110_integral_square_over_thirteen
#print axioms chi101_integral_square_over_thirteen
#print axioms chi110_squareOnThirteen
#print axioms chi101_squareOnThirteen

end
end Elkies28.ThirteenLocalSquares
