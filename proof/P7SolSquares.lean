import P7SolResidue
import P7SolNumeric
import OddAggregateSquare

/-! Actual local squares for both genuine primes over seven, using the
unmodified chi110 and chi101 integral witness data. -/

open NumberField IsDedekindDomain

namespace Elkies28.SevenLocalSquares
noncomputable section
open K28SmallResidueTwo.Seven K28KummerWitnessData

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem chunks_square (v : HeightOneSpectrum O)
    (hv : v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}))
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (xss : List (List (ℤ × ℕ))) (e half : ℕ)
    (hsum : xss.flatten.length * e = 2 * half)
    (digit : ℤ × ℕ → O)
    (row : ∀ x, integralFactor x.1 x.2 - (7 : O)^e * digit x ∈ v.asIdeal^(e+1))
    (rep : Digits → O) (f : Digits → O ⧸ v.asIdeal)
    (hrep : ∀ d, f d = Ideal.Quotient.mk _ (rep d))
    (hunit : f Digits.unit = 1)
    (hmul : ∀ d u, f (d.mul u) = f d * f u)
    (heval : f (chunksDigits xss) = Ideal.Quotient.mk _ ((xss.flatten.map digit).prod))
    (r s : Digits) (hrs : r.mul s = Digits.unit) (hd : chunksDigits xss = r.mul r) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap O K28Cubic.K (integralProduct xss.flatten))) := by
  let xs := xss.flatten
  let rows := xs.map (fun x => (integralFactor x.1 x.2, e, digit x))
  have h2 : (2 : O) ∉ v.asIdeal := by
    simpa only [z, map_ofNat] using int_not_mem hv 2 (by decide)
  have hInv : rep r * rep s - 1 ∈ v.asIdeal := by
    apply sub_mem_of_mk_eq
    rw [map_mul, ← hrep, ← hrep, ← hmul, hrs, hunit, map_one]
  have hD : (xs.map digit).prod - rep r * rep r ∈ v.asIdeal := by
    apply sub_mem_of_mk_eq
    rw [map_mul, ← hrep, ← hmul, ← hd]
    exact heval.symm
  have hS (ys : List (ℤ × ℕ)) : (ys.map (fun _ => e)).sum = ys.length * e := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [Nat.add_mul, Nat.add_comm]
  have hSum : (rows.map fun q => q.2.1).sum = 2 * half := by
    simp only [rows, List.map_map, Function.comp_def, hS, xs, hsum]
  have hRows : ∀ q ∈ rows, q.1 - (7 : O)^q.2.1 * q.2.2 ∈ v.asIdeal^(q.2.1+1) := by
    intro q hq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
    exact row x
  have hSq := LocalSquareFive.isSquare_algebraMap_prod_of_row_certificates_residue
    v 7 h2 hv hram rows half (rep r) (rep s) hInv hSum
      (by simpa only [rows, List.map_map, Function.comp_def] using hD) hRows
  simpa only [rows, xs, List.map_map, Function.comp_def, integralProduct] using hSq

private lemma square_one (xss : List (List (ℤ × ℕ))) (r s : Digits)
    (hrs : r.mul s = Digits.unit) (hd : chunksDigits xss = r.mul r) :
    IsSquare (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap O K28Cubic.K (integralProduct xss.flatten))) :=
  chunks_square vOne liesOverOne vOne_ramification xss 0 0 (by simp)
    oneDigit (fun x => by simpa [oneDigit] using one_row x.1 x.2)
    oneRep oneEval oneEval_rep oneEval_unit oneEval_mul (oneEval_chunks xss) r s hrs hd

private lemma square_two (xss : List (List (ℤ × ℕ))) (r s : Digits)
    (hrs : r.mul s = Digits.unit) (hd : chunksDigits xss = r.mul r) :
    IsSquare (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap O K28Cubic.K (integralProduct xss.flatten))) :=
  chunks_square vTwo liesOverTwo vTwo_ramification xss 2 xss.flatten.length (by omega)
    twoDigit (fun x => two_row x.1 x.2)
    twoRep twoEval twoEval_rep twoEval_unit twoEval_mul (twoEval_chunks xss) r s hrs hd

lemma chi110_square_at_seven_one : IsSquare (algebraMap K28Cubic.K (New.LocField vOne)
    (algebraMap O K28Cubic.K chi110_integral)) :=
  square_one chi110_chunks ⟨3,3,4⟩ ⟨5,3,2⟩ (by decide) (chi110_digits.trans (by decide))

lemma chi110_square_at_seven_two : IsSquare (algebraMap K28Cubic.K (New.LocField vTwo)
    (algebraMap O K28Cubic.K chi110_integral)) :=
  square_two chi110_chunks ⟨3,3,4⟩ ⟨5,3,2⟩ (by decide) (chi110_digits.trans (by decide))

lemma chi101_square_at_seven_one : IsSquare (algebraMap K28Cubic.K (New.LocField vOne)
    (algebraMap O K28Cubic.K chi101_integral)) :=
  square_one chi101_chunks Digits.unit Digits.unit (by decide) (chi101_digits.trans (by decide))

lemma chi101_square_at_seven_two : IsSquare (algebraMap K28Cubic.K (New.LocField vTwo)
    (algebraMap O K28Cubic.K chi101_integral)) :=
  square_two chi101_chunks Digits.unit Digits.unit (by decide) (chi101_digits.trans (by decide))

lemma eq_one_or_two_of_liesOver_seven (v : HeightOneSpectrum O)
    (hv : v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)})) : v = vOne ∨ v = vTwo := by
  have hm : v.asIdeal ∈ (Ideal.span {(7 : ℤ)}).primesOver O := ⟨v.isPrime, hv⟩
  rw [primesOverSeven_eq_pair] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  exact hm.imp HeightOneSpectrum.ext HeightOneSpectrum.ext

/-- The actual chi110 integral element is square in every completion above seven. -/
theorem chi110_square_over_seven (v : HeightOneSpectrum O)
    (hv : v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)})) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v) (algebraMap O K28Cubic.K chi110_integral)) := by
  rcases eq_one_or_two_of_liesOver_seven v hv with rfl | rfl
  · exact chi110_square_at_seven_one
  · exact chi110_square_at_seven_two

/-- The actual chi101 integral element is square in every completion above seven. -/
theorem chi101_square_over_seven (v : HeightOneSpectrum O)
    (hv : v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)})) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v) (algebraMap O K28Cubic.K chi101_integral)) := by
  rcases eq_one_or_two_of_liesOver_seven v hv with rfl | rfl
  · exact chi101_square_at_seven_one
  · exact chi101_square_at_seven_two

#print axioms chi110_square_at_seven_one
#print axioms chi110_square_at_seven_two
#print axioms chi101_square_at_seven_one
#print axioms chi101_square_at_seven_two
#print sig chi110_square_over_seven
#print sig chi101_square_over_seven
#print axioms chi110_square_over_seven
#print axioms chi101_square_over_seven

end
end Elkies28.SevenLocalSquares
