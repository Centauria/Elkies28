import NonScalar.ClassRowBridge
import NonScalar.ScaledClassBridge
import NonScalar.GeneratedLookup.SpecialRows
import NonScalar.MainOrdinaryBridge

/-!
# Literal FullData rows from scaled principal factorizations

This adapter uses only the signed retained row certified by `ClassRowBridge`, an
explicit equality with the extended raw list, integral factorizations of the
scaled numerator and the actual leading coefficient, and the literal merge
arithmetic.  It needs no global zero-extension or raw-prime-support hypothesis.
The numerator factorization remains an explicit premise; none is invented here.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.NonScalar.ClassRowFinal

open K28NonScalar

local notation "K" => K28Cubic.K
local notation "O" => 𝓞 K

open Elkies28.K28OrdinaryPresentation

/-- The authenticated 92,638 retained primes followed by the three auxiliary
quadratic primes above 7, 11 and 13.  This definition is independent of the
currently separate row-16 divisor-certificate development. -/
noncomputable def extendedPrime (i : Fin 92641) : HeightOneSpectrum O :=
  if h : (i : ℕ) < 92638 then ordinaryPrime ⟨i, h⟩ else
    ![Elkies28.K28SmallResidueTwo.Seven.vTwo,
      Elkies28.K28SmallResidueTwo.Eleven.vTwo,
      Elkies28.K28SmallResidueTwo.Thirteen.vTwo] ⟨i - 92638, by omega⟩

@[simp] theorem extendedPrime_castAdd (i : Fin 92638) :
    extendedPrime (Fin.castAdd 3 i) = ordinaryPrime i := by
  simp only [extendedPrime, Fin.val_castAdd, i.isLt, ↓reduceDIte]

@[simp] theorem extendedPrime_aux_92638 :
    extendedPrime ⟨92638, by decide⟩ = Elkies28.K28SmallResidueTwo.Seven.vTwo := by
  norm_num [extendedPrime]

@[simp] theorem extendedPrime_aux_92639 :
    extendedPrime ⟨92639, by decide⟩ = Elkies28.K28SmallResidueTwo.Eleven.vTwo := by
  norm_num [extendedPrime]

@[simp] theorem extendedPrime_aux_92640 :
    extendedPrime ⟨92640, by decide⟩ = Elkies28.K28SmallResidueTwo.Thirteen.vTwo := by
  norm_num [extendedPrime]

/-- A scaled numerator factorization plus the matching denominator certificate
make an actual literal `FullData` row into a relation in the main class
presentation.  `hraw` authenticates the extended raw list using only the
retained entries whose `FullData` row identity is already certified. -/
theorem ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    (i : Fin 149155) (row : List (Fin 92638 × ℤ))
    (raw : List (Fin 92641 × ℤ))
    (den scaled : List (Fin 92641 × ℕ)) (a b : ℤ)
    (hA : FullData.A.row i = sparseRow row)
    (hraw : raw = row.map fun x => (Fin.castAdd 3 x.1, x.2))
    (hmerge : addPows raw (den.map fun x => (x.1, (x.2 : ℤ))) =
      scaled.map fun x => (x.1, (x.2 : ℤ)))
    (hscaled : integralPrimePowerProduct extendedPrime scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b})
    (hden : integralPrimePowerProduct extendedPrime den = Ideal.span {(K28Cubic.c1 : O)}) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0 := by
  rw [hA]
  rw [← ordinaryPi_eq_main row]
  have hcomp : extendedPrime ∘ Fin.castAdd 3 =
      Elkies28.K28OrdinaryPresentation.ordinaryPrime := by
    funext j
    exact extendedPrime_castAdd j
  rw [← hcomp]
  apply ordinaryPi_sparseRow_eq_zero_of_scaled_and_c1
    extendedPrime (Fin.castAdd 3) row den scaled a b
    (hscaled := hscaled) (hden := hden)
  rw [← hraw]
  exact hmerge

/-- Form convenient to supply the common denominator by a permutation of the
actual `c1` prime-power factors.  The scaled numerator is still exactly one
counted hypothesis, not an asserted factorization. -/
theorem ordinaryPi_A_row_eq_zero_of_scaled_and_c1Perm
    (i : Fin 149155) (row : List (Fin 92638 × ℤ))
    (raw : List (Fin 92641 × ℤ))
    (den scaled : List (Fin 92641 × ℕ)) (a b : ℤ)
    (hA : FullData.A.row i = sparseRow row)
    (hraw : raw = row.map fun x => (Fin.castAdd 3 x.1, x.2))
    (hmerge : addPows raw (den.map fun x => (x.1, (x.2 : ℤ))) =
      scaled.map fun x => (x.1, (x.2 : ℤ)))
    (hscaled : integralPrimePowerProduct extendedPrime scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b})
    (hden : (den.map fun p => (extendedPrime p.1, p.2)).Perm c1PrimePowers) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row i) = 0 :=
  ordinaryPi_A_row_eq_zero_of_scaled_and_c1 i row raw den scaled a b hA hraw hmerge hscaled
    (integralPrimePowerProduct_eq_span_c1_of_perm extendedPrime den hden)

#print axioms Elkies28.NonScalar.ClassRowFinal.ordinaryPi_A_row_eq_zero_of_scaled_and_c1
#print axioms Elkies28.NonScalar.ClassRowFinal.ordinaryPi_A_row_eq_zero_of_scaled_and_c1Perm

end Elkies28.NonScalar.ClassRowFinal
