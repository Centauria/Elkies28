import P11Rows
import K28KummerWitnessData

open Elkies28.K28KummerWitnessData

namespace Elkies28.ElevenFibreFinal

def normalizedDigitCertified (r : TwoRow) : Bool :=
  !((r.d0 % 11 == 0) && (r.d1 % 11 == 0))

lemma normalizedDigitCertificate_of_boolean (r : TwoRow)
    (h : normalizedDigitCertified r = true) :
    ¬((11 : ℤ) ∣ r.d0 ∧ (11 : ℤ) ∣ r.d1) := by
  intro hd
  have hz0 : r.d0 % 11 = 0 := Int.dvd_iff_emod_eq_zero.mp hd.1
  have hz1 : r.d1 % 11 = 0 := Int.dvd_iff_emod_eq_zero.mp hd.2
  have hb : normalizedDigitCertified r = false := by
    simp [normalizedDigitCertified, hz0, hz1]
  rw [h] at hb
  contradiction

lemma normCertificate_of_normCertified (a : ℤ) (n : ℕ)
    (h : normalizedDigitCertified (twoRow a n) = true) : normCertificate a n := by
  simpa only [normCertificate] using
    normalizedDigitCertificate_of_boolean (twoRow a n) h

set_option maxRecDepth 100000 in
 theorem chi110_first256_certificate :
    ∀ x ∈ chi110_data.take 256, normCertificate x.1 x.2 := by
  have hb : (chi110_data.take 256).all (fun x =>
      normalizedDigitCertified (twoRow x.1 x.2)) = true := by decide
  intro x hx
  exact normCertificate_of_normCertified x.1 x.2
    ((List.all_eq_true.mp hb) x hx)

#print axioms normalizedDigitCertificate_of_boolean
#print axioms chi110_first256_certificate

end Elkies28.ElevenFibreFinal
