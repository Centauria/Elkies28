import RawRoot.G00
import RawRoot.G01
import RawRoot.G02
import RawRoot.G03
import RawRoot.G04
import RawRoot.G05
import RawRoot.G06
import RawRoot.G07
import RawRoot.G08
import RawRoot.G09
import RawRoot.G10

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- All 92928 raw `r` columns in literal raw-file order. -/
def rawCert92928 : Fin 92928 → RootCert :=
  Fin.append (Fin.append (Fin.append (certGroup00) (certGroup01)) (Fin.append (certGroup02) (Fin.append (certGroup03) (certGroup04)))) (Fin.append (Fin.append (certGroup05) (Fin.append (certGroup06) (certGroup07))) (Fin.append (certGroup08) (Fin.append (certGroup09) (certGroup10))))

theorem rawCert92928_seq : CertSeq 0 rawCert92928 := by
  unfold rawCert92928
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (certGroup00_original) (certGroup01_original)) (CertSeq.append _ _ (certGroup02_original) (CertSeq.append _ _ (certGroup03_original) (certGroup04_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (certGroup05_original) (CertSeq.append _ _ (certGroup06_original) (certGroup07_original))) (CertSeq.append _ _ (certGroup08_original) (CertSeq.append _ _ (certGroup09_original) (certGroup10_original))))

/-- Their genuine maximal-order primes. -/
noncomputable def rawPrime92928 (i : Fin 92928) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (rawCert92928 i)

@[simp] theorem rawPrime92928_absNorm (i : Fin 92928) :
    (rawPrime92928 i).asIdeal.absNorm = (rawCert92928 i).p := by
  simp [rawPrime92928]

@[simp] theorem rawPrime92928_inertiaDeg (i : Fin 92928) :
    (rawPrime92928 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [rawPrime92928]

theorem rawCert92928_original (i : Fin 92928) :
    (rawCert92928 i).original = rawOriginalFin i := by
  apply Fin.ext
  change (rawCert92928 i).original.val = rawOriginalAt i.val
  simpa using rawCert92928_seq i

def rawOriginal92928 (i : Fin 92928) : Fin 92945 := (rawCert92928 i).original

theorem rawOriginal92928_eq : rawOriginal92928 = rawOriginalFin := by
  funext i
  exact rawCert92928_original i

theorem rawOriginal92928_injective : Function.Injective rawOriginal92928 := by
  rw [rawOriginal92928_eq]
  intro i j h
  apply Fin.ext
  apply rawOriginalAt_strictMono.injective
  exact congrArg Fin.val h

/-- Their classes in the genuine ordinary ideal class group. -/
noncomputable def rawClass92928 (i : Fin 92928) :
    Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  Additive.ofMul (rawPrime92928 i).classGroupMk

/-- The free-class map on all 92928 raw-root columns. -/
noncomputable def rawPi92928 : (Fin 92928 → ℤ) →ₗ[ℤ]
    Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  ∑ i, (LinearMap.proj i).smulRight (rawClass92928 i)

lemma rawPi92928_apply (x : Fin 92928 → ℤ) :
    rawPi92928 x = ∑ i, x i • rawClass92928 i := by
  simp [rawPi92928]

#print rawPrime92928
#print rawPi92928
#print axioms Elkies28.K28CompactRoot.RawRoot.rawCert92928_seq
theorem rawCert92928_rawRoot (i : Fin 92928) :
    rawEval (rawCert92928 i).p (rawCert92928 i).r = 0 := by
  exact cert_rawRoot (rawCert92928 i)

#print axioms Elkies28.K28CompactRoot.RawRoot.rawCert92928_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.rawPrime92928_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.rawPrime92928_inertiaDeg
#print axioms Elkies28.K28CompactRoot.RawRoot.rawOriginal92928_injective
#print axioms Elkies28.K28CompactRoot.RawRoot.rawPi92928_apply
end
end Elkies28.K28CompactRoot.RawRoot
