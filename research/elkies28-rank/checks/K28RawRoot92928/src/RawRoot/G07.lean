import RawRoot.C59136
import RawRoot.C59392
import RawRoot.C59648
import RawRoot.C59904
import RawRoot.C60160
import RawRoot.C60416
import RawRoot.C60672
import RawRoot.C60928
import RawRoot.C61184
import RawRoot.C61440
import RawRoot.C61696
import RawRoot.C61952
import RawRoot.C62208
import RawRoot.C62464
import RawRoot.C62720
import RawRoot.C62976
import RawRoot.C63232
import RawRoot.C63488
import RawRoot.C63744
import RawRoot.C64000
import RawRoot.C64256
import RawRoot.C64512
import RawRoot.C64768
import RawRoot.C65024
import RawRoot.C65280
import RawRoot.C65536
import RawRoot.C65792
import RawRoot.C66048
import RawRoot.C66304
import RawRoot.C66560
import RawRoot.C66816
import RawRoot.C67072
import RawRoot.C67328

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup07 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert59136) (cert59392)) (Fin.append (cert59648) (cert59904))) (Fin.append (Fin.append (cert60160) (cert60416)) (Fin.append (cert60672) (cert60928)))) (Fin.append (Fin.append (Fin.append (cert61184) (cert61440)) (Fin.append (cert61696) (cert61952))) (Fin.append (Fin.append (cert62208) (cert62464)) (Fin.append (cert62720) (cert62976))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert63232) (cert63488)) (Fin.append (cert63744) (cert64000))) (Fin.append (Fin.append (cert64256) (cert64512)) (Fin.append (cert64768) (cert65024)))) (Fin.append (Fin.append (Fin.append (cert65280) (cert65536)) (Fin.append (cert65792) (cert66048))) (Fin.append (Fin.append (cert66304) (cert66560)) (Fin.append (cert66816) (Fin.append (cert67072) (cert67328))))))

theorem certGroup07_original : CertSeq 59136 certGroup07 := by
  unfold certGroup07
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert59136_original) (cert59392_original)) (CertSeq.append _ _ (cert59648_original) (cert59904_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert60160_original) (cert60416_original)) (CertSeq.append _ _ (cert60672_original) (cert60928_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert61184_original) (cert61440_original)) (CertSeq.append _ _ (cert61696_original) (cert61952_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert62208_original) (cert62464_original)) (CertSeq.append _ _ (cert62720_original) (cert62976_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert63232_original) (cert63488_original)) (CertSeq.append _ _ (cert63744_original) (cert64000_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert64256_original) (cert64512_original)) (CertSeq.append _ _ (cert64768_original) (cert65024_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert65280_original) (cert65536_original)) (CertSeq.append _ _ (cert65792_original) (cert66048_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert66304_original) (cert66560_original)) (CertSeq.append _ _ (cert66816_original) (CertSeq.append _ _ (cert67072_original) (cert67328_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup07_original
end
end Elkies28.K28CompactRoot.RawRoot
