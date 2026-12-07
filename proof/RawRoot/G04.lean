import RawRoot.C33792
import RawRoot.C34048
import RawRoot.C34304
import RawRoot.C34560
import RawRoot.C34816
import RawRoot.C35072
import RawRoot.C35328
import RawRoot.C35584
import RawRoot.C35840
import RawRoot.C36096
import RawRoot.C36352
import RawRoot.C36608
import RawRoot.C36864
import RawRoot.C37120
import RawRoot.C37376
import RawRoot.C37632
import RawRoot.C37888
import RawRoot.C38144
import RawRoot.C38400
import RawRoot.C38656
import RawRoot.C38912
import RawRoot.C39168
import RawRoot.C39424
import RawRoot.C39680
import RawRoot.C39936
import RawRoot.C40192
import RawRoot.C40448
import RawRoot.C40704
import RawRoot.C40960
import RawRoot.C41216
import RawRoot.C41472
import RawRoot.C41728
import RawRoot.C41984

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup04 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert33792) (cert34048)) (Fin.append (cert34304) (cert34560))) (Fin.append (Fin.append (cert34816) (cert35072)) (Fin.append (cert35328) (cert35584)))) (Fin.append (Fin.append (Fin.append (cert35840) (cert36096)) (Fin.append (cert36352) (cert36608))) (Fin.append (Fin.append (cert36864) (cert37120)) (Fin.append (cert37376) (cert37632))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert37888) (cert38144)) (Fin.append (cert38400) (cert38656))) (Fin.append (Fin.append (cert38912) (cert39168)) (Fin.append (cert39424) (cert39680)))) (Fin.append (Fin.append (Fin.append (cert39936) (cert40192)) (Fin.append (cert40448) (cert40704))) (Fin.append (Fin.append (cert40960) (cert41216)) (Fin.append (cert41472) (Fin.append (cert41728) (cert41984))))))

theorem certGroup04_original : CertSeq 33792 certGroup04 := by
  unfold certGroup04
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert33792_original) (cert34048_original)) (CertSeq.append _ _ (cert34304_original) (cert34560_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert34816_original) (cert35072_original)) (CertSeq.append _ _ (cert35328_original) (cert35584_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert35840_original) (cert36096_original)) (CertSeq.append _ _ (cert36352_original) (cert36608_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert36864_original) (cert37120_original)) (CertSeq.append _ _ (cert37376_original) (cert37632_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert37888_original) (cert38144_original)) (CertSeq.append _ _ (cert38400_original) (cert38656_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert38912_original) (cert39168_original)) (CertSeq.append _ _ (cert39424_original) (cert39680_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert39936_original) (cert40192_original)) (CertSeq.append _ _ (cert40448_original) (cert40704_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert40960_original) (cert41216_original)) (CertSeq.append _ _ (cert41472_original) (CertSeq.append _ _ (cert41728_original) (cert41984_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup04_original
end
end Elkies28.K28CompactRoot.RawRoot
