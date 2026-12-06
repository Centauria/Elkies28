import RawRoot.C42240
import RawRoot.C42496
import RawRoot.C42752
import RawRoot.C43008
import RawRoot.C43264
import RawRoot.C43520
import RawRoot.C43776
import RawRoot.C44032
import RawRoot.C44288
import RawRoot.C44544
import RawRoot.C44800
import RawRoot.C45056
import RawRoot.C45312
import RawRoot.C45568
import RawRoot.C45824
import RawRoot.C46080
import RawRoot.C46336
import RawRoot.C46592
import RawRoot.C46848
import RawRoot.C47104
import RawRoot.C47360
import RawRoot.C47616
import RawRoot.C47872
import RawRoot.C48128
import RawRoot.C48384
import RawRoot.C48640
import RawRoot.C48896
import RawRoot.C49152
import RawRoot.C49408
import RawRoot.C49664
import RawRoot.C49920
import RawRoot.C50176
import RawRoot.C50432

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup05 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert42240) (cert42496)) (Fin.append (cert42752) (cert43008))) (Fin.append (Fin.append (cert43264) (cert43520)) (Fin.append (cert43776) (cert44032)))) (Fin.append (Fin.append (Fin.append (cert44288) (cert44544)) (Fin.append (cert44800) (cert45056))) (Fin.append (Fin.append (cert45312) (cert45568)) (Fin.append (cert45824) (cert46080))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert46336) (cert46592)) (Fin.append (cert46848) (cert47104))) (Fin.append (Fin.append (cert47360) (cert47616)) (Fin.append (cert47872) (cert48128)))) (Fin.append (Fin.append (Fin.append (cert48384) (cert48640)) (Fin.append (cert48896) (cert49152))) (Fin.append (Fin.append (cert49408) (cert49664)) (Fin.append (cert49920) (Fin.append (cert50176) (cert50432))))))

theorem certGroup05_original : CertSeq 42240 certGroup05 := by
  unfold certGroup05
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert42240_original) (cert42496_original)) (CertSeq.append _ _ (cert42752_original) (cert43008_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert43264_original) (cert43520_original)) (CertSeq.append _ _ (cert43776_original) (cert44032_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert44288_original) (cert44544_original)) (CertSeq.append _ _ (cert44800_original) (cert45056_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert45312_original) (cert45568_original)) (CertSeq.append _ _ (cert45824_original) (cert46080_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert46336_original) (cert46592_original)) (CertSeq.append _ _ (cert46848_original) (cert47104_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert47360_original) (cert47616_original)) (CertSeq.append _ _ (cert47872_original) (cert48128_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert48384_original) (cert48640_original)) (CertSeq.append _ _ (cert48896_original) (cert49152_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert49408_original) (cert49664_original)) (CertSeq.append _ _ (cert49920_original) (CertSeq.append _ _ (cert50176_original) (cert50432_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup05_original
end
end Elkies28.K28CompactRoot.RawRoot
