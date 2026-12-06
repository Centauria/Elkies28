import RawRoot.C67584
import RawRoot.C67840
import RawRoot.C68096
import RawRoot.C68352
import RawRoot.C68608
import RawRoot.C68864
import RawRoot.C69120
import RawRoot.C69376
import RawRoot.C69632
import RawRoot.C69888
import RawRoot.C70144
import RawRoot.C70400
import RawRoot.C70656
import RawRoot.C70912
import RawRoot.C71168
import RawRoot.C71424
import RawRoot.C71680
import RawRoot.C71936
import RawRoot.C72192
import RawRoot.C72448
import RawRoot.C72704
import RawRoot.C72960
import RawRoot.C73216
import RawRoot.C73472
import RawRoot.C73728
import RawRoot.C73984
import RawRoot.C74240
import RawRoot.C74496
import RawRoot.C74752
import RawRoot.C75008
import RawRoot.C75264
import RawRoot.C75520
import RawRoot.C75776

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup08 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert67584) (cert67840)) (Fin.append (cert68096) (cert68352))) (Fin.append (Fin.append (cert68608) (cert68864)) (Fin.append (cert69120) (cert69376)))) (Fin.append (Fin.append (Fin.append (cert69632) (cert69888)) (Fin.append (cert70144) (cert70400))) (Fin.append (Fin.append (cert70656) (cert70912)) (Fin.append (cert71168) (cert71424))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert71680) (cert71936)) (Fin.append (cert72192) (cert72448))) (Fin.append (Fin.append (cert72704) (cert72960)) (Fin.append (cert73216) (cert73472)))) (Fin.append (Fin.append (Fin.append (cert73728) (cert73984)) (Fin.append (cert74240) (cert74496))) (Fin.append (Fin.append (cert74752) (cert75008)) (Fin.append (cert75264) (Fin.append (cert75520) (cert75776))))))

theorem certGroup08_original : CertSeq 67584 certGroup08 := by
  unfold certGroup08
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert67584_original) (cert67840_original)) (CertSeq.append _ _ (cert68096_original) (cert68352_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert68608_original) (cert68864_original)) (CertSeq.append _ _ (cert69120_original) (cert69376_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert69632_original) (cert69888_original)) (CertSeq.append _ _ (cert70144_original) (cert70400_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert70656_original) (cert70912_original)) (CertSeq.append _ _ (cert71168_original) (cert71424_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert71680_original) (cert71936_original)) (CertSeq.append _ _ (cert72192_original) (cert72448_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert72704_original) (cert72960_original)) (CertSeq.append _ _ (cert73216_original) (cert73472_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert73728_original) (cert73984_original)) (CertSeq.append _ _ (cert74240_original) (cert74496_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert74752_original) (cert75008_original)) (CertSeq.append _ _ (cert75264_original) (CertSeq.append _ _ (cert75520_original) (cert75776_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup08_original
end
end Elkies28.K28CompactRoot.RawRoot
