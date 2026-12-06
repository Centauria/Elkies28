import RawRoot.C16896
import RawRoot.C17152
import RawRoot.C17408
import RawRoot.C17664
import RawRoot.C17920
import RawRoot.C18176
import RawRoot.C18432
import RawRoot.C18688
import RawRoot.C18944
import RawRoot.C19200
import RawRoot.C19456
import RawRoot.C19712
import RawRoot.C19968
import RawRoot.C20224
import RawRoot.C20480
import RawRoot.C20736
import RawRoot.C20992
import RawRoot.C21248
import RawRoot.C21504
import RawRoot.C21760
import RawRoot.C22016
import RawRoot.C22272
import RawRoot.C22528
import RawRoot.C22784
import RawRoot.C23040
import RawRoot.C23296
import RawRoot.C23552
import RawRoot.C23808
import RawRoot.C24064
import RawRoot.C24320
import RawRoot.C24576
import RawRoot.C24832
import RawRoot.C25088

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup02 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert16896) (cert17152)) (Fin.append (cert17408) (cert17664))) (Fin.append (Fin.append (cert17920) (cert18176)) (Fin.append (cert18432) (cert18688)))) (Fin.append (Fin.append (Fin.append (cert18944) (cert19200)) (Fin.append (cert19456) (cert19712))) (Fin.append (Fin.append (cert19968) (cert20224)) (Fin.append (cert20480) (cert20736))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert20992) (cert21248)) (Fin.append (cert21504) (cert21760))) (Fin.append (Fin.append (cert22016) (cert22272)) (Fin.append (cert22528) (cert22784)))) (Fin.append (Fin.append (Fin.append (cert23040) (cert23296)) (Fin.append (cert23552) (cert23808))) (Fin.append (Fin.append (cert24064) (cert24320)) (Fin.append (cert24576) (Fin.append (cert24832) (cert25088))))))

theorem certGroup02_original : CertSeq 16896 certGroup02 := by
  unfold certGroup02
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert16896_original) (cert17152_original)) (CertSeq.append _ _ (cert17408_original) (cert17664_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert17920_original) (cert18176_original)) (CertSeq.append _ _ (cert18432_original) (cert18688_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert18944_original) (cert19200_original)) (CertSeq.append _ _ (cert19456_original) (cert19712_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert19968_original) (cert20224_original)) (CertSeq.append _ _ (cert20480_original) (cert20736_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert20992_original) (cert21248_original)) (CertSeq.append _ _ (cert21504_original) (cert21760_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert22016_original) (cert22272_original)) (CertSeq.append _ _ (cert22528_original) (cert22784_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert23040_original) (cert23296_original)) (CertSeq.append _ _ (cert23552_original) (cert23808_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert24064_original) (cert24320_original)) (CertSeq.append _ _ (cert24576_original) (CertSeq.append _ _ (cert24832_original) (cert25088_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup02_original
end
end Elkies28.K28CompactRoot.RawRoot
