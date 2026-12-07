import RawRoot.C76032
import RawRoot.C76288
import RawRoot.C76544
import RawRoot.C76800
import RawRoot.C77056
import RawRoot.C77312
import RawRoot.C77568
import RawRoot.C77824
import RawRoot.C78080
import RawRoot.C78336
import RawRoot.C78592
import RawRoot.C78848
import RawRoot.C79104
import RawRoot.C79360
import RawRoot.C79616
import RawRoot.C79872
import RawRoot.C80128
import RawRoot.C80384
import RawRoot.C80640
import RawRoot.C80896
import RawRoot.C81152
import RawRoot.C81408
import RawRoot.C81664
import RawRoot.C81920
import RawRoot.C82176
import RawRoot.C82432
import RawRoot.C82688
import RawRoot.C82944
import RawRoot.C83200
import RawRoot.C83456
import RawRoot.C83712
import RawRoot.C83968
import RawRoot.C84224

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup09 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert76032) (cert76288)) (Fin.append (cert76544) (cert76800))) (Fin.append (Fin.append (cert77056) (cert77312)) (Fin.append (cert77568) (cert77824)))) (Fin.append (Fin.append (Fin.append (cert78080) (cert78336)) (Fin.append (cert78592) (cert78848))) (Fin.append (Fin.append (cert79104) (cert79360)) (Fin.append (cert79616) (cert79872))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert80128) (cert80384)) (Fin.append (cert80640) (cert80896))) (Fin.append (Fin.append (cert81152) (cert81408)) (Fin.append (cert81664) (cert81920)))) (Fin.append (Fin.append (Fin.append (cert82176) (cert82432)) (Fin.append (cert82688) (cert82944))) (Fin.append (Fin.append (cert83200) (cert83456)) (Fin.append (cert83712) (Fin.append (cert83968) (cert84224))))))

theorem certGroup09_original : CertSeq 76032 certGroup09 := by
  unfold certGroup09
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert76032_original) (cert76288_original)) (CertSeq.append _ _ (cert76544_original) (cert76800_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert77056_original) (cert77312_original)) (CertSeq.append _ _ (cert77568_original) (cert77824_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert78080_original) (cert78336_original)) (CertSeq.append _ _ (cert78592_original) (cert78848_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert79104_original) (cert79360_original)) (CertSeq.append _ _ (cert79616_original) (cert79872_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert80128_original) (cert80384_original)) (CertSeq.append _ _ (cert80640_original) (cert80896_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert81152_original) (cert81408_original)) (CertSeq.append _ _ (cert81664_original) (cert81920_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert82176_original) (cert82432_original)) (CertSeq.append _ _ (cert82688_original) (cert82944_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert83200_original) (cert83456_original)) (CertSeq.append _ _ (cert83712_original) (CertSeq.append _ _ (cert83968_original) (cert84224_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup09_original
end
end Elkies28.K28CompactRoot.RawRoot
