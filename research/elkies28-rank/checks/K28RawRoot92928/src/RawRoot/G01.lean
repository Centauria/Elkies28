import RawRoot.C08448
import RawRoot.C08704
import RawRoot.C08960
import RawRoot.C09216
import RawRoot.C09472
import RawRoot.C09728
import RawRoot.C09984
import RawRoot.C10240
import RawRoot.C10496
import RawRoot.C10752
import RawRoot.C11008
import RawRoot.C11264
import RawRoot.C11520
import RawRoot.C11776
import RawRoot.C12032
import RawRoot.C12288
import RawRoot.C12544
import RawRoot.C12800
import RawRoot.C13056
import RawRoot.C13312
import RawRoot.C13568
import RawRoot.C13824
import RawRoot.C14080
import RawRoot.C14336
import RawRoot.C14592
import RawRoot.C14848
import RawRoot.C15104
import RawRoot.C15360
import RawRoot.C15616
import RawRoot.C15872
import RawRoot.C16128
import RawRoot.C16384
import RawRoot.C16640

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup01 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert08448) (cert08704)) (Fin.append (cert08960) (cert09216))) (Fin.append (Fin.append (cert09472) (cert09728)) (Fin.append (cert09984) (cert10240)))) (Fin.append (Fin.append (Fin.append (cert10496) (cert10752)) (Fin.append (cert11008) (cert11264))) (Fin.append (Fin.append (cert11520) (cert11776)) (Fin.append (cert12032) (cert12288))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert12544) (cert12800)) (Fin.append (cert13056) (cert13312))) (Fin.append (Fin.append (cert13568) (cert13824)) (Fin.append (cert14080) (cert14336)))) (Fin.append (Fin.append (Fin.append (cert14592) (cert14848)) (Fin.append (cert15104) (cert15360))) (Fin.append (Fin.append (cert15616) (cert15872)) (Fin.append (cert16128) (Fin.append (cert16384) (cert16640))))))

theorem certGroup01_original : CertSeq 8448 certGroup01 := by
  unfold certGroup01
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert08448_original) (cert08704_original)) (CertSeq.append _ _ (cert08960_original) (cert09216_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert09472_original) (cert09728_original)) (CertSeq.append _ _ (cert09984_original) (cert10240_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert10496_original) (cert10752_original)) (CertSeq.append _ _ (cert11008_original) (cert11264_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert11520_original) (cert11776_original)) (CertSeq.append _ _ (cert12032_original) (cert12288_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert12544_original) (cert12800_original)) (CertSeq.append _ _ (cert13056_original) (cert13312_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert13568_original) (cert13824_original)) (CertSeq.append _ _ (cert14080_original) (cert14336_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert14592_original) (cert14848_original)) (CertSeq.append _ _ (cert15104_original) (cert15360_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert15616_original) (cert15872_original)) (CertSeq.append _ _ (cert16128_original) (CertSeq.append _ _ (cert16384_original) (cert16640_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup01_original
end
end Elkies28.K28CompactRoot.RawRoot
