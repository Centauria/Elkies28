import RawRoot.C84480
import RawRoot.C84736
import RawRoot.C84992
import RawRoot.C85248
import RawRoot.C85504
import RawRoot.C85760
import RawRoot.C86016
import RawRoot.C86272
import RawRoot.C86528
import RawRoot.C86784
import RawRoot.C87040
import RawRoot.C87296
import RawRoot.C87552
import RawRoot.C87808
import RawRoot.C88064
import RawRoot.C88320
import RawRoot.C88576
import RawRoot.C88832
import RawRoot.C89088
import RawRoot.C89344
import RawRoot.C89600
import RawRoot.C89856
import RawRoot.C90112
import RawRoot.C90368
import RawRoot.C90624
import RawRoot.C90880
import RawRoot.C91136
import RawRoot.C91392
import RawRoot.C91648
import RawRoot.C91904
import RawRoot.C92160
import RawRoot.C92416
import RawRoot.C92672

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup10 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert84480) (cert84736)) (Fin.append (cert84992) (cert85248))) (Fin.append (Fin.append (cert85504) (cert85760)) (Fin.append (cert86016) (cert86272)))) (Fin.append (Fin.append (Fin.append (cert86528) (cert86784)) (Fin.append (cert87040) (cert87296))) (Fin.append (Fin.append (cert87552) (cert87808)) (Fin.append (cert88064) (cert88320))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert88576) (cert88832)) (Fin.append (cert89088) (cert89344))) (Fin.append (Fin.append (cert89600) (cert89856)) (Fin.append (cert90112) (cert90368)))) (Fin.append (Fin.append (Fin.append (cert90624) (cert90880)) (Fin.append (cert91136) (cert91392))) (Fin.append (Fin.append (cert91648) (cert91904)) (Fin.append (cert92160) (Fin.append (cert92416) (cert92672))))))

theorem certGroup10_original : CertSeq 84480 certGroup10 := by
  unfold certGroup10
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert84480_original) (cert84736_original)) (CertSeq.append _ _ (cert84992_original) (cert85248_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert85504_original) (cert85760_original)) (CertSeq.append _ _ (cert86016_original) (cert86272_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert86528_original) (cert86784_original)) (CertSeq.append _ _ (cert87040_original) (cert87296_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert87552_original) (cert87808_original)) (CertSeq.append _ _ (cert88064_original) (cert88320_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert88576_original) (cert88832_original)) (CertSeq.append _ _ (cert89088_original) (cert89344_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert89600_original) (cert89856_original)) (CertSeq.append _ _ (cert90112_original) (cert90368_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert90624_original) (cert90880_original)) (CertSeq.append _ _ (cert91136_original) (cert91392_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert91648_original) (cert91904_original)) (CertSeq.append _ _ (cert92160_original) (CertSeq.append _ _ (cert92416_original) (cert92672_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup10_original
end
end Elkies28.K28CompactRoot.RawRoot
