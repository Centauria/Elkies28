import RawRoot.C25344
import RawRoot.C25600
import RawRoot.C25856
import RawRoot.C26112
import RawRoot.C26368
import RawRoot.C26624
import RawRoot.C26880
import RawRoot.C27136
import RawRoot.C27392
import RawRoot.C27648
import RawRoot.C27904
import RawRoot.C28160
import RawRoot.C28416
import RawRoot.C28672
import RawRoot.C28928
import RawRoot.C29184
import RawRoot.C29440
import RawRoot.C29696
import RawRoot.C29952
import RawRoot.C30208
import RawRoot.C30464
import RawRoot.C30720
import RawRoot.C30976
import RawRoot.C31232
import RawRoot.C31488
import RawRoot.C31744
import RawRoot.C32000
import RawRoot.C32256
import RawRoot.C32512
import RawRoot.C32768
import RawRoot.C33024
import RawRoot.C33280
import RawRoot.C33536

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup03 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert25344) (cert25600)) (Fin.append (cert25856) (cert26112))) (Fin.append (Fin.append (cert26368) (cert26624)) (Fin.append (cert26880) (cert27136)))) (Fin.append (Fin.append (Fin.append (cert27392) (cert27648)) (Fin.append (cert27904) (cert28160))) (Fin.append (Fin.append (cert28416) (cert28672)) (Fin.append (cert28928) (cert29184))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert29440) (cert29696)) (Fin.append (cert29952) (cert30208))) (Fin.append (Fin.append (cert30464) (cert30720)) (Fin.append (cert30976) (cert31232)))) (Fin.append (Fin.append (Fin.append (cert31488) (cert31744)) (Fin.append (cert32000) (cert32256))) (Fin.append (Fin.append (cert32512) (cert32768)) (Fin.append (cert33024) (Fin.append (cert33280) (cert33536))))))

theorem certGroup03_original : CertSeq 25344 certGroup03 := by
  unfold certGroup03
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert25344_original) (cert25600_original)) (CertSeq.append _ _ (cert25856_original) (cert26112_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert26368_original) (cert26624_original)) (CertSeq.append _ _ (cert26880_original) (cert27136_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert27392_original) (cert27648_original)) (CertSeq.append _ _ (cert27904_original) (cert28160_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert28416_original) (cert28672_original)) (CertSeq.append _ _ (cert28928_original) (cert29184_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert29440_original) (cert29696_original)) (CertSeq.append _ _ (cert29952_original) (cert30208_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert30464_original) (cert30720_original)) (CertSeq.append _ _ (cert30976_original) (cert31232_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert31488_original) (cert31744_original)) (CertSeq.append _ _ (cert32000_original) (cert32256_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert32512_original) (cert32768_original)) (CertSeq.append _ _ (cert33024_original) (CertSeq.append _ _ (cert33280_original) (cert33536_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup03_original
end
end Elkies28.K28CompactRoot.RawRoot
