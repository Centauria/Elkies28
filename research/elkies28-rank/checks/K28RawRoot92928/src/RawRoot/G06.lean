import RawRoot.C50688
import RawRoot.C50944
import RawRoot.C51200
import RawRoot.C51456
import RawRoot.C51712
import RawRoot.C51968
import RawRoot.C52224
import RawRoot.C52480
import RawRoot.C52736
import RawRoot.C52992
import RawRoot.C53248
import RawRoot.C53504
import RawRoot.C53760
import RawRoot.C54016
import RawRoot.C54272
import RawRoot.C54528
import RawRoot.C54784
import RawRoot.C55040
import RawRoot.C55296
import RawRoot.C55552
import RawRoot.C55808
import RawRoot.C56064
import RawRoot.C56320
import RawRoot.C56576
import RawRoot.C56832
import RawRoot.C57088
import RawRoot.C57344
import RawRoot.C57600
import RawRoot.C57856
import RawRoot.C58112
import RawRoot.C58368
import RawRoot.C58624
import RawRoot.C58880

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup06 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert50688) (cert50944)) (Fin.append (cert51200) (cert51456))) (Fin.append (Fin.append (cert51712) (cert51968)) (Fin.append (cert52224) (cert52480)))) (Fin.append (Fin.append (Fin.append (cert52736) (cert52992)) (Fin.append (cert53248) (cert53504))) (Fin.append (Fin.append (cert53760) (cert54016)) (Fin.append (cert54272) (cert54528))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert54784) (cert55040)) (Fin.append (cert55296) (cert55552))) (Fin.append (Fin.append (cert55808) (cert56064)) (Fin.append (cert56320) (cert56576)))) (Fin.append (Fin.append (Fin.append (cert56832) (cert57088)) (Fin.append (cert57344) (cert57600))) (Fin.append (Fin.append (cert57856) (cert58112)) (Fin.append (cert58368) (Fin.append (cert58624) (cert58880))))))

theorem certGroup06_original : CertSeq 50688 certGroup06 := by
  unfold certGroup06
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert50688_original) (cert50944_original)) (CertSeq.append _ _ (cert51200_original) (cert51456_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert51712_original) (cert51968_original)) (CertSeq.append _ _ (cert52224_original) (cert52480_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert52736_original) (cert52992_original)) (CertSeq.append _ _ (cert53248_original) (cert53504_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert53760_original) (cert54016_original)) (CertSeq.append _ _ (cert54272_original) (cert54528_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert54784_original) (cert55040_original)) (CertSeq.append _ _ (cert55296_original) (cert55552_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert55808_original) (cert56064_original)) (CertSeq.append _ _ (cert56320_original) (cert56576_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert56832_original) (cert57088_original)) (CertSeq.append _ _ (cert57344_original) (cert57600_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert57856_original) (cert58112_original)) (CertSeq.append _ _ (cert58368_original) (CertSeq.append _ _ (cert58624_original) (cert58880_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup06_original
end
end Elkies28.K28CompactRoot.RawRoot
