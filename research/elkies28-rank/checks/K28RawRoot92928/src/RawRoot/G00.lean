import RawRoot.C00000
import RawRoot.C00256
import RawRoot.C00512
import RawRoot.C00768
import RawRoot.C01024
import RawRoot.C01280
import RawRoot.C01536
import RawRoot.C01792
import RawRoot.C02048
import RawRoot.C02304
import RawRoot.C02560
import RawRoot.C02816
import RawRoot.C03072
import RawRoot.C03328
import RawRoot.C03584
import RawRoot.C03840
import RawRoot.C04096
import RawRoot.C04352
import RawRoot.C04608
import RawRoot.C04864
import RawRoot.C05120
import RawRoot.C05376
import RawRoot.C05632
import RawRoot.C05888
import RawRoot.C06144
import RawRoot.C06400
import RawRoot.C06656
import RawRoot.C06912
import RawRoot.C07168
import RawRoot.C07424
import RawRoot.C07680
import RawRoot.C07936
import RawRoot.C08192

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

/-- A balanced block of 8448 literals, retaining the exact source indices. -/
def certGroup00 : Fin 8448 → RootCert :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (cert00000) (cert00256)) (Fin.append (cert00512) (cert00768))) (Fin.append (Fin.append (cert01024) (cert01280)) (Fin.append (cert01536) (cert01792)))) (Fin.append (Fin.append (Fin.append (cert02048) (cert02304)) (Fin.append (cert02560) (cert02816))) (Fin.append (Fin.append (cert03072) (cert03328)) (Fin.append (cert03584) (cert03840))))) (Fin.append (Fin.append (Fin.append (Fin.append (cert04096) (cert04352)) (Fin.append (cert04608) (cert04864))) (Fin.append (Fin.append (cert05120) (cert05376)) (Fin.append (cert05632) (cert05888)))) (Fin.append (Fin.append (Fin.append (cert06144) (cert06400)) (Fin.append (cert06656) (cert06912))) (Fin.append (Fin.append (cert07168) (cert07424)) (Fin.append (cert07680) (Fin.append (cert07936) (cert08192))))))

theorem certGroup00_original : CertSeq 0 certGroup00 := by
  unfold certGroup00
  exact CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert00000_original) (cert00256_original)) (CertSeq.append _ _ (cert00512_original) (cert00768_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert01024_original) (cert01280_original)) (CertSeq.append _ _ (cert01536_original) (cert01792_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert02048_original) (cert02304_original)) (CertSeq.append _ _ (cert02560_original) (cert02816_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert03072_original) (cert03328_original)) (CertSeq.append _ _ (cert03584_original) (cert03840_original))))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert04096_original) (cert04352_original)) (CertSeq.append _ _ (cert04608_original) (cert04864_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert05120_original) (cert05376_original)) (CertSeq.append _ _ (cert05632_original) (cert05888_original)))) (CertSeq.append _ _ (CertSeq.append _ _ (CertSeq.append _ _ (cert06144_original) (cert06400_original)) (CertSeq.append _ _ (cert06656_original) (cert06912_original))) (CertSeq.append _ _ (CertSeq.append _ _ (cert07168_original) (cert07424_original)) (CertSeq.append _ _ (cert07680_original) (CertSeq.append _ _ (cert07936_original) (cert08192_original))))))

#print axioms Elkies28.K28CompactRoot.RawRoot.certGroup00_original
end
end Elkies28.K28CompactRoot.RawRoot
