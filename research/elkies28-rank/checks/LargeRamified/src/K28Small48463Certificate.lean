import K28Small48463CertificateChi110
import K28Small48463CertificateChi101
import K28ActualCharacterData

namespace Elkies28.K28Small48463.Simple.Prime48463Root36551

open Elkies28.K28ActualCharacterData

/-- The actual field unit used for χ110, at the simple place of 48463. -/
theorem chi110Unit_small48463_simple_isSquare :
    IsSquare (algebraMap K28Cubic.K (New.LocField v) chi110Unit.val) := by
  rw [chi110Unit_value]
  exact chi110_small48463_simple_isSquare

/-- The actual field unit used for χ101, at the simple place of 48463. -/
theorem chi101Unit_small48463_simple_isSquare :
    IsSquare (algebraMap K28Cubic.K (New.LocField v) chi101Unit.val) := by
  rw [chi101Unit_value]
  exact chi101_small48463_simple_isSquare

#print sig chi110Unit_small48463_simple_isSquare
#print axioms chi110Unit_small48463_simple_isSquare
#print sig chi101Unit_small48463_simple_isSquare
#print axioms chi101Unit_small48463_simple_isSquare

end Elkies28.K28Small48463.Simple.Prime48463Root36551
