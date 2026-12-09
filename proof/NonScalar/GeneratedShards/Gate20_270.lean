import NonScalar.GeneratedShards.R000020R000070.Interval
import NonScalar.GeneratedShards.R000070R000170.Interval
import NonScalar.GeneratedShards.R000170R000270.Interval

namespace Elkies28.NonScalar.GeneratedShards.Gate20_270

open Elkies28.NonScalar

/-- Balanced concatenation of the three generated interval proofs. -/
theorem ordinaryPiOn_20_170 : OrdinaryPiOn 20 170 :=
  ordinaryPiOn_concat R000020R000070.ordinaryPiOn_20_70 R000070R000170.ordinaryPiOn_70_170

theorem ordinaryPiOn_20_270 : OrdinaryPiOn 20 270 :=
  ordinaryPiOn_concat ordinaryPiOn_20_170 R000170R000270.ordinaryPiOn_170_270

#check ordinaryPiOn_20_270
#print axioms ordinaryPiOn_20_170
#print axioms ordinaryPiOn_20_270

end Elkies28.NonScalar.GeneratedShards.Gate20_270
