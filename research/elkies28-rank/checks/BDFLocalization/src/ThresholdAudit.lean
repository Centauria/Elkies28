import K28CubicCoverage

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

namespace Elkies28.K28BFDCoverage

theorem threshold_200440 :
    Elkies28.BDFExact.smallPrimeClasses K28Cubic.K 200440 ⊆
      Subgroup.closure (primeNormSmallPrimeClasses K28Cubic.K 200440) :=
  smallPrimeClasses_subset_closure_primeNorm 200440

#print sig threshold_200440
#print axioms threshold_200440

end Elkies28.K28BFDCoverage
