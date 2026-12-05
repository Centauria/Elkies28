import K28CubicCoverage

open IsDedekindDomain
open scoped NumberField nonZeroDivisors

#print sig Elkies28.K28BFDCoverage.classGroupMk_exists_primeNorm_mul_eq_one_of_absNorm_sq
#print sig Elkies28.K28BFDCoverage.classGroupMk_eq_one_of_absNorm_cube
#print sig Elkies28.K28BFDCoverage.primeNormSmallPrimeClasses
#print sig Elkies28.K28BFDCoverage.smallPrimeClasses_subset_closure_primeNorm

#check @Elkies28.K28BFDCoverage.classGroupMk_exists_primeNorm_mul_eq_one_of_absNorm_sq
#check @Elkies28.K28BFDCoverage.classGroupMk_eq_one_of_absNorm_cube
#check @Elkies28.K28BFDCoverage.smallPrimeClasses_subset_closure_primeNorm

#print axioms Elkies28.K28BFDCoverage.classGroupMk_exists_primeNorm_mul_eq_one_of_absNorm_sq
#print axioms Elkies28.K28BFDCoverage.classGroupMk_eq_one_of_absNorm_cube
#print axioms Elkies28.K28BFDCoverage.smallPrimeClasses_subset_closure_primeNorm

-- BDF's actual threshold, specialized without introducing another premise.
example :
    Elkies28.BDFExact.smallPrimeClasses K28Cubic.K 200440 ⊆
      Subgroup.closure
        (Elkies28.K28BFDCoverage.primeNormSmallPrimeClasses K28Cubic.K 200440) :=
  Elkies28.K28BFDCoverage.smallPrimeClasses_subset_closure_primeNorm 200440
