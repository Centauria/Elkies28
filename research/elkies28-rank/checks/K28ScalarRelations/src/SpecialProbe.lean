import K28Special
import K28ScalarCSR

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

#check Set.ncard_insert_of_notMem
#check Set.ncard_pair
#check Set.eq_of_subset_of_ncard_le
#check Nat.card_coe_set_eq
#check ofNat_smul_eq_nsmul
#check Int.ofNat_smul
#check Int.natCast_smul_eq_nsmul
#check IsDedekindDomain.primesOver_finite
#check Ideal.pow_inertiaDeg
#check Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply'
#check multiplicity_eq_count_normalizedFactors
#check Elkies28.K28PrimeTwo.card_primesOver_two
#check Elkies28.K28PrimeFive.card_primesOver_five
#check Elkies28.K28PrimeThree.card_primesOver_three
#check Elkies28.K28PrimeThree.card_primesOver
#check Elkies28.K28PrimeTwo.norm_theta_add_one
#check Elkies28.K28PrimeTwo.norm_theta
