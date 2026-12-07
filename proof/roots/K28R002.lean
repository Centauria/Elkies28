import K28RootDatum
import pratt.K28P000

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28R002
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28RootDatum
open Elkies28.K28GlobalPrime
open Elkies28.K28PrimeThree
theorem prime_2857 : Nat.Prime 2857 := Elkies28.PrattData.prime_2857
theorem prime_2903 : Nat.Prime 2903 := Elkies28.PrattData.prime_2903
theorem prime_2917 : Nat.Prime 2917 := Elkies28.PrattData.prime_2917
theorem prime_2927 : Nat.Prime 2927 := Elkies28.PrattData.prime_2927
theorem prime_2957 : Nat.Prime 2957 := Elkies28.PrattData.prime_2957
theorem prime_2963 : Nat.Prime 2963 := Elkies28.PrattData.prime_2963
theorem prime_2969 : Nat.Prime 2969 := Elkies28.PrattData.prime_2969
theorem prime_2971 : Nat.Prime 2971 := Elkies28.PrattData.prime_2971
theorem prime_2999 : Nat.Prime 2999 := Elkies28.PrattData.prime_2999
theorem prime_3001 : Nat.Prime 3001 := Elkies28.PrattData.prime_3001
theorem prime_3011 : Nat.Prime 3011 := Elkies28.PrattData.prime_3011
theorem prime_3023 : Nat.Prime 3023 := Elkies28.PrattData.prime_3023
theorem prime_3049 : Nat.Prime 3049 := Elkies28.PrattData.prime_3049
theorem prime_3061 : Nat.Prime 3061 := Elkies28.PrattData.prime_3061
theorem prime_3083 : Nat.Prime 3083 := Elkies28.PrattData.prime_3083
theorem prime_3089 : Nat.Prime 3089 := Elkies28.PrattData.prime_3089
theorem prime_3109 : Nat.Prime 3109 := Elkies28.PrattData.prime_3109
theorem prime_3119 : Nat.Prime 3119 := Elkies28.PrattData.prime_3119
theorem prime_3137 : Nat.Prime 3137 := Elkies28.PrattData.prime_3137
theorem prime_3163 : Nat.Prime 3163 := Elkies28.PrattData.prime_3163
theorem prime_3167 : Nat.Prime 3167 := Elkies28.PrattData.prime_3167
theorem prime_3169 : Nat.Prime 3169 := Elkies28.PrattData.prime_3169
theorem prime_3191 : Nat.Prime 3191 := Elkies28.PrattData.prime_3191
theorem prime_3209 : Nat.Prime 3209 := Elkies28.PrattData.prime_3209
theorem prime_3217 : Nat.Prime 3217 := Elkies28.PrattData.prime_3217
theorem prime_3221 : Nat.Prime 3221 := Elkies28.PrattData.prime_3221
theorem prime_3229 : Nat.Prime 3229 := Elkies28.PrattData.prime_3229
theorem prime_3253 : Nat.Prime 3253 := Elkies28.PrattData.prime_3253
theorem prime_3257 : Nat.Prime 3257 := Elkies28.PrattData.prime_3257
theorem prime_3299 : Nat.Prime 3299 := Elkies28.PrattData.prime_3299
theorem prime_3301 : Nat.Prime 3301 := Elkies28.PrattData.prime_3301
theorem prime_3313 : Nat.Prime 3313 := Elkies28.PrattData.prime_3313
theorem prime_3331 : Nat.Prime 3331 := Elkies28.PrattData.prime_3331
theorem prime_3343 : Nat.Prime 3343 := Elkies28.PrattData.prime_3343
theorem prime_3347 : Nat.Prime 3347 := Elkies28.PrattData.prime_3347
theorem prime_3361 : Nat.Prime 3361 := Elkies28.PrattData.prime_3361
theorem prime_3371 : Nat.Prime 3371 := Elkies28.PrattData.prime_3371
theorem prime_3373 : Nat.Prime 3373 := Elkies28.PrattData.prime_3373
theorem prime_3389 : Nat.Prime 3389 := Elkies28.PrattData.prime_3389
theorem prime_3391 : Nat.Prime 3391 := Elkies28.PrattData.prime_3391
theorem prime_3407 : Nat.Prime 3407 := Elkies28.PrattData.prime_3407
theorem prime_3457 : Nat.Prime 3457 := Elkies28.PrattData.prime_3457
theorem prime_3461 : Nat.Prime 3461 := Elkies28.PrattData.prime_3461
theorem prime_3463 : Nat.Prime 3463 := Elkies28.PrattData.prime_3463
theorem prime_3467 : Nat.Prime 3467 := Elkies28.PrattData.prime_3467
theorem prime_3469 : Nat.Prime 3469 := Elkies28.PrattData.prime_3469
theorem prime_3499 : Nat.Prime 3499 := Elkies28.PrattData.prime_3499
theorem prime_3533 : Nat.Prime 3533 := Elkies28.PrattData.prime_3533
theorem prime_3539 : Nat.Prime 3539 := Elkies28.PrattData.prime_3539
theorem prime_3557 : Nat.Prime 3557 := Elkies28.PrattData.prime_3557
theorem prime_3559 : Nat.Prime 3559 := Elkies28.PrattData.prime_3559
theorem prime_3571 : Nat.Prime 3571 := Elkies28.PrattData.prime_3571
theorem prime_3581 : Nat.Prime 3581 := Elkies28.PrattData.prime_3581
theorem prime_3583 : Nat.Prime 3583 := Elkies28.PrattData.prime_3583
theorem prime_3607 : Nat.Prime 3607 := Elkies28.PrattData.prime_3607
theorem prime_3617 : Nat.Prime 3617 := Elkies28.PrattData.prime_3617
theorem prime_3623 : Nat.Prime 3623 := Elkies28.PrattData.prime_3623
theorem prime_3631 : Nat.Prime 3631 := Elkies28.PrattData.prime_3631
theorem prime_3643 : Nat.Prime 3643 := Elkies28.PrattData.prime_3643
theorem prime_3659 : Nat.Prime 3659 := Elkies28.PrattData.prime_3659
theorem prime_3671 : Nat.Prime 3671 := Elkies28.PrattData.prime_3671
theorem prime_3673 : Nat.Prime 3673 := Elkies28.PrattData.prime_3673
theorem prime_3677 : Nat.Prime 3677 := Elkies28.PrattData.prime_3677
theorem prime_3691 : Nat.Prime 3691 := Elkies28.PrattData.prime_3691
theorem prime_3697 : Nat.Prime 3697 := Elkies28.PrattData.prime_3697
theorem prime_3701 : Nat.Prime 3701 := Elkies28.PrattData.prime_3701
theorem prime_3709 : Nat.Prime 3709 := Elkies28.PrattData.prime_3709
theorem prime_3719 : Nat.Prime 3719 := Elkies28.PrattData.prime_3719
theorem prime_3727 : Nat.Prime 3727 := Elkies28.PrattData.prime_3727
theorem prime_3739 : Nat.Prime 3739 := Elkies28.PrattData.prime_3739
theorem prime_3761 : Nat.Prime 3761 := Elkies28.PrattData.prime_3761
theorem prime_3797 : Nat.Prime 3797 := Elkies28.PrattData.prime_3797
theorem prime_3803 : Nat.Prime 3803 := Elkies28.PrattData.prime_3803
theorem prime_3823 : Nat.Prime 3823 := Elkies28.PrattData.prime_3823
theorem prime_3833 : Nat.Prime 3833 := Elkies28.PrattData.prime_3833
theorem prime_3847 : Nat.Prime 3847 := Elkies28.PrattData.prime_3847
theorem prime_3851 : Nat.Prime 3851 := Elkies28.PrattData.prime_3851
theorem prime_3863 : Nat.Prime 3863 := Elkies28.PrattData.prime_3863
theorem prime_3889 : Nat.Prime 3889 := Elkies28.PrattData.prime_3889
theorem prime_3907 : Nat.Prime 3907 := Elkies28.PrattData.prime_3907
theorem prime_3911 : Nat.Prime 3911 := Elkies28.PrattData.prime_3911
theorem prime_3931 : Nat.Prime 3931 := Elkies28.PrattData.prime_3931
theorem prime_3943 : Nat.Prime 3943 := Elkies28.PrattData.prime_3943
theorem prime_3989 : Nat.Prime 3989 := Elkies28.PrattData.prime_3989
theorem prime_4003 : Nat.Prime 4003 := Elkies28.PrattData.prime_4003
theorem prime_4007 : Nat.Prime 4007 := Elkies28.PrattData.prime_4007
theorem prime_4013 : Nat.Prime 4013 := Elkies28.PrattData.prime_4013
theorem prime_4019 : Nat.Prime 4019 := Elkies28.PrattData.prime_4019
theorem prime_4021 : Nat.Prime 4021 := Elkies28.PrattData.prime_4021
theorem prime_4027 : Nat.Prime 4027 := Elkies28.PrattData.prime_4027
theorem prime_4049 : Nat.Prime 4049 := Elkies28.PrattData.prime_4049
theorem prime_4057 : Nat.Prime 4057 := Elkies28.PrattData.prime_4057
theorem prime_4073 : Nat.Prime 4073 := Elkies28.PrattData.prime_4073
theorem prime_4079 : Nat.Prime 4079 := Elkies28.PrattData.prime_4079
theorem prime_4093 : Nat.Prime 4093 := Elkies28.PrattData.prime_4093
theorem prime_4099 : Nat.Prime 4099 := Elkies28.PrattData.prime_4099
theorem prime_4111 : Nat.Prime 4111 := Elkies28.PrattData.prime_4111
theorem prime_4127 : Nat.Prime 4127 := Elkies28.PrattData.prime_4127
theorem prime_4129 : Nat.Prime 4129 := Elkies28.PrattData.prime_4129
theorem prime_4133 : Nat.Prime 4133 := Elkies28.PrattData.prime_4133
theorem prime_4139 : Nat.Prime 4139 := Elkies28.PrattData.prime_4139
theorem prime_4153 : Nat.Prime 4153 := Elkies28.PrattData.prime_4153
theorem prime_4157 : Nat.Prime 4157 := Elkies28.PrattData.prime_4157
theorem prime_4159 : Nat.Prime 4159 := Elkies28.PrattData.prime_4159
theorem prime_4201 : Nat.Prime 4201 := Elkies28.PrattData.prime_4201
theorem prime_4211 : Nat.Prime 4211 := Elkies28.PrattData.prime_4211
theorem prime_4217 : Nat.Prime 4217 := Elkies28.PrattData.prime_4217
theorem prime_4243 : Nat.Prime 4243 := Elkies28.PrattData.prime_4243
theorem prime_4253 : Nat.Prime 4253 := Elkies28.PrattData.prime_4253
theorem prime_4259 : Nat.Prime 4259 := Elkies28.PrattData.prime_4259
theorem prime_4271 : Nat.Prime 4271 := Elkies28.PrattData.prime_4271
theorem prime_4283 : Nat.Prime 4283 := Elkies28.PrattData.prime_4283
theorem prime_4289 : Nat.Prime 4289 := Elkies28.PrattData.prime_4289
theorem prime_4297 : Nat.Prime 4297 := Elkies28.PrattData.prime_4297
theorem prime_4337 : Nat.Prime 4337 := Elkies28.PrattData.prime_4337
theorem prime_4339 : Nat.Prime 4339 := Elkies28.PrattData.prime_4339
theorem prime_4349 : Nat.Prime 4349 := Elkies28.PrattData.prime_4349
theorem prime_4357 : Nat.Prime 4357 := Elkies28.PrattData.prime_4357
theorem prime_4363 : Nat.Prime 4363 := Elkies28.PrattData.prime_4363
theorem prime_4373 : Nat.Prime 4373 := Elkies28.PrattData.prime_4373
theorem prime_4391 : Nat.Prime 4391 := Elkies28.PrattData.prime_4391
theorem prime_4397 : Nat.Prime 4397 := Elkies28.PrattData.prime_4397
theorem prime_4409 : Nat.Prime 4409 := Elkies28.PrattData.prime_4409
theorem prime_4441 : Nat.Prime 4441 := Elkies28.PrattData.prime_4441
theorem prime_4447 : Nat.Prime 4447 := Elkies28.PrattData.prime_4447
theorem prime_4451 : Nat.Prime 4451 := Elkies28.PrattData.prime_4451
theorem prime_4457 : Nat.Prime 4457 := Elkies28.PrattData.prime_4457
theorem prime_4463 : Nat.Prime 4463 := Elkies28.PrattData.prime_4463
theorem prime_4493 : Nat.Prime 4493 := Elkies28.PrattData.prime_4493
theorem prime_4507 : Nat.Prime 4507 := Elkies28.PrattData.prime_4507
theorem prime_4513 : Nat.Prime 4513 := Elkies28.PrattData.prime_4513
theorem prime_4517 : Nat.Prime 4517 := Elkies28.PrattData.prime_4517
theorem prime_4519 : Nat.Prime 4519 := Elkies28.PrattData.prime_4519
theorem prime_4523 : Nat.Prime 4523 := Elkies28.PrattData.prime_4523
theorem prime_4549 : Nat.Prime 4549 := Elkies28.PrattData.prime_4549
theorem prime_4561 : Nat.Prime 4561 := Elkies28.PrattData.prime_4561
theorem prime_4567 : Nat.Prime 4567 := Elkies28.PrattData.prime_4567
theorem exponent_2857 : ¬ 2857 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2857 (by decide)
theorem exponent_2903 : ¬ 2903 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2903 (by decide)
theorem exponent_2917 : ¬ 2917 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2917 (by decide)
theorem exponent_2927 : ¬ 2927 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2927 (by decide)
theorem exponent_2957 : ¬ 2957 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2957 (by decide)
theorem exponent_2963 : ¬ 2963 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2963 (by decide)
theorem exponent_2969 : ¬ 2969 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2969 (by decide)
theorem exponent_2971 : ¬ 2971 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2971 (by decide)
theorem exponent_2999 : ¬ 2999 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2999 (by decide)
theorem exponent_3001 : ¬ 3001 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3001 (by decide)
theorem exponent_3011 : ¬ 3011 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3011 (by decide)
theorem exponent_3023 : ¬ 3023 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3023 (by decide)
theorem exponent_3049 : ¬ 3049 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3049 (by decide)
theorem exponent_3061 : ¬ 3061 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3061 (by decide)
theorem exponent_3083 : ¬ 3083 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3083 (by decide)
theorem exponent_3089 : ¬ 3089 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3089 (by decide)
theorem exponent_3109 : ¬ 3109 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3109 (by decide)
theorem exponent_3119 : ¬ 3119 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3119 (by decide)
theorem exponent_3137 : ¬ 3137 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3137 (by decide)
theorem exponent_3163 : ¬ 3163 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3163 (by decide)
theorem exponent_3167 : ¬ 3167 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3167 (by decide)
theorem exponent_3169 : ¬ 3169 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3169 (by decide)
theorem exponent_3191 : ¬ 3191 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3191 (by decide)
theorem exponent_3209 : ¬ 3209 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3209 (by decide)
theorem exponent_3217 : ¬ 3217 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3217 (by decide)
theorem exponent_3221 : ¬ 3221 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3221 (by decide)
theorem exponent_3229 : ¬ 3229 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3229 (by decide)
theorem exponent_3253 : ¬ 3253 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3253 (by decide)
theorem exponent_3257 : ¬ 3257 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3257 (by decide)
theorem exponent_3299 : ¬ 3299 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3299 (by decide)
theorem exponent_3301 : ¬ 3301 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3301 (by decide)
theorem exponent_3313 : ¬ 3313 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3313 (by decide)
theorem exponent_3331 : ¬ 3331 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3331 (by decide)
theorem exponent_3343 : ¬ 3343 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3343 (by decide)
theorem exponent_3347 : ¬ 3347 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3347 (by decide)
theorem exponent_3361 : ¬ 3361 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3361 (by decide)
theorem exponent_3371 : ¬ 3371 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3371 (by decide)
theorem exponent_3373 : ¬ 3373 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3373 (by decide)
theorem exponent_3389 : ¬ 3389 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3389 (by decide)
theorem exponent_3391 : ¬ 3391 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3391 (by decide)
theorem exponent_3407 : ¬ 3407 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3407 (by decide)
theorem exponent_3457 : ¬ 3457 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3457 (by decide)
theorem exponent_3461 : ¬ 3461 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3461 (by decide)
theorem exponent_3463 : ¬ 3463 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3463 (by decide)
theorem exponent_3467 : ¬ 3467 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3467 (by decide)
theorem exponent_3469 : ¬ 3469 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3469 (by decide)
theorem exponent_3499 : ¬ 3499 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3499 (by decide)
theorem exponent_3533 : ¬ 3533 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3533 (by decide)
theorem exponent_3539 : ¬ 3539 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3539 (by decide)
theorem exponent_3557 : ¬ 3557 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3557 (by decide)
theorem exponent_3559 : ¬ 3559 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3559 (by decide)
theorem exponent_3571 : ¬ 3571 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3571 (by decide)
theorem exponent_3581 : ¬ 3581 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3581 (by decide)
theorem exponent_3583 : ¬ 3583 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3583 (by decide)
theorem exponent_3607 : ¬ 3607 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3607 (by decide)
theorem exponent_3617 : ¬ 3617 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3617 (by decide)
theorem exponent_3623 : ¬ 3623 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3623 (by decide)
theorem exponent_3631 : ¬ 3631 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3631 (by decide)
theorem exponent_3643 : ¬ 3643 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3643 (by decide)
theorem exponent_3659 : ¬ 3659 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3659 (by decide)
theorem exponent_3671 : ¬ 3671 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3671 (by decide)
theorem exponent_3673 : ¬ 3673 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3673 (by decide)
theorem exponent_3677 : ¬ 3677 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3677 (by decide)
theorem exponent_3691 : ¬ 3691 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3691 (by decide)
theorem exponent_3697 : ¬ 3697 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3697 (by decide)
theorem exponent_3701 : ¬ 3701 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3701 (by decide)
theorem exponent_3709 : ¬ 3709 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3709 (by decide)
theorem exponent_3719 : ¬ 3719 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3719 (by decide)
theorem exponent_3727 : ¬ 3727 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3727 (by decide)
theorem exponent_3739 : ¬ 3739 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3739 (by decide)
theorem exponent_3761 : ¬ 3761 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3761 (by decide)
theorem exponent_3797 : ¬ 3797 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3797 (by decide)
theorem exponent_3803 : ¬ 3803 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3803 (by decide)
theorem exponent_3823 : ¬ 3823 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3823 (by decide)
theorem exponent_3833 : ¬ 3833 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3833 (by decide)
theorem exponent_3847 : ¬ 3847 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3847 (by decide)
theorem exponent_3851 : ¬ 3851 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3851 (by decide)
theorem exponent_3863 : ¬ 3863 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3863 (by decide)
theorem exponent_3889 : ¬ 3889 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3889 (by decide)
theorem exponent_3907 : ¬ 3907 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3907 (by decide)
theorem exponent_3911 : ¬ 3911 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3911 (by decide)
theorem exponent_3931 : ¬ 3931 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3931 (by decide)
theorem exponent_3943 : ¬ 3943 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3943 (by decide)
theorem exponent_3989 : ¬ 3989 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 3989 (by decide)
theorem exponent_4003 : ¬ 4003 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4003 (by decide)
theorem exponent_4007 : ¬ 4007 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4007 (by decide)
theorem exponent_4013 : ¬ 4013 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4013 (by decide)
theorem exponent_4019 : ¬ 4019 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4019 (by decide)
theorem exponent_4021 : ¬ 4021 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4021 (by decide)
theorem exponent_4027 : ¬ 4027 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4027 (by decide)
theorem exponent_4049 : ¬ 4049 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4049 (by decide)
theorem exponent_4057 : ¬ 4057 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4057 (by decide)
theorem exponent_4073 : ¬ 4073 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4073 (by decide)
theorem exponent_4079 : ¬ 4079 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4079 (by decide)
theorem exponent_4093 : ¬ 4093 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4093 (by decide)
theorem exponent_4099 : ¬ 4099 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4099 (by decide)
theorem exponent_4111 : ¬ 4111 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4111 (by decide)
theorem exponent_4127 : ¬ 4127 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4127 (by decide)
theorem exponent_4129 : ¬ 4129 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4129 (by decide)
theorem exponent_4133 : ¬ 4133 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4133 (by decide)
theorem exponent_4139 : ¬ 4139 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4139 (by decide)
theorem exponent_4153 : ¬ 4153 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4153 (by decide)
theorem exponent_4157 : ¬ 4157 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4157 (by decide)
theorem exponent_4159 : ¬ 4159 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4159 (by decide)
theorem exponent_4201 : ¬ 4201 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4201 (by decide)
theorem exponent_4211 : ¬ 4211 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4211 (by decide)
theorem exponent_4217 : ¬ 4217 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4217 (by decide)
theorem exponent_4243 : ¬ 4243 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4243 (by decide)
theorem exponent_4253 : ¬ 4253 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4253 (by decide)
theorem exponent_4259 : ¬ 4259 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4259 (by decide)
theorem exponent_4271 : ¬ 4271 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4271 (by decide)
theorem exponent_4283 : ¬ 4283 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4283 (by decide)
theorem exponent_4289 : ¬ 4289 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4289 (by decide)
theorem exponent_4297 : ¬ 4297 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4297 (by decide)
theorem exponent_4337 : ¬ 4337 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4337 (by decide)
theorem exponent_4339 : ¬ 4339 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4339 (by decide)
theorem exponent_4349 : ¬ 4349 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4349 (by decide)
theorem exponent_4357 : ¬ 4357 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4357 (by decide)
theorem exponent_4363 : ¬ 4363 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4363 (by decide)
theorem exponent_4373 : ¬ 4373 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4373 (by decide)
theorem exponent_4391 : ¬ 4391 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4391 (by decide)
theorem exponent_4397 : ¬ 4397 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4397 (by decide)
theorem exponent_4409 : ¬ 4409 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4409 (by decide)
theorem exponent_4441 : ¬ 4441 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4441 (by decide)
theorem exponent_4447 : ¬ 4447 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4447 (by decide)
theorem exponent_4451 : ¬ 4451 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4451 (by decide)
theorem exponent_4457 : ¬ 4457 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4457 (by decide)
theorem exponent_4463 : ¬ 4463 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4463 (by decide)
theorem exponent_4493 : ¬ 4493 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4493 (by decide)
theorem exponent_4507 : ¬ 4507 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4507 (by decide)
theorem exponent_4513 : ¬ 4513 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4513 (by decide)
theorem exponent_4517 : ¬ 4517 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4517 (by decide)
theorem exponent_4519 : ¬ 4519 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4519 (by decide)
theorem exponent_4523 : ¬ 4523 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4523 (by decide)
theorem exponent_4549 : ¬ 4549 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4549 (by decide)
theorem exponent_4561 : ¬ 4561 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4561 (by decide)
theorem exponent_4567 : ¬ 4567 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4567 (by decide)
def datum000 : Datum :=
  ⟨415, 2857, 1567, 1799, prime_2857, exponent_2857, by decide, by decide, by decide⟩
def datum001 : Datum :=
  ⟨416, 2857, 1730, 651, prime_2857, exponent_2857, by decide, by decide, by decide⟩
def datum002 : Datum :=
  ⟨417, 2903, 1094, 1929, prime_2903, exponent_2903, by decide, by decide, by decide⟩
def datum003 : Datum :=
  ⟨418, 2917, 1214, 763, prime_2917, exponent_2917, by decide, by decide, by decide⟩
def datum004 : Datum :=
  ⟨419, 2917, 2053, 548, prime_2917, exponent_2917, by decide, by decide, by decide⟩
def datum005 : Datum :=
  ⟨420, 2917, 2483, 1606, prime_2917, exponent_2917, by decide, by decide, by decide⟩
def datum006 : Datum :=
  ⟨421, 2927, 281, 1214, prime_2927, exponent_2927, by decide, by decide, by decide⟩
def datum007 : Datum :=
  ⟨422, 2957, 1601, 2562, prime_2957, exponent_2957, by decide, by decide, by decide⟩
def datum008 : Datum :=
  ⟨423, 2963, 2715, 1916, prime_2963, exponent_2963, by decide, by decide, by decide⟩
def datum009 : Datum :=
  ⟨424, 2969, 2516, 1710, prime_2969, exponent_2969, by decide, by decide, by decide⟩
def datum010 : Datum :=
  ⟨425, 2971, 77, 473, prime_2971, exponent_2971, by decide, by decide, by decide⟩
def datum011 : Datum :=
  ⟨426, 2971, 496, 2921, prime_2971, exponent_2971, by decide, by decide, by decide⟩
def datum012 : Datum :=
  ⟨427, 2971, 2215, 2548, prime_2971, exponent_2971, by decide, by decide, by decide⟩
def datum013 : Datum :=
  ⟨428, 2999, 328, 418, prime_2999, exponent_2999, by decide, by decide, by decide⟩
def datum014 : Datum :=
  ⟨429, 3001, 2262, 926, prime_3001, exponent_3001, by decide, by decide, by decide⟩
def datum015 : Datum :=
  ⟨430, 3011, 953, 164, prime_3011, exponent_3011, by decide, by decide, by decide⟩
def datum016 : Datum :=
  ⟨431, 3023, 201, 1723, prime_3023, exponent_3023, by decide, by decide, by decide⟩
def datum017 : Datum :=
  ⟨432, 3023, 2371, 1998, prime_3023, exponent_3023, by decide, by decide, by decide⟩
def datum018 : Datum :=
  ⟨433, 3023, 2423, 2325, prime_3023, exponent_3023, by decide, by decide, by decide⟩
def datum019 : Datum :=
  ⟨434, 3049, 3047, 2913, prime_3049, exponent_3049, by decide, by decide, by decide⟩
def datum020 : Datum :=
  ⟨435, 3061, 659, 2503, prime_3061, exponent_3061, by decide, by decide, by decide⟩
def datum021 : Datum :=
  ⟨436, 3083, 2621, 2256, prime_3083, exponent_3083, by decide, by decide, by decide⟩
def datum022 : Datum :=
  ⟨437, 3089, 2360, 70, prime_3089, exponent_3089, by decide, by decide, by decide⟩
def datum023 : Datum :=
  ⟨438, 3109, 1927, 3021, prime_3109, exponent_3109, by decide, by decide, by decide⟩
def datum024 : Datum :=
  ⟨439, 3119, 2319, 607, prime_3119, exponent_3119, by decide, by decide, by decide⟩
def datum025 : Datum :=
  ⟨440, 3137, 161, 1933, prime_3137, exponent_3137, by decide, by decide, by decide⟩
def datum026 : Datum :=
  ⟨441, 3137, 920, 1454, prime_3137, exponent_3137, by decide, by decide, by decide⟩
def datum027 : Datum :=
  ⟨442, 3137, 1007, 2887, prime_3137, exponent_3137, by decide, by decide, by decide⟩
def datum028 : Datum :=
  ⟨443, 3163, 2969, 1525, prime_3163, exponent_3163, by decide, by decide, by decide⟩
def datum029 : Datum :=
  ⟨444, 3167, 2969, 1555, prime_3167, exponent_3167, by decide, by decide, by decide⟩
def datum030 : Datum :=
  ⟨445, 3169, 751, 2200, prime_3169, exponent_3169, by decide, by decide, by decide⟩
def datum031 : Datum :=
  ⟨446, 3169, 758, 1161, prime_3169, exponent_3169, by decide, by decide, by decide⟩
def datum032 : Datum :=
  ⟨447, 3169, 2954, 2977, prime_3169, exponent_3169, by decide, by decide, by decide⟩
def datum033 : Datum :=
  ⟨448, 3191, 808, 2906, prime_3191, exponent_3191, by decide, by decide, by decide⟩
def datum034 : Datum :=
  ⟨449, 3191, 1599, 1511, prime_3191, exponent_3191, by decide, by decide, by decide⟩
def datum035 : Datum :=
  ⟨450, 3191, 3032, 1965, prime_3191, exponent_3191, by decide, by decide, by decide⟩
def datum036 : Datum :=
  ⟨451, 3209, 770, 2172, prime_3209, exponent_3209, by decide, by decide, by decide⟩
def datum037 : Datum :=
  ⟨452, 3217, 1931, 769, prime_3217, exponent_3217, by decide, by decide, by decide⟩
def datum038 : Datum :=
  ⟨453, 3221, 2802, 1019, prime_3221, exponent_3221, by decide, by decide, by decide⟩
def datum039 : Datum :=
  ⟨454, 3229, 1015, 3109, prime_3229, exponent_3229, by decide, by decide, by decide⟩
def datum040 : Datum :=
  ⟨455, 3253, 415, 1141, prime_3253, exponent_3253, by decide, by decide, by decide⟩
def datum041 : Datum :=
  ⟨456, 3257, 138, 1168, prime_3257, exponent_3257, by decide, by decide, by decide⟩
def datum042 : Datum :=
  ⟨457, 3257, 1833, 3009, prime_3257, exponent_3257, by decide, by decide, by decide⟩
def datum043 : Datum :=
  ⟨458, 3257, 2527, 2337, prime_3257, exponent_3257, by decide, by decide, by decide⟩
def datum044 : Datum :=
  ⟨459, 3299, 2766, 3091, prime_3299, exponent_3299, by decide, by decide, by decide⟩
def datum045 : Datum :=
  ⟨460, 3301, 555, 2483, prime_3301, exponent_3301, by decide, by decide, by decide⟩
def datum046 : Datum :=
  ⟨461, 3313, 3105, 2798, prime_3313, exponent_3313, by decide, by decide, by decide⟩
def datum047 : Datum :=
  ⟨462, 3331, 1218, 272, prime_3331, exponent_3331, by decide, by decide, by decide⟩
def datum048 : Datum :=
  ⟨463, 3331, 2751, 1697, prime_3331, exponent_3331, by decide, by decide, by decide⟩
def datum049 : Datum :=
  ⟨464, 3331, 3162, 1362, prime_3331, exponent_3331, by decide, by decide, by decide⟩
def datum050 : Datum :=
  ⟨465, 3343, 781, 1084, prime_3343, exponent_3343, by decide, by decide, by decide⟩
def datum051 : Datum :=
  ⟨466, 3347, 3004, 1010, prime_3347, exponent_3347, by decide, by decide, by decide⟩
def datum052 : Datum :=
  ⟨467, 3361, 79, 915, prime_3361, exponent_3361, by decide, by decide, by decide⟩
def datum053 : Datum :=
  ⟨468, 3371, 636, 1748, prime_3371, exponent_3371, by decide, by decide, by decide⟩
def datum054 : Datum :=
  ⟨469, 3373, 646, 1411, prime_3373, exponent_3373, by decide, by decide, by decide⟩
def datum055 : Datum :=
  ⟨470, 3389, 2258, 884, prime_3389, exponent_3389, by decide, by decide, by decide⟩
def datum056 : Datum :=
  ⟨471, 3391, 2366, 1959, prime_3391, exponent_3391, by decide, by decide, by decide⟩
def datum057 : Datum :=
  ⟨472, 3407, 72, 2295, prime_3407, exponent_3407, by decide, by decide, by decide⟩
def datum058 : Datum :=
  ⟨473, 3407, 2188, 864, prime_3407, exponent_3407, by decide, by decide, by decide⟩
def datum059 : Datum :=
  ⟨474, 3407, 2287, 248, prime_3407, exponent_3407, by decide, by decide, by decide⟩
def datum060 : Datum :=
  ⟨475, 3457, 3263, 2609, prime_3457, exponent_3457, by decide, by decide, by decide⟩
def datum061 : Datum :=
  ⟨476, 3461, 1643, 113, prime_3461, exponent_3461, by decide, by decide, by decide⟩
def datum062 : Datum :=
  ⟨477, 3463, 2337, 2069, prime_3463, exponent_3463, by decide, by decide, by decide⟩
def datum063 : Datum :=
  ⟨478, 3467, 2372, 73, prime_3467, exponent_3467, by decide, by decide, by decide⟩
def datum064 : Datum :=
  ⟨479, 3469, 1131, 3174, prime_3469, exponent_3469, by decide, by decide, by decide⟩
def datum065 : Datum :=
  ⟨480, 3499, 3100, 2377, prime_3499, exponent_3499, by decide, by decide, by decide⟩
def datum066 : Datum :=
  ⟨481, 3533, 2587, 260, prime_3533, exponent_3533, by decide, by decide, by decide⟩
def datum067 : Datum :=
  ⟨482, 3539, 253, 883, prime_3539, exponent_3539, by decide, by decide, by decide⟩
def datum068 : Datum :=
  ⟨483, 3557, 930, 387, prime_3557, exponent_3557, by decide, by decide, by decide⟩
def datum069 : Datum :=
  ⟨484, 3559, 513, 3225, prime_3559, exponent_3559, by decide, by decide, by decide⟩
def datum070 : Datum :=
  ⟨485, 3571, 1451, 257, prime_3571, exponent_3571, by decide, by decide, by decide⟩
def datum071 : Datum :=
  ⟨486, 3581, 13, 2451, prime_3581, exponent_3581, by decide, by decide, by decide⟩
def datum072 : Datum :=
  ⟨487, 3583, 842, 2215, prime_3583, exponent_3583, by decide, by decide, by decide⟩
def datum073 : Datum :=
  ⟨488, 3607, 2622, 2724, prime_3607, exponent_3607, by decide, by decide, by decide⟩
def datum074 : Datum :=
  ⟨489, 3607, 3180, 1468, prime_3607, exponent_3607, by decide, by decide, by decide⟩
def datum075 : Datum :=
  ⟨490, 3607, 3489, 3022, prime_3607, exponent_3607, by decide, by decide, by decide⟩
def datum076 : Datum :=
  ⟨491, 3617, 1352, 1599, prime_3617, exponent_3617, by decide, by decide, by decide⟩
def datum077 : Datum :=
  ⟨492, 3623, 101, 1059, prime_3623, exponent_3623, by decide, by decide, by decide⟩
def datum078 : Datum :=
  ⟨493, 3623, 2681, 2600, prime_3623, exponent_3623, by decide, by decide, by decide⟩
def datum079 : Datum :=
  ⟨494, 3623, 2857, 3587, prime_3623, exponent_3623, by decide, by decide, by decide⟩
def datum080 : Datum :=
  ⟨495, 3631, 3202, 3377, prime_3631, exponent_3631, by decide, by decide, by decide⟩
def datum081 : Datum :=
  ⟨496, 3643, 294, 2957, prime_3643, exponent_3643, by decide, by decide, by decide⟩
def datum082 : Datum :=
  ⟨497, 3643, 823, 505, prime_3643, exponent_3643, by decide, by decide, by decide⟩
def datum083 : Datum :=
  ⟨498, 3643, 2652, 181, prime_3643, exponent_3643, by decide, by decide, by decide⟩
def datum084 : Datum :=
  ⟨499, 3659, 110, 1149, prime_3659, exponent_3659, by decide, by decide, by decide⟩
def datum085 : Datum :=
  ⟨500, 3659, 918, 2969, prime_3659, exponent_3659, by decide, by decide, by decide⟩
def datum086 : Datum :=
  ⟨501, 3659, 3610, 3200, prime_3659, exponent_3659, by decide, by decide, by decide⟩
def datum087 : Datum :=
  ⟨502, 3671, 2749, 1396, prime_3671, exponent_3671, by decide, by decide, by decide⟩
def datum088 : Datum :=
  ⟨503, 3673, 1279, 3506, prime_3673, exponent_3673, by decide, by decide, by decide⟩
def datum089 : Datum :=
  ⟨504, 3677, 19, 3455, prime_3677, exponent_3677, by decide, by decide, by decide⟩
def datum090 : Datum :=
  ⟨505, 3677, 1635, 2188, prime_3677, exponent_3677, by decide, by decide, by decide⟩
def datum091 : Datum :=
  ⟨506, 3677, 2255, 1711, prime_3677, exponent_3677, by decide, by decide, by decide⟩
def datum092 : Datum :=
  ⟨507, 3691, 465, 979, prime_3691, exponent_3691, by decide, by decide, by decide⟩
def datum093 : Datum :=
  ⟨508, 3697, 269, 1775, prime_3697, exponent_3697, by decide, by decide, by decide⟩
def datum094 : Datum :=
  ⟨509, 3701, 1676, 1218, prime_3701, exponent_3701, by decide, by decide, by decide⟩
def datum095 : Datum :=
  ⟨510, 3709, 2232, 2844, prime_3709, exponent_3709, by decide, by decide, by decide⟩
def datum096 : Datum :=
  ⟨511, 3719, 228, 3234, prime_3719, exponent_3719, by decide, by decide, by decide⟩
def datum097 : Datum :=
  ⟨512, 3727, 328, 1161, prime_3727, exponent_3727, by decide, by decide, by decide⟩
def datum098 : Datum :=
  ⟨513, 3739, 840, 2700, prime_3739, exponent_3739, by decide, by decide, by decide⟩
def datum099 : Datum :=
  ⟨514, 3739, 2899, 86, prime_3739, exponent_3739, by decide, by decide, by decide⟩
def datum100 : Datum :=
  ⟨515, 3739, 3399, 953, prime_3739, exponent_3739, by decide, by decide, by decide⟩
def datum101 : Datum :=
  ⟨516, 3761, 1331, 2616, prime_3761, exponent_3761, by decide, by decide, by decide⟩
def datum102 : Datum :=
  ⟨517, 3761, 2592, 3032, prime_3761, exponent_3761, by decide, by decide, by decide⟩
def datum103 : Datum :=
  ⟨518, 3761, 3548, 1874, prime_3761, exponent_3761, by decide, by decide, by decide⟩
def datum104 : Datum :=
  ⟨519, 3797, 657, 163, prime_3797, exponent_3797, by decide, by decide, by decide⟩
def datum105 : Datum :=
  ⟨520, 3797, 1626, 890, prime_3797, exponent_3797, by decide, by decide, by decide⟩
def datum106 : Datum :=
  ⟨521, 3797, 1867, 2744, prime_3797, exponent_3797, by decide, by decide, by decide⟩
def datum107 : Datum :=
  ⟨522, 3803, 3183, 3239, prime_3803, exponent_3803, by decide, by decide, by decide⟩
def datum108 : Datum :=
  ⟨523, 3823, 3358, 772, prime_3823, exponent_3823, by decide, by decide, by decide⟩
def datum109 : Datum :=
  ⟨524, 3833, 1431, 3419, prime_3833, exponent_3833, by decide, by decide, by decide⟩
def datum110 : Datum :=
  ⟨525, 3847, 3686, 1577, prime_3847, exponent_3847, by decide, by decide, by decide⟩
def datum111 : Datum :=
  ⟨526, 3851, 384, 2567, prime_3851, exponent_3851, by decide, by decide, by decide⟩
def datum112 : Datum :=
  ⟨527, 3863, 85, 2807, prime_3863, exponent_3863, by decide, by decide, by decide⟩
def datum113 : Datum :=
  ⟨528, 3889, 586, 20, prime_3889, exponent_3889, by decide, by decide, by decide⟩
def datum114 : Datum :=
  ⟨529, 3889, 1746, 2783, prime_3889, exponent_3889, by decide, by decide, by decide⟩
def datum115 : Datum :=
  ⟨530, 3889, 2914, 1086, prime_3889, exponent_3889, by decide, by decide, by decide⟩
def datum116 : Datum :=
  ⟨531, 3907, 691, 235, prime_3907, exponent_3907, by decide, by decide, by decide⟩
def datum117 : Datum :=
  ⟨532, 3911, 2184, 2169, prime_3911, exponent_3911, by decide, by decide, by decide⟩
def datum118 : Datum :=
  ⟨533, 3931, 586, 3551, prime_3931, exponent_3931, by decide, by decide, by decide⟩
def datum119 : Datum :=
  ⟨534, 3931, 741, 22, prime_3931, exponent_3931, by decide, by decide, by decide⟩
def datum120 : Datum :=
  ⟨535, 3931, 2220, 358, prime_3931, exponent_3931, by decide, by decide, by decide⟩
def datum121 : Datum :=
  ⟨536, 3943, 597, 2389, prime_3943, exponent_3943, by decide, by decide, by decide⟩
def datum122 : Datum :=
  ⟨537, 3989, 237, 1286, prime_3989, exponent_3989, by decide, by decide, by decide⟩
def datum123 : Datum :=
  ⟨538, 3989, 2685, 3374, prime_3989, exponent_3989, by decide, by decide, by decide⟩
def datum124 : Datum :=
  ⟨539, 3989, 3032, 3318, prime_3989, exponent_3989, by decide, by decide, by decide⟩
def datum125 : Datum :=
  ⟨540, 4003, 3003, 1531, prime_4003, exponent_4003, by decide, by decide, by decide⟩
def datum126 : Datum :=
  ⟨541, 4007, 1722, 1659, prime_4007, exponent_4007, by decide, by decide, by decide⟩
def datum127 : Datum :=
  ⟨542, 4013, 1263, 1223, prime_4013, exponent_4013, by decide, by decide, by decide⟩
def datum128 : Datum :=
  ⟨543, 4019, 2942, 3638, prime_4019, exponent_4019, by decide, by decide, by decide⟩
def datum129 : Datum :=
  ⟨544, 4021, 3058, 169, prime_4021, exponent_4021, by decide, by decide, by decide⟩
def datum130 : Datum :=
  ⟨545, 4027, 403, 2667, prime_4027, exponent_4027, by decide, by decide, by decide⟩
def datum131 : Datum :=
  ⟨546, 4027, 1733, 1434, prime_4027, exponent_4027, by decide, by decide, by decide⟩
def datum132 : Datum :=
  ⟨547, 4027, 1854, 3953, prime_4027, exponent_4027, by decide, by decide, by decide⟩
def datum133 : Datum :=
  ⟨548, 4049, 59, 2818, prime_4049, exponent_4049, by decide, by decide, by decide⟩
def datum134 : Datum :=
  ⟨549, 4057, 1270, 1924, prime_4057, exponent_4057, by decide, by decide, by decide⟩
def datum135 : Datum :=
  ⟨550, 4073, 861, 495, prime_4073, exponent_4073, by decide, by decide, by decide⟩
def datum136 : Datum :=
  ⟨551, 4079, 3687, 3987, prime_4079, exponent_4079, by decide, by decide, by decide⟩
def datum137 : Datum :=
  ⟨552, 4093, 2833, 3491, prime_4093, exponent_4093, by decide, by decide, by decide⟩
def datum138 : Datum :=
  ⟨553, 4099, 3082, 2634, prime_4099, exponent_4099, by decide, by decide, by decide⟩
def datum139 : Datum :=
  ⟨554, 4111, 1459, 447, prime_4111, exponent_4111, by decide, by decide, by decide⟩
def datum140 : Datum :=
  ⟨555, 4127, 3971, 1860, prime_4127, exponent_4127, by decide, by decide, by decide⟩
def datum141 : Datum :=
  ⟨556, 4129, 2295, 2377, prime_4129, exponent_4129, by decide, by decide, by decide⟩
def datum142 : Datum :=
  ⟨557, 4129, 2344, 1144, prime_4129, exponent_4129, by decide, by decide, by decide⟩
def datum143 : Datum :=
  ⟨558, 4129, 3966, 608, prime_4129, exponent_4129, by decide, by decide, by decide⟩
def datum144 : Datum :=
  ⟨559, 4133, 3807, 4112, prime_4133, exponent_4133, by decide, by decide, by decide⟩
def datum145 : Datum :=
  ⟨560, 4139, 3702, 3279, prime_4139, exponent_4139, by decide, by decide, by decide⟩
def datum146 : Datum :=
  ⟨561, 4153, 4055, 1277, prime_4153, exponent_4153, by decide, by decide, by decide⟩
def datum147 : Datum :=
  ⟨562, 4157, 3349, 624, prime_4157, exponent_4157, by decide, by decide, by decide⟩
def datum148 : Datum :=
  ⟨563, 4159, 300, 1490, prime_4159, exponent_4159, by decide, by decide, by decide⟩
def datum149 : Datum :=
  ⟨564, 4159, 851, 3269, prime_4159, exponent_4159, by decide, by decide, by decide⟩
def datum150 : Datum :=
  ⟨565, 4159, 3807, 3559, prime_4159, exponent_4159, by decide, by decide, by decide⟩
def datum151 : Datum :=
  ⟨566, 4201, 3247, 2934, prime_4201, exponent_4201, by decide, by decide, by decide⟩
def datum152 : Datum :=
  ⟨567, 4211, 2450, 4048, prime_4211, exponent_4211, by decide, by decide, by decide⟩
def datum153 : Datum :=
  ⟨568, 4217, 300, 1065, prime_4217, exponent_4217, by decide, by decide, by decide⟩
def datum154 : Datum :=
  ⟨569, 4217, 1219, 408, prime_4217, exponent_4217, by decide, by decide, by decide⟩
def datum155 : Datum :=
  ⟨570, 4217, 2637, 2744, prime_4217, exponent_4217, by decide, by decide, by decide⟩
def datum156 : Datum :=
  ⟨571, 4243, 2834, 1601, prime_4243, exponent_4243, by decide, by decide, by decide⟩
def datum157 : Datum :=
  ⟨572, 4253, 1786, 1956, prime_4253, exponent_4253, by decide, by decide, by decide⟩
def datum158 : Datum :=
  ⟨573, 4259, 178, 27, prime_4259, exponent_4259, by decide, by decide, by decide⟩
def datum159 : Datum :=
  ⟨574, 4271, 1234, 1481, prime_4271, exponent_4271, by decide, by decide, by decide⟩
def datum160 : Datum :=
  ⟨575, 4283, 3767, 3580, prime_4283, exponent_4283, by decide, by decide, by decide⟩
def datum161 : Datum :=
  ⟨576, 4289, 3858, 1165, prime_4289, exponent_4289, by decide, by decide, by decide⟩
def datum162 : Datum :=
  ⟨577, 4297, 1957, 1505, prime_4297, exponent_4297, by decide, by decide, by decide⟩
def datum163 : Datum :=
  ⟨578, 4337, 811, 2724, prime_4337, exponent_4337, by decide, by decide, by decide⟩
def datum164 : Datum :=
  ⟨579, 4337, 1010, 992, prime_4337, exponent_4337, by decide, by decide, by decide⟩
def datum165 : Datum :=
  ⟨580, 4337, 2833, 621, prime_4337, exponent_4337, by decide, by decide, by decide⟩
def datum166 : Datum :=
  ⟨581, 4339, 1166, 2805, prime_4339, exponent_4339, by decide, by decide, by decide⟩
def datum167 : Datum :=
  ⟨582, 4349, 1669, 3261, prime_4349, exponent_4349, by decide, by decide, by decide⟩
def datum168 : Datum :=
  ⟨583, 4357, 3485, 592, prime_4357, exponent_4357, by decide, by decide, by decide⟩
def datum169 : Datum :=
  ⟨584, 4363, 180, 3410, prime_4363, exponent_4363, by decide, by decide, by decide⟩
def datum170 : Datum :=
  ⟨585, 4373, 4024, 3045, prime_4373, exponent_4373, by decide, by decide, by decide⟩
def datum171 : Datum :=
  ⟨586, 4391, 1944, 4334, prime_4391, exponent_4391, by decide, by decide, by decide⟩
def datum172 : Datum :=
  ⟨587, 4397, 691, 2484, prime_4397, exponent_4397, by decide, by decide, by decide⟩
def datum173 : Datum :=
  ⟨588, 4409, 3485, 47, prime_4409, exponent_4409, by decide, by decide, by decide⟩
def datum174 : Datum :=
  ⟨589, 4409, 4218, 2414, prime_4409, exponent_4409, by decide, by decide, by decide⟩
def datum175 : Datum :=
  ⟨590, 4409, 4273, 1948, prime_4409, exponent_4409, by decide, by decide, by decide⟩
def datum176 : Datum :=
  ⟨591, 4441, 2074, 3831, prime_4441, exponent_4441, by decide, by decide, by decide⟩
def datum177 : Datum :=
  ⟨592, 4447, 1885, 1879, prime_4447, exponent_4447, by decide, by decide, by decide⟩
def datum178 : Datum :=
  ⟨593, 4451, 17, 2783, prime_4451, exponent_4451, by decide, by decide, by decide⟩
def datum179 : Datum :=
  ⟨594, 4451, 1421, 1846, prime_4451, exponent_4451, by decide, by decide, by decide⟩
def datum180 : Datum :=
  ⟨595, 4451, 4278, 4273, prime_4451, exponent_4451, by decide, by decide, by decide⟩
def datum181 : Datum :=
  ⟨596, 4457, 292, 3401, prime_4457, exponent_4457, by decide, by decide, by decide⟩
def datum182 : Datum :=
  ⟨597, 4463, 1859, 1624, prime_4463, exponent_4463, by decide, by decide, by decide⟩
def datum183 : Datum :=
  ⟨598, 4493, 681, 3303, prime_4493, exponent_4493, by decide, by decide, by decide⟩
def datum184 : Datum :=
  ⟨599, 4493, 1351, 3957, prime_4493, exponent_4493, by decide, by decide, by decide⟩
def datum185 : Datum :=
  ⟨600, 4493, 3792, 1726, prime_4493, exponent_4493, by decide, by decide, by decide⟩
def datum186 : Datum :=
  ⟨601, 4507, 4361, 3251, prime_4507, exponent_4507, by decide, by decide, by decide⟩
def datum187 : Datum :=
  ⟨602, 4513, 1800, 3660, prime_4513, exponent_4513, by decide, by decide, by decide⟩
def datum188 : Datum :=
  ⟨603, 4513, 3246, 538, prime_4513, exponent_4513, by decide, by decide, by decide⟩
def datum189 : Datum :=
  ⟨604, 4513, 3994, 315, prime_4513, exponent_4513, by decide, by decide, by decide⟩
def datum190 : Datum :=
  ⟨605, 4517, 621, 2862, prime_4517, exponent_4517, by decide, by decide, by decide⟩
def datum191 : Datum :=
  ⟨606, 4517, 634, 3346, prime_4517, exponent_4517, by decide, by decide, by decide⟩
def datum192 : Datum :=
  ⟨607, 4517, 1068, 2826, prime_4517, exponent_4517, by decide, by decide, by decide⟩
def datum193 : Datum :=
  ⟨608, 4519, 3782, 1933, prime_4519, exponent_4519, by decide, by decide, by decide⟩
def datum194 : Datum :=
  ⟨609, 4523, 4186, 3017, prime_4523, exponent_4523, by decide, by decide, by decide⟩
def datum195 : Datum :=
  ⟨610, 4549, 272, 3443, prime_4549, exponent_4549, by decide, by decide, by decide⟩
def datum196 : Datum :=
  ⟨611, 4561, 3196, 214, prime_4561, exponent_4561, by decide, by decide, by decide⟩
def datum197 : Datum :=
  ⟨612, 4567, 806, 1613, prime_4567, exponent_4567, by decide, by decide, by decide⟩
def datum198 : Datum :=
  ⟨613, 4567, 1383, 1781, prime_4567, exponent_4567, by decide, by decide, by decide⟩
def datum199 : Datum :=
  ⟨614, 4567, 2122, 1173, prime_4567, exponent_4567, by decide, by decide, by decide⟩

noncomputable def prime000 : HeightOneSpectrum (𝓞 K28Cubic.K) := datum000.primeIdeal
#print axioms Elkies28.K28R002.prime000

end Elkies28.K28R002
