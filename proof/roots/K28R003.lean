import K28RootDatum
import pratt.K28P000

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28R003
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28RootDatum
open Elkies28.K28GlobalPrime
open Elkies28.K28PrimeThree
theorem prime_4621 : Nat.Prime 4621 := Elkies28.PrattData.prime_4621
theorem prime_4637 : Nat.Prime 4637 := Elkies28.PrattData.prime_4637
theorem prime_4643 : Nat.Prime 4643 := Elkies28.PrattData.prime_4643
theorem prime_4649 : Nat.Prime 4649 := Elkies28.PrattData.prime_4649
theorem prime_4651 : Nat.Prime 4651 := Elkies28.PrattData.prime_4651
theorem prime_4663 : Nat.Prime 4663 := Elkies28.PrattData.prime_4663
theorem prime_4673 : Nat.Prime 4673 := Elkies28.PrattData.prime_4673
theorem prime_4679 : Nat.Prime 4679 := Elkies28.PrattData.prime_4679
theorem prime_4723 : Nat.Prime 4723 := Elkies28.PrattData.prime_4723
theorem prime_4751 : Nat.Prime 4751 := Elkies28.PrattData.prime_4751
theorem prime_4759 : Nat.Prime 4759 := Elkies28.PrattData.prime_4759
theorem prime_4783 : Nat.Prime 4783 := Elkies28.PrattData.prime_4783
theorem prime_4787 : Nat.Prime 4787 := Elkies28.PrattData.prime_4787
theorem prime_4793 : Nat.Prime 4793 := Elkies28.PrattData.prime_4793
theorem prime_4799 : Nat.Prime 4799 := Elkies28.PrattData.prime_4799
theorem prime_4801 : Nat.Prime 4801 := Elkies28.PrattData.prime_4801
theorem prime_4813 : Nat.Prime 4813 := Elkies28.PrattData.prime_4813
theorem prime_4817 : Nat.Prime 4817 := Elkies28.PrattData.prime_4817
theorem prime_4831 : Nat.Prime 4831 := Elkies28.PrattData.prime_4831
theorem prime_4861 : Nat.Prime 4861 := Elkies28.PrattData.prime_4861
theorem prime_4871 : Nat.Prime 4871 := Elkies28.PrattData.prime_4871
theorem prime_4889 : Nat.Prime 4889 := Elkies28.PrattData.prime_4889
theorem prime_4903 : Nat.Prime 4903 := Elkies28.PrattData.prime_4903
theorem prime_4919 : Nat.Prime 4919 := Elkies28.PrattData.prime_4919
theorem prime_4931 : Nat.Prime 4931 := Elkies28.PrattData.prime_4931
theorem prime_4933 : Nat.Prime 4933 := Elkies28.PrattData.prime_4933
theorem prime_4943 : Nat.Prime 4943 := Elkies28.PrattData.prime_4943
theorem prime_4951 : Nat.Prime 4951 := Elkies28.PrattData.prime_4951
theorem prime_4969 : Nat.Prime 4969 := Elkies28.PrattData.prime_4969
theorem prime_4973 : Nat.Prime 4973 := Elkies28.PrattData.prime_4973
theorem prime_4987 : Nat.Prime 4987 := Elkies28.PrattData.prime_4987
theorem prime_4999 : Nat.Prime 4999 := Elkies28.PrattData.prime_4999
theorem prime_5003 : Nat.Prime 5003 := Elkies28.PrattData.prime_5003
theorem prime_5039 : Nat.Prime 5039 := Elkies28.PrattData.prime_5039
theorem prime_5051 : Nat.Prime 5051 := Elkies28.PrattData.prime_5051
theorem prime_5059 : Nat.Prime 5059 := Elkies28.PrattData.prime_5059
theorem prime_5077 : Nat.Prime 5077 := Elkies28.PrattData.prime_5077
theorem prime_5081 : Nat.Prime 5081 := Elkies28.PrattData.prime_5081
theorem prime_5087 : Nat.Prime 5087 := Elkies28.PrattData.prime_5087
theorem prime_5099 : Nat.Prime 5099 := Elkies28.PrattData.prime_5099
theorem prime_5107 : Nat.Prime 5107 := Elkies28.PrattData.prime_5107
theorem prime_5113 : Nat.Prime 5113 := Elkies28.PrattData.prime_5113
theorem prime_5119 : Nat.Prime 5119 := Elkies28.PrattData.prime_5119
theorem prime_5147 : Nat.Prime 5147 := Elkies28.PrattData.prime_5147
theorem prime_5153 : Nat.Prime 5153 := Elkies28.PrattData.prime_5153
theorem prime_5167 : Nat.Prime 5167 := Elkies28.PrattData.prime_5167
theorem prime_5189 : Nat.Prime 5189 := Elkies28.PrattData.prime_5189
theorem prime_5227 : Nat.Prime 5227 := Elkies28.PrattData.prime_5227
theorem prime_5231 : Nat.Prime 5231 := Elkies28.PrattData.prime_5231
theorem prime_5233 : Nat.Prime 5233 := Elkies28.PrattData.prime_5233
theorem prime_5237 : Nat.Prime 5237 := Elkies28.PrattData.prime_5237
theorem prime_5279 : Nat.Prime 5279 := Elkies28.PrattData.prime_5279
theorem prime_5281 : Nat.Prime 5281 := Elkies28.PrattData.prime_5281
theorem prime_5297 : Nat.Prime 5297 := Elkies28.PrattData.prime_5297
theorem prime_5303 : Nat.Prime 5303 := Elkies28.PrattData.prime_5303
theorem prime_5309 : Nat.Prime 5309 := Elkies28.PrattData.prime_5309
theorem prime_5323 : Nat.Prime 5323 := Elkies28.PrattData.prime_5323
theorem prime_5347 : Nat.Prime 5347 := Elkies28.PrattData.prime_5347
theorem prime_5381 : Nat.Prime 5381 := Elkies28.PrattData.prime_5381
theorem prime_5393 : Nat.Prime 5393 := Elkies28.PrattData.prime_5393
theorem prime_5399 : Nat.Prime 5399 := Elkies28.PrattData.prime_5399
theorem prime_5407 : Nat.Prime 5407 := Elkies28.PrattData.prime_5407
theorem prime_5413 : Nat.Prime 5413 := Elkies28.PrattData.prime_5413
theorem prime_5417 : Nat.Prime 5417 := Elkies28.PrattData.prime_5417
theorem prime_5431 : Nat.Prime 5431 := Elkies28.PrattData.prime_5431
theorem prime_5437 : Nat.Prime 5437 := Elkies28.PrattData.prime_5437
theorem prime_5441 : Nat.Prime 5441 := Elkies28.PrattData.prime_5441
theorem prime_5443 : Nat.Prime 5443 := Elkies28.PrattData.prime_5443
theorem prime_5449 : Nat.Prime 5449 := Elkies28.PrattData.prime_5449
theorem prime_5471 : Nat.Prime 5471 := Elkies28.PrattData.prime_5471
theorem prime_5479 : Nat.Prime 5479 := Elkies28.PrattData.prime_5479
theorem prime_5483 : Nat.Prime 5483 := Elkies28.PrattData.prime_5483
theorem prime_5503 : Nat.Prime 5503 := Elkies28.PrattData.prime_5503
theorem prime_5507 : Nat.Prime 5507 := Elkies28.PrattData.prime_5507
theorem prime_5521 : Nat.Prime 5521 := Elkies28.PrattData.prime_5521
theorem prime_5527 : Nat.Prime 5527 := Elkies28.PrattData.prime_5527
theorem prime_5557 : Nat.Prime 5557 := Elkies28.PrattData.prime_5557
theorem prime_5573 : Nat.Prime 5573 := Elkies28.PrattData.prime_5573
theorem prime_5581 : Nat.Prime 5581 := Elkies28.PrattData.prime_5581
theorem prime_5591 : Nat.Prime 5591 := Elkies28.PrattData.prime_5591
theorem prime_5639 : Nat.Prime 5639 := Elkies28.PrattData.prime_5639
theorem prime_5657 : Nat.Prime 5657 := Elkies28.PrattData.prime_5657
theorem prime_5669 : Nat.Prime 5669 := Elkies28.PrattData.prime_5669
theorem prime_5711 : Nat.Prime 5711 := Elkies28.PrattData.prime_5711
theorem prime_5749 : Nat.Prime 5749 := Elkies28.PrattData.prime_5749
theorem prime_5779 : Nat.Prime 5779 := Elkies28.PrattData.prime_5779
theorem prime_5801 : Nat.Prime 5801 := Elkies28.PrattData.prime_5801
theorem prime_5807 : Nat.Prime 5807 := Elkies28.PrattData.prime_5807
theorem prime_5813 : Nat.Prime 5813 := Elkies28.PrattData.prime_5813
theorem prime_5821 : Nat.Prime 5821 := Elkies28.PrattData.prime_5821
theorem prime_5827 : Nat.Prime 5827 := Elkies28.PrattData.prime_5827
theorem prime_5843 : Nat.Prime 5843 := Elkies28.PrattData.prime_5843
theorem prime_5849 : Nat.Prime 5849 := Elkies28.PrattData.prime_5849
theorem prime_5851 : Nat.Prime 5851 := Elkies28.PrattData.prime_5851
theorem prime_5857 : Nat.Prime 5857 := Elkies28.PrattData.prime_5857
theorem prime_5867 : Nat.Prime 5867 := Elkies28.PrattData.prime_5867
theorem prime_5869 : Nat.Prime 5869 := Elkies28.PrattData.prime_5869
theorem prime_5881 : Nat.Prime 5881 := Elkies28.PrattData.prime_5881
theorem prime_5897 : Nat.Prime 5897 := Elkies28.PrattData.prime_5897
theorem prime_5903 : Nat.Prime 5903 := Elkies28.PrattData.prime_5903
theorem prime_5923 : Nat.Prime 5923 := Elkies28.PrattData.prime_5923
theorem prime_5927 : Nat.Prime 5927 := Elkies28.PrattData.prime_5927
theorem prime_5939 : Nat.Prime 5939 := Elkies28.PrattData.prime_5939
theorem prime_5953 : Nat.Prime 5953 := Elkies28.PrattData.prime_5953
theorem prime_5981 : Nat.Prime 5981 := Elkies28.PrattData.prime_5981
theorem prime_6007 : Nat.Prime 6007 := Elkies28.PrattData.prime_6007
theorem prime_6011 : Nat.Prime 6011 := Elkies28.PrattData.prime_6011
theorem prime_6029 : Nat.Prime 6029 := Elkies28.PrattData.prime_6029
theorem prime_6037 : Nat.Prime 6037 := Elkies28.PrattData.prime_6037
theorem prime_6047 : Nat.Prime 6047 := Elkies28.PrattData.prime_6047
theorem prime_6053 : Nat.Prime 6053 := Elkies28.PrattData.prime_6053
theorem prime_6067 : Nat.Prime 6067 := Elkies28.PrattData.prime_6067
theorem prime_6079 : Nat.Prime 6079 := Elkies28.PrattData.prime_6079
theorem prime_6089 : Nat.Prime 6089 := Elkies28.PrattData.prime_6089
theorem prime_6091 : Nat.Prime 6091 := Elkies28.PrattData.prime_6091
theorem prime_6101 : Nat.Prime 6101 := Elkies28.PrattData.prime_6101
theorem prime_6113 : Nat.Prime 6113 := Elkies28.PrattData.prime_6113
theorem prime_6131 : Nat.Prime 6131 := Elkies28.PrattData.prime_6131
theorem prime_6133 : Nat.Prime 6133 := Elkies28.PrattData.prime_6133
theorem prime_6151 : Nat.Prime 6151 := Elkies28.PrattData.prime_6151
theorem prime_6163 : Nat.Prime 6163 := Elkies28.PrattData.prime_6163
theorem prime_6199 : Nat.Prime 6199 := Elkies28.PrattData.prime_6199
theorem prime_6211 : Nat.Prime 6211 := Elkies28.PrattData.prime_6211
theorem prime_6217 : Nat.Prime 6217 := Elkies28.PrattData.prime_6217
theorem prime_6229 : Nat.Prime 6229 := Elkies28.PrattData.prime_6229
theorem prime_6247 : Nat.Prime 6247 := Elkies28.PrattData.prime_6247
theorem prime_6263 : Nat.Prime 6263 := Elkies28.PrattData.prime_6263
theorem prime_6269 : Nat.Prime 6269 := Elkies28.PrattData.prime_6269
theorem prime_6271 : Nat.Prime 6271 := Elkies28.PrattData.prime_6271
theorem prime_6277 : Nat.Prime 6277 := Elkies28.PrattData.prime_6277
theorem prime_6287 : Nat.Prime 6287 := Elkies28.PrattData.prime_6287
theorem prime_6299 : Nat.Prime 6299 := Elkies28.PrattData.prime_6299
theorem prime_6301 : Nat.Prime 6301 := Elkies28.PrattData.prime_6301
theorem exponent_4621 : ¬ 4621 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4621 (by decide)
theorem exponent_4637 : ¬ 4637 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4637 (by decide)
theorem exponent_4643 : ¬ 4643 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4643 (by decide)
theorem exponent_4649 : ¬ 4649 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4649 (by decide)
theorem exponent_4651 : ¬ 4651 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4651 (by decide)
theorem exponent_4663 : ¬ 4663 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4663 (by decide)
theorem exponent_4673 : ¬ 4673 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4673 (by decide)
theorem exponent_4679 : ¬ 4679 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4679 (by decide)
theorem exponent_4723 : ¬ 4723 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4723 (by decide)
theorem exponent_4751 : ¬ 4751 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4751 (by decide)
theorem exponent_4759 : ¬ 4759 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4759 (by decide)
theorem exponent_4783 : ¬ 4783 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4783 (by decide)
theorem exponent_4787 : ¬ 4787 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4787 (by decide)
theorem exponent_4793 : ¬ 4793 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4793 (by decide)
theorem exponent_4799 : ¬ 4799 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4799 (by decide)
theorem exponent_4801 : ¬ 4801 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4801 (by decide)
theorem exponent_4813 : ¬ 4813 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4813 (by decide)
theorem exponent_4817 : ¬ 4817 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4817 (by decide)
theorem exponent_4831 : ¬ 4831 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4831 (by decide)
theorem exponent_4861 : ¬ 4861 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4861 (by decide)
theorem exponent_4871 : ¬ 4871 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4871 (by decide)
theorem exponent_4889 : ¬ 4889 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4889 (by decide)
theorem exponent_4903 : ¬ 4903 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4903 (by decide)
theorem exponent_4919 : ¬ 4919 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4919 (by decide)
theorem exponent_4931 : ¬ 4931 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4931 (by decide)
theorem exponent_4933 : ¬ 4933 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4933 (by decide)
theorem exponent_4943 : ¬ 4943 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4943 (by decide)
theorem exponent_4951 : ¬ 4951 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4951 (by decide)
theorem exponent_4969 : ¬ 4969 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4969 (by decide)
theorem exponent_4973 : ¬ 4973 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4973 (by decide)
theorem exponent_4987 : ¬ 4987 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4987 (by decide)
theorem exponent_4999 : ¬ 4999 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 4999 (by decide)
theorem exponent_5003 : ¬ 5003 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5003 (by decide)
theorem exponent_5039 : ¬ 5039 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5039 (by decide)
theorem exponent_5051 : ¬ 5051 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5051 (by decide)
theorem exponent_5059 : ¬ 5059 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5059 (by decide)
theorem exponent_5077 : ¬ 5077 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5077 (by decide)
theorem exponent_5081 : ¬ 5081 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5081 (by decide)
theorem exponent_5087 : ¬ 5087 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5087 (by decide)
theorem exponent_5099 : ¬ 5099 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5099 (by decide)
theorem exponent_5107 : ¬ 5107 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5107 (by decide)
theorem exponent_5113 : ¬ 5113 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5113 (by decide)
theorem exponent_5119 : ¬ 5119 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5119 (by decide)
theorem exponent_5147 : ¬ 5147 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5147 (by decide)
theorem exponent_5153 : ¬ 5153 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5153 (by decide)
theorem exponent_5167 : ¬ 5167 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5167 (by decide)
theorem exponent_5189 : ¬ 5189 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5189 (by decide)
theorem exponent_5227 : ¬ 5227 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5227 (by decide)
theorem exponent_5231 : ¬ 5231 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5231 (by decide)
theorem exponent_5233 : ¬ 5233 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5233 (by decide)
theorem exponent_5237 : ¬ 5237 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5237 (by decide)
theorem exponent_5279 : ¬ 5279 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5279 (by decide)
theorem exponent_5281 : ¬ 5281 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5281 (by decide)
theorem exponent_5297 : ¬ 5297 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5297 (by decide)
theorem exponent_5303 : ¬ 5303 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5303 (by decide)
theorem exponent_5309 : ¬ 5309 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5309 (by decide)
theorem exponent_5323 : ¬ 5323 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5323 (by decide)
theorem exponent_5347 : ¬ 5347 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5347 (by decide)
theorem exponent_5381 : ¬ 5381 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5381 (by decide)
theorem exponent_5393 : ¬ 5393 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5393 (by decide)
theorem exponent_5399 : ¬ 5399 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5399 (by decide)
theorem exponent_5407 : ¬ 5407 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5407 (by decide)
theorem exponent_5413 : ¬ 5413 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5413 (by decide)
theorem exponent_5417 : ¬ 5417 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5417 (by decide)
theorem exponent_5431 : ¬ 5431 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5431 (by decide)
theorem exponent_5437 : ¬ 5437 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5437 (by decide)
theorem exponent_5441 : ¬ 5441 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5441 (by decide)
theorem exponent_5443 : ¬ 5443 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5443 (by decide)
theorem exponent_5449 : ¬ 5449 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5449 (by decide)
theorem exponent_5471 : ¬ 5471 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5471 (by decide)
theorem exponent_5479 : ¬ 5479 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5479 (by decide)
theorem exponent_5483 : ¬ 5483 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5483 (by decide)
theorem exponent_5503 : ¬ 5503 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5503 (by decide)
theorem exponent_5507 : ¬ 5507 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5507 (by decide)
theorem exponent_5521 : ¬ 5521 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5521 (by decide)
theorem exponent_5527 : ¬ 5527 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5527 (by decide)
theorem exponent_5557 : ¬ 5557 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5557 (by decide)
theorem exponent_5573 : ¬ 5573 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5573 (by decide)
theorem exponent_5581 : ¬ 5581 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5581 (by decide)
theorem exponent_5591 : ¬ 5591 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5591 (by decide)
theorem exponent_5639 : ¬ 5639 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5639 (by decide)
theorem exponent_5657 : ¬ 5657 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5657 (by decide)
theorem exponent_5669 : ¬ 5669 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5669 (by decide)
theorem exponent_5711 : ¬ 5711 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5711 (by decide)
theorem exponent_5749 : ¬ 5749 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5749 (by decide)
theorem exponent_5779 : ¬ 5779 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5779 (by decide)
theorem exponent_5801 : ¬ 5801 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5801 (by decide)
theorem exponent_5807 : ¬ 5807 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5807 (by decide)
theorem exponent_5813 : ¬ 5813 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5813 (by decide)
theorem exponent_5821 : ¬ 5821 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5821 (by decide)
theorem exponent_5827 : ¬ 5827 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5827 (by decide)
theorem exponent_5843 : ¬ 5843 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5843 (by decide)
theorem exponent_5849 : ¬ 5849 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5849 (by decide)
theorem exponent_5851 : ¬ 5851 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5851 (by decide)
theorem exponent_5857 : ¬ 5857 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5857 (by decide)
theorem exponent_5867 : ¬ 5867 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5867 (by decide)
theorem exponent_5869 : ¬ 5869 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5869 (by decide)
theorem exponent_5881 : ¬ 5881 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5881 (by decide)
theorem exponent_5897 : ¬ 5897 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5897 (by decide)
theorem exponent_5903 : ¬ 5903 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5903 (by decide)
theorem exponent_5923 : ¬ 5923 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5923 (by decide)
theorem exponent_5927 : ¬ 5927 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5927 (by decide)
theorem exponent_5939 : ¬ 5939 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5939 (by decide)
theorem exponent_5953 : ¬ 5953 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5953 (by decide)
theorem exponent_5981 : ¬ 5981 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 5981 (by decide)
theorem exponent_6007 : ¬ 6007 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6007 (by decide)
theorem exponent_6011 : ¬ 6011 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6011 (by decide)
theorem exponent_6029 : ¬ 6029 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6029 (by decide)
theorem exponent_6037 : ¬ 6037 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6037 (by decide)
theorem exponent_6047 : ¬ 6047 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6047 (by decide)
theorem exponent_6053 : ¬ 6053 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6053 (by decide)
theorem exponent_6067 : ¬ 6067 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6067 (by decide)
theorem exponent_6079 : ¬ 6079 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6079 (by decide)
theorem exponent_6089 : ¬ 6089 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6089 (by decide)
theorem exponent_6091 : ¬ 6091 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6091 (by decide)
theorem exponent_6101 : ¬ 6101 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6101 (by decide)
theorem exponent_6113 : ¬ 6113 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6113 (by decide)
theorem exponent_6131 : ¬ 6131 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6131 (by decide)
theorem exponent_6133 : ¬ 6133 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6133 (by decide)
theorem exponent_6151 : ¬ 6151 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6151 (by decide)
theorem exponent_6163 : ¬ 6163 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6163 (by decide)
theorem exponent_6199 : ¬ 6199 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6199 (by decide)
theorem exponent_6211 : ¬ 6211 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6211 (by decide)
theorem exponent_6217 : ¬ 6217 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6217 (by decide)
theorem exponent_6229 : ¬ 6229 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6229 (by decide)
theorem exponent_6247 : ¬ 6247 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6247 (by decide)
theorem exponent_6263 : ¬ 6263 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6263 (by decide)
theorem exponent_6269 : ¬ 6269 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6269 (by decide)
theorem exponent_6271 : ¬ 6271 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6271 (by decide)
theorem exponent_6277 : ¬ 6277 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6277 (by decide)
theorem exponent_6287 : ¬ 6287 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6287 (by decide)
theorem exponent_6299 : ¬ 6299 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6299 (by decide)
theorem exponent_6301 : ¬ 6301 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6301 (by decide)
def datum000 : Datum :=
  ⟨615, 4621, 966, 1108, prime_4621, exponent_4621, by decide, by decide, by decide⟩
def datum001 : Datum :=
  ⟨616, 4621, 3487, 1611, prime_4621, exponent_4621, by decide, by decide, by decide⟩
def datum002 : Datum :=
  ⟨617, 4621, 3595, 1902, prime_4621, exponent_4621, by decide, by decide, by decide⟩
def datum003 : Datum :=
  ⟨618, 4637, 457, 1826, prime_4637, exponent_4637, by decide, by decide, by decide⟩
def datum004 : Datum :=
  ⟨619, 4643, 2244, 3206, prime_4643, exponent_4643, by decide, by decide, by decide⟩
def datum005 : Datum :=
  ⟨620, 4649, 2803, 2156, prime_4649, exponent_4649, by decide, by decide, by decide⟩
def datum006 : Datum :=
  ⟨621, 4649, 3144, 894, prime_4649, exponent_4649, by decide, by decide, by decide⟩
def datum007 : Datum :=
  ⟨622, 4649, 3775, 1599, prime_4649, exponent_4649, by decide, by decide, by decide⟩
def datum008 : Datum :=
  ⟨623, 4651, 845, 1638, prime_4651, exponent_4651, by decide, by decide, by decide⟩
def datum009 : Datum :=
  ⟨624, 4663, 4264, 252, prime_4663, exponent_4663, by decide, by decide, by decide⟩
def datum010 : Datum :=
  ⟨625, 4673, 1996, 1813, prime_4673, exponent_4673, by decide, by decide, by decide⟩
def datum011 : Datum :=
  ⟨626, 4679, 3082, 3300, prime_4679, exponent_4679, by decide, by decide, by decide⟩
def datum012 : Datum :=
  ⟨627, 4723, 1476, 969, prime_4723, exponent_4723, by decide, by decide, by decide⟩
def datum013 : Datum :=
  ⟨628, 4723, 3311, 2257, prime_4723, exponent_4723, by decide, by decide, by decide⟩
def datum014 : Datum :=
  ⟨629, 4723, 3607, 1497, prime_4723, exponent_4723, by decide, by decide, by decide⟩
def datum015 : Datum :=
  ⟨630, 4751, 4711, 3163, prime_4751, exponent_4751, by decide, by decide, by decide⟩
def datum016 : Datum :=
  ⟨631, 4759, 4467, 4219, prime_4759, exponent_4759, by decide, by decide, by decide⟩
def datum017 : Datum :=
  ⟨632, 4783, 223, 318, prime_4783, exponent_4783, by decide, by decide, by decide⟩
def datum018 : Datum :=
  ⟨633, 4787, 3630, 2599, prime_4787, exponent_4787, by decide, by decide, by decide⟩
def datum019 : Datum :=
  ⟨634, 4793, 188, 4585, prime_4793, exponent_4793, by decide, by decide, by decide⟩
def datum020 : Datum :=
  ⟨635, 4799, 3686, 2563, prime_4799, exponent_4799, by decide, by decide, by decide⟩
def datum021 : Datum :=
  ⟨636, 4801, 1338, 272, prime_4801, exponent_4801, by decide, by decide, by decide⟩
def datum022 : Datum :=
  ⟨637, 4801, 3237, 654, prime_4801, exponent_4801, by decide, by decide, by decide⟩
def datum023 : Datum :=
  ⟨638, 4801, 4708, 3875, prime_4801, exponent_4801, by decide, by decide, by decide⟩
def datum024 : Datum :=
  ⟨639, 4813, 1121, 4799, prime_4813, exponent_4813, by decide, by decide, by decide⟩
def datum025 : Datum :=
  ⟨640, 4817, 3324, 430, prime_4817, exponent_4817, by decide, by decide, by decide⟩
def datum026 : Datum :=
  ⟨641, 4831, 1545, 1456, prime_4831, exponent_4831, by decide, by decide, by decide⟩
def datum027 : Datum :=
  ⟨642, 4861, 3728, 1451, prime_4861, exponent_4861, by decide, by decide, by decide⟩
def datum028 : Datum :=
  ⟨643, 4871, 4276, 753, prime_4871, exponent_4871, by decide, by decide, by decide⟩
def datum029 : Datum :=
  ⟨644, 4889, 2456, 2407, prime_4889, exponent_4889, by decide, by decide, by decide⟩
def datum030 : Datum :=
  ⟨645, 4903, 113, 2659, prime_4903, exponent_4903, by decide, by decide, by decide⟩
def datum031 : Datum :=
  ⟨646, 4903, 1765, 4178, prime_4903, exponent_4903, by decide, by decide, by decide⟩
def datum032 : Datum :=
  ⟨647, 4903, 1851, 2969, prime_4903, exponent_4903, by decide, by decide, by decide⟩
def datum033 : Datum :=
  ⟨648, 4919, 3070, 2966, prime_4919, exponent_4919, by decide, by decide, by decide⟩
def datum034 : Datum :=
  ⟨649, 4931, 2435, 1736, prime_4931, exponent_4931, by decide, by decide, by decide⟩
def datum035 : Datum :=
  ⟨650, 4933, 2997, 4294, prime_4933, exponent_4933, by decide, by decide, by decide⟩
def datum036 : Datum :=
  ⟨651, 4943, 2961, 1688, prime_4943, exponent_4943, by decide, by decide, by decide⟩
def datum037 : Datum :=
  ⟨652, 4951, 1536, 2369, prime_4951, exponent_4951, by decide, by decide, by decide⟩
def datum038 : Datum :=
  ⟨653, 4969, 2262, 4744, prime_4969, exponent_4969, by decide, by decide, by decide⟩
def datum039 : Datum :=
  ⟨654, 4969, 3041, 4459, prime_4969, exponent_4969, by decide, by decide, by decide⟩
def datum040 : Datum :=
  ⟨655, 4969, 4607, 735, prime_4969, exponent_4969, by decide, by decide, by decide⟩
def datum041 : Datum :=
  ⟨656, 4973, 2114, 2792, prime_4973, exponent_4973, by decide, by decide, by decide⟩
def datum042 : Datum :=
  ⟨657, 4987, 4429, 4731, prime_4987, exponent_4987, by decide, by decide, by decide⟩
def datum043 : Datum :=
  ⟨658, 4999, 3146, 3321, prime_4999, exponent_4999, by decide, by decide, by decide⟩
def datum044 : Datum :=
  ⟨659, 5003, 250, 2544, prime_5003, exponent_5003, by decide, by decide, by decide⟩
def datum045 : Datum :=
  ⟨660, 5039, 455, 4974, prime_5039, exponent_5039, by decide, by decide, by decide⟩
def datum046 : Datum :=
  ⟨661, 5039, 478, 2153, prime_5039, exponent_5039, by decide, by decide, by decide⟩
def datum047 : Datum :=
  ⟨662, 5039, 2172, 2951, prime_5039, exponent_5039, by decide, by decide, by decide⟩
def datum048 : Datum :=
  ⟨663, 5051, 3610, 684, prime_5051, exponent_5051, by decide, by decide, by decide⟩
def datum049 : Datum :=
  ⟨664, 5059, 4209, 48, prime_5059, exponent_5059, by decide, by decide, by decide⟩
def datum050 : Datum :=
  ⟨665, 5077, 2963, 4277, prime_5077, exponent_5077, by decide, by decide, by decide⟩
def datum051 : Datum :=
  ⟨666, 5081, 1694, 752, prime_5081, exponent_5081, by decide, by decide, by decide⟩
def datum052 : Datum :=
  ⟨667, 5087, 4141, 3854, prime_5087, exponent_5087, by decide, by decide, by decide⟩
def datum053 : Datum :=
  ⟨668, 5099, 334, 538, prime_5099, exponent_5099, by decide, by decide, by decide⟩
def datum054 : Datum :=
  ⟨669, 5107, 1767, 3205, prime_5107, exponent_5107, by decide, by decide, by decide⟩
def datum055 : Datum :=
  ⟨670, 5113, 28, 1751, prime_5113, exponent_5113, by decide, by decide, by decide⟩
def datum056 : Datum :=
  ⟨671, 5113, 79, 4197, prime_5113, exponent_5113, by decide, by decide, by decide⟩
def datum057 : Datum :=
  ⟨672, 5113, 4368, 4278, prime_5113, exponent_5113, by decide, by decide, by decide⟩
def datum058 : Datum :=
  ⟨673, 5119, 4631, 229, prime_5119, exponent_5119, by decide, by decide, by decide⟩
def datum059 : Datum :=
  ⟨674, 5147, 4924, 2108, prime_5147, exponent_5147, by decide, by decide, by decide⟩
def datum060 : Datum :=
  ⟨675, 5153, 1238, 2345, prime_5153, exponent_5153, by decide, by decide, by decide⟩
def datum061 : Datum :=
  ⟨676, 5167, 2336, 1003, prime_5167, exponent_5167, by decide, by decide, by decide⟩
def datum062 : Datum :=
  ⟨677, 5189, 4794, 4423, prime_5189, exponent_5189, by decide, by decide, by decide⟩
def datum063 : Datum :=
  ⟨678, 5227, 3295, 982, prime_5227, exponent_5227, by decide, by decide, by decide⟩
def datum064 : Datum :=
  ⟨679, 5227, 4459, 2629, prime_5227, exponent_5227, by decide, by decide, by decide⟩
def datum065 : Datum :=
  ⟨680, 5227, 4619, 1616, prime_5227, exponent_5227, by decide, by decide, by decide⟩
def datum066 : Datum :=
  ⟨681, 5231, 4180, 1230, prime_5231, exponent_5231, by decide, by decide, by decide⟩
def datum067 : Datum :=
  ⟨682, 5233, 4449, 1847, prime_5233, exponent_5233, by decide, by decide, by decide⟩
def datum068 : Datum :=
  ⟨683, 5237, 2077, 4411, prime_5237, exponent_5237, by decide, by decide, by decide⟩
def datum069 : Datum :=
  ⟨684, 5279, 1501, 3935, prime_5279, exponent_5279, by decide, by decide, by decide⟩
def datum070 : Datum :=
  ⟨685, 5281, 2782, 412, prime_5281, exponent_5281, by decide, by decide, by decide⟩
def datum071 : Datum :=
  ⟨686, 5297, 3125, 339, prime_5297, exponent_5297, by decide, by decide, by decide⟩
def datum072 : Datum :=
  ⟨687, 5303, 2636, 1493, prime_5303, exponent_5303, by decide, by decide, by decide⟩
def datum073 : Datum :=
  ⟨688, 5309, 820, 5225, prime_5309, exponent_5309, by decide, by decide, by decide⟩
def datum074 : Datum :=
  ⟨689, 5309, 2556, 4827, prime_5309, exponent_5309, by decide, by decide, by decide⟩
def datum075 : Datum :=
  ⟨690, 5309, 3694, 566, prime_5309, exponent_5309, by decide, by decide, by decide⟩
def datum076 : Datum :=
  ⟨691, 5323, 2056, 4864, prime_5323, exponent_5323, by decide, by decide, by decide⟩
def datum077 : Datum :=
  ⟨692, 5323, 3680, 1111, prime_5323, exponent_5323, by decide, by decide, by decide⟩
def datum078 : Datum :=
  ⟨693, 5323, 3972, 4671, prime_5323, exponent_5323, by decide, by decide, by decide⟩
def datum079 : Datum :=
  ⟨694, 5347, 3425, 113, prime_5347, exponent_5347, by decide, by decide, by decide⟩
def datum080 : Datum :=
  ⟨695, 5381, 179, 904, prime_5381, exponent_5381, by decide, by decide, by decide⟩
def datum081 : Datum :=
  ⟨696, 5393, 4535, 3103, prime_5393, exponent_5393, by decide, by decide, by decide⟩
def datum082 : Datum :=
  ⟨697, 5399, 2849, 5223, prime_5399, exponent_5399, by decide, by decide, by decide⟩
def datum083 : Datum :=
  ⟨698, 5407, 2471, 1872, prime_5407, exponent_5407, by decide, by decide, by decide⟩
def datum084 : Datum :=
  ⟨699, 5413, 222, 4240, prime_5413, exponent_5413, by decide, by decide, by decide⟩
def datum085 : Datum :=
  ⟨700, 5413, 2791, 2594, prime_5413, exponent_5413, by decide, by decide, by decide⟩
def datum086 : Datum :=
  ⟨701, 5413, 4141, 3992, prime_5413, exponent_5413, by decide, by decide, by decide⟩
def datum087 : Datum :=
  ⟨702, 5417, 676, 2947, prime_5417, exponent_5417, by decide, by decide, by decide⟩
def datum088 : Datum :=
  ⟨703, 5431, 3079, 4686, prime_5431, exponent_5431, by decide, by decide, by decide⟩
def datum089 : Datum :=
  ⟨704, 5437, 661, 1602, prime_5437, exponent_5437, by decide, by decide, by decide⟩
def datum090 : Datum :=
  ⟨705, 5437, 2246, 483, prime_5437, exponent_5437, by decide, by decide, by decide⟩
def datum091 : Datum :=
  ⟨706, 5437, 3799, 3352, prime_5437, exponent_5437, by decide, by decide, by decide⟩
def datum092 : Datum :=
  ⟨707, 5441, 595, 5222, prime_5441, exponent_5441, by decide, by decide, by decide⟩
def datum093 : Datum :=
  ⟨708, 5443, 5120, 1953, prime_5443, exponent_5443, by decide, by decide, by decide⟩
def datum094 : Datum :=
  ⟨709, 5449, 961, 2228, prime_5449, exponent_5449, by decide, by decide, by decide⟩
def datum095 : Datum :=
  ⟨710, 5471, 998, 2982, prime_5471, exponent_5471, by decide, by decide, by decide⟩
def datum096 : Datum :=
  ⟨711, 5479, 1263, 576, prime_5479, exponent_5479, by decide, by decide, by decide⟩
def datum097 : Datum :=
  ⟨712, 5479, 1364, 730, prime_5479, exponent_5479, by decide, by decide, by decide⟩
def datum098 : Datum :=
  ⟨713, 5479, 2448, 4173, prime_5479, exponent_5479, by decide, by decide, by decide⟩
def datum099 : Datum :=
  ⟨714, 5483, 1576, 3686, prime_5483, exponent_5483, by decide, by decide, by decide⟩
def datum100 : Datum :=
  ⟨715, 5503, 1965, 63, prime_5503, exponent_5503, by decide, by decide, by decide⟩
def datum101 : Datum :=
  ⟨716, 5507, 2789, 942, prime_5507, exponent_5507, by decide, by decide, by decide⟩
def datum102 : Datum :=
  ⟨717, 5521, 1306, 2779, prime_5521, exponent_5521, by decide, by decide, by decide⟩
def datum103 : Datum :=
  ⟨718, 5527, 1584, 1739, prime_5527, exponent_5527, by decide, by decide, by decide⟩
def datum104 : Datum :=
  ⟨719, 5527, 3986, 2021, prime_5527, exponent_5527, by decide, by decide, by decide⟩
def datum105 : Datum :=
  ⟨720, 5527, 4488, 1767, prime_5527, exponent_5527, by decide, by decide, by decide⟩
def datum106 : Datum :=
  ⟨721, 5557, 2445, 5257, prime_5557, exponent_5557, by decide, by decide, by decide⟩
def datum107 : Datum :=
  ⟨722, 5573, 2612, 403, prime_5573, exponent_5573, by decide, by decide, by decide⟩
def datum108 : Datum :=
  ⟨723, 5581, 2870, 412, prime_5581, exponent_5581, by decide, by decide, by decide⟩
def datum109 : Datum :=
  ⟨724, 5591, 651, 4168, prime_5591, exponent_5591, by decide, by decide, by decide⟩
def datum110 : Datum :=
  ⟨725, 5591, 1657, 2568, prime_5591, exponent_5591, by decide, by decide, by decide⟩
def datum111 : Datum :=
  ⟨726, 5591, 3090, 4446, prime_5591, exponent_5591, by decide, by decide, by decide⟩
def datum112 : Datum :=
  ⟨727, 5639, 1625, 857, prime_5639, exponent_5639, by decide, by decide, by decide⟩
def datum113 : Datum :=
  ⟨728, 5639, 2150, 511, prime_5639, exponent_5639, by decide, by decide, by decide⟩
def datum114 : Datum :=
  ⟨729, 5639, 4887, 4271, prime_5639, exponent_5639, by decide, by decide, by decide⟩
def datum115 : Datum :=
  ⟨730, 5657, 2998, 2778, prime_5657, exponent_5657, by decide, by decide, by decide⟩
def datum116 : Datum :=
  ⟨731, 5657, 4372, 3648, prime_5657, exponent_5657, by decide, by decide, by decide⟩
def datum117 : Datum :=
  ⟨732, 5657, 5355, 4888, prime_5657, exponent_5657, by decide, by decide, by decide⟩
def datum118 : Datum :=
  ⟨733, 5669, 4566, 5478, prime_5669, exponent_5669, by decide, by decide, by decide⟩
def datum119 : Datum :=
  ⟨734, 5711, 3982, 372, prime_5711, exponent_5711, by decide, by decide, by decide⟩
def datum120 : Datum :=
  ⟨735, 5749, 2708, 4034, prime_5749, exponent_5749, by decide, by decide, by decide⟩
def datum121 : Datum :=
  ⟨736, 5779, 4932, 5195, prime_5779, exponent_5779, by decide, by decide, by decide⟩
def datum122 : Datum :=
  ⟨737, 5801, 4943, 2998, prime_5801, exponent_5801, by decide, by decide, by decide⟩
def datum123 : Datum :=
  ⟨738, 5807, 5454, 5390, prime_5807, exponent_5807, by decide, by decide, by decide⟩
def datum124 : Datum :=
  ⟨739, 5813, 1464, 1068, prime_5813, exponent_5813, by decide, by decide, by decide⟩
def datum125 : Datum :=
  ⟨740, 5821, 3721, 5046, prime_5821, exponent_5821, by decide, by decide, by decide⟩
def datum126 : Datum :=
  ⟨741, 5821, 4446, 926, prime_5821, exponent_5821, by decide, by decide, by decide⟩
def datum127 : Datum :=
  ⟨742, 5821, 4798, 5670, prime_5821, exponent_5821, by decide, by decide, by decide⟩
def datum128 : Datum :=
  ⟨743, 5827, 2741, 447, prime_5827, exponent_5827, by decide, by decide, by decide⟩
def datum129 : Datum :=
  ⟨744, 5827, 4552, 230, prime_5827, exponent_5827, by decide, by decide, by decide⟩
def datum130 : Datum :=
  ⟨745, 5827, 4925, 5150, prime_5827, exponent_5827, by decide, by decide, by decide⟩
def datum131 : Datum :=
  ⟨746, 5843, 2458, 5243, prime_5843, exponent_5843, by decide, by decide, by decide⟩
def datum132 : Datum :=
  ⟨747, 5849, 3178, 902, prime_5849, exponent_5849, by decide, by decide, by decide⟩
def datum133 : Datum :=
  ⟨748, 5851, 273, 1905, prime_5851, exponent_5851, by decide, by decide, by decide⟩
def datum134 : Datum :=
  ⟨749, 5851, 3246, 5501, prime_5851, exponent_5851, by decide, by decide, by decide⟩
def datum135 : Datum :=
  ⟨750, 5851, 5652, 4296, prime_5851, exponent_5851, by decide, by decide, by decide⟩
def datum136 : Datum :=
  ⟨751, 5857, 1583, 591, prime_5857, exponent_5857, by decide, by decide, by decide⟩
def datum137 : Datum :=
  ⟨752, 5857, 3707, 2005, prime_5857, exponent_5857, by decide, by decide, by decide⟩
def datum138 : Datum :=
  ⟨753, 5857, 4467, 3261, prime_5857, exponent_5857, by decide, by decide, by decide⟩
def datum139 : Datum :=
  ⟨754, 5867, 815, 1226, prime_5867, exponent_5867, by decide, by decide, by decide⟩
def datum140 : Datum :=
  ⟨755, 5867, 2832, 4942, prime_5867, exponent_5867, by decide, by decide, by decide⟩
def datum141 : Datum :=
  ⟨756, 5867, 3417, 5566, prime_5867, exponent_5867, by decide, by decide, by decide⟩
def datum142 : Datum :=
  ⟨757, 5869, 761, 5511, prime_5869, exponent_5869, by decide, by decide, by decide⟩
def datum143 : Datum :=
  ⟨758, 5881, 2319, 3219, prime_5881, exponent_5881, by decide, by decide, by decide⟩
def datum144 : Datum :=
  ⟨759, 5897, 3531, 4915, prime_5897, exponent_5897, by decide, by decide, by decide⟩
def datum145 : Datum :=
  ⟨760, 5903, 5854, 5258, prime_5903, exponent_5903, by decide, by decide, by decide⟩
def datum146 : Datum :=
  ⟨761, 5923, 1303, 2819, prime_5923, exponent_5923, by decide, by decide, by decide⟩
def datum147 : Datum :=
  ⟨762, 5923, 4374, 1434, prime_5923, exponent_5923, by decide, by decide, by decide⟩
def datum148 : Datum :=
  ⟨763, 5923, 5912, 1670, prime_5923, exponent_5923, by decide, by decide, by decide⟩
def datum149 : Datum :=
  ⟨764, 5927, 159, 1198, prime_5927, exponent_5927, by decide, by decide, by decide⟩
def datum150 : Datum :=
  ⟨765, 5927, 354, 4416, prime_5927, exponent_5927, by decide, by decide, by decide⟩
def datum151 : Datum :=
  ⟨766, 5927, 3964, 313, prime_5927, exponent_5927, by decide, by decide, by decide⟩
def datum152 : Datum :=
  ⟨767, 5939, 4609, 107, prime_5939, exponent_5939, by decide, by decide, by decide⟩
def datum153 : Datum :=
  ⟨768, 5953, 963, 2506, prime_5953, exponent_5953, by decide, by decide, by decide⟩
def datum154 : Datum :=
  ⟨769, 5953, 3066, 4082, prime_5953, exponent_5953, by decide, by decide, by decide⟩
def datum155 : Datum :=
  ⟨770, 5953, 5365, 5318, prime_5953, exponent_5953, by decide, by decide, by decide⟩
def datum156 : Datum :=
  ⟨771, 5981, 698, 4684, prime_5981, exponent_5981, by decide, by decide, by decide⟩
def datum157 : Datum :=
  ⟨772, 6007, 1519, 1000, prime_6007, exponent_6007, by decide, by decide, by decide⟩
def datum158 : Datum :=
  ⟨773, 6007, 3294, 1407, prime_6007, exponent_6007, by decide, by decide, by decide⟩
def datum159 : Datum :=
  ⟨774, 6007, 4342, 3600, prime_6007, exponent_6007, by decide, by decide, by decide⟩
def datum160 : Datum :=
  ⟨775, 6011, 4663, 1579, prime_6011, exponent_6011, by decide, by decide, by decide⟩
def datum161 : Datum :=
  ⟨776, 6029, 4913, 548, prime_6029, exponent_6029, by decide, by decide, by decide⟩
def datum162 : Datum :=
  ⟨777, 6037, 377, 1918, prime_6037, exponent_6037, by decide, by decide, by decide⟩
def datum163 : Datum :=
  ⟨778, 6047, 634, 2, prime_6047, exponent_6047, by decide, by decide, by decide⟩
def datum164 : Datum :=
  ⟨779, 6053, 4410, 5753, prime_6053, exponent_6053, by decide, by decide, by decide⟩
def datum165 : Datum :=
  ⟨780, 6053, 5193, 2326, prime_6053, exponent_6053, by decide, by decide, by decide⟩
def datum166 : Datum :=
  ⟨781, 6053, 5200, 4027, prime_6053, exponent_6053, by decide, by decide, by decide⟩
def datum167 : Datum :=
  ⟨782, 6067, 1315, 1138, prime_6067, exponent_6067, by decide, by decide, by decide⟩
def datum168 : Datum :=
  ⟨783, 6079, 774, 4620, prime_6079, exponent_6079, by decide, by decide, by decide⟩
def datum169 : Datum :=
  ⟨784, 6089, 2603, 4553, prime_6089, exponent_6089, by decide, by decide, by decide⟩
def datum170 : Datum :=
  ⟨785, 6091, 866, 5862, prime_6091, exponent_6091, by decide, by decide, by decide⟩
def datum171 : Datum :=
  ⟨786, 6101, 5676, 3269, prime_6101, exponent_6101, by decide, by decide, by decide⟩
def datum172 : Datum :=
  ⟨787, 6113, 3335, 4711, prime_6113, exponent_6113, by decide, by decide, by decide⟩
def datum173 : Datum :=
  ⟨788, 6113, 3451, 5292, prime_6113, exponent_6113, by decide, by decide, by decide⟩
def datum174 : Datum :=
  ⟨789, 6113, 4669, 2223, prime_6113, exponent_6113, by decide, by decide, by decide⟩
def datum175 : Datum :=
  ⟨790, 6131, 2474, 1798, prime_6131, exponent_6131, by decide, by decide, by decide⟩
def datum176 : Datum :=
  ⟨791, 6133, 2981, 485, prime_6133, exponent_6133, by decide, by decide, by decide⟩
def datum177 : Datum :=
  ⟨792, 6151, 5752, 3497, prime_6151, exponent_6151, by decide, by decide, by decide⟩
def datum178 : Datum :=
  ⟨793, 6163, 520, 1622, prime_6163, exponent_6163, by decide, by decide, by decide⟩
def datum179 : Datum :=
  ⟨794, 6163, 1405, 1683, prime_6163, exponent_6163, by decide, by decide, by decide⟩
def datum180 : Datum :=
  ⟨795, 6163, 5722, 2858, prime_6163, exponent_6163, by decide, by decide, by decide⟩
def datum181 : Datum :=
  ⟨796, 6199, 3654, 2747, prime_6199, exponent_6199, by decide, by decide, by decide⟩
def datum182 : Datum :=
  ⟨797, 6211, 2311, 3616, prime_6211, exponent_6211, by decide, by decide, by decide⟩
def datum183 : Datum :=
  ⟨798, 6211, 2435, 346, prime_6211, exponent_6211, by decide, by decide, by decide⟩
def datum184 : Datum :=
  ⟨799, 6211, 4342, 2249, prime_6211, exponent_6211, by decide, by decide, by decide⟩
def datum185 : Datum :=
  ⟨800, 6217, 3417, 433, prime_6217, exponent_6217, by decide, by decide, by decide⟩
def datum186 : Datum :=
  ⟨801, 6229, 1601, 5672, prime_6229, exponent_6229, by decide, by decide, by decide⟩
def datum187 : Datum :=
  ⟨802, 6229, 4563, 2547, prime_6229, exponent_6229, by decide, by decide, by decide⟩
def datum188 : Datum :=
  ⟨803, 6229, 6001, 4239, prime_6229, exponent_6229, by decide, by decide, by decide⟩
def datum189 : Datum :=
  ⟨804, 6247, 2748, 840, prime_6247, exponent_6247, by decide, by decide, by decide⟩
def datum190 : Datum :=
  ⟨805, 6263, 2780, 2457, prime_6263, exponent_6263, by decide, by decide, by decide⟩
def datum191 : Datum :=
  ⟨806, 6269, 3619, 5372, prime_6269, exponent_6269, by decide, by decide, by decide⟩
def datum192 : Datum :=
  ⟨807, 6271, 5474, 317, prime_6271, exponent_6271, by decide, by decide, by decide⟩
def datum193 : Datum :=
  ⟨808, 6277, 1337, 5085, prime_6277, exponent_6277, by decide, by decide, by decide⟩
def datum194 : Datum :=
  ⟨809, 6287, 263, 708, prime_6287, exponent_6287, by decide, by decide, by decide⟩
def datum195 : Datum :=
  ⟨810, 6299, 1239, 4779, prime_6299, exponent_6299, by decide, by decide, by decide⟩
def datum196 : Datum :=
  ⟨811, 6299, 1918, 2535, prime_6299, exponent_6299, by decide, by decide, by decide⟩
def datum197 : Datum :=
  ⟨812, 6299, 5075, 5284, prime_6299, exponent_6299, by decide, by decide, by decide⟩
def datum198 : Datum :=
  ⟨813, 6301, 2194, 2761, prime_6301, exponent_6301, by decide, by decide, by decide⟩
def datum199 : Datum :=
  ⟨814, 6301, 4204, 2575, prime_6301, exponent_6301, by decide, by decide, by decide⟩

noncomputable def prime000 : HeightOneSpectrum (𝓞 K28Cubic.K) := datum000.primeIdeal
#print axioms Elkies28.K28R003.prime000

end Elkies28.K28R003
