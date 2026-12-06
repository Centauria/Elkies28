import K28RootDatum
import pratt.K28P000

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28R000
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28RootDatum
open Elkies28.K28GlobalPrime
open Elkies28.K28PrimeThree
theorem prime_29 : Nat.Prime 29 := Elkies28.PrattData.prime_29
theorem prime_31 : Nat.Prime 31 := Elkies28.PrattData.prime_31
theorem prime_41 : Nat.Prime 41 := Elkies28.PrattData.prime_41
theorem prime_43 : Nat.Prime 43 := Elkies28.PrattData.prime_43
theorem prime_47 : Nat.Prime 47 := Elkies28.PrattData.prime_47
theorem prime_59 : Nat.Prime 59 := Elkies28.PrattData.prime_59
theorem prime_67 : Nat.Prime 67 := Elkies28.PrattData.prime_67
theorem prime_71 : Nat.Prime 71 := Elkies28.PrattData.prime_71
theorem prime_83 : Nat.Prime 83 := Elkies28.PrattData.prime_83
theorem prime_89 : Nat.Prime 89 := Elkies28.PrattData.prime_89
theorem prime_101 : Nat.Prime 101 := Elkies28.PrattData.prime_101
theorem prime_103 : Nat.Prime 103 := Elkies28.PrattData.prime_103
theorem prime_107 : Nat.Prime 107 := Elkies28.PrattData.prime_107
theorem prime_109 : Nat.Prime 109 := Elkies28.PrattData.prime_109
theorem prime_131 : Nat.Prime 131 := Elkies28.PrattData.prime_131
theorem prime_137 : Nat.Prime 137 := Elkies28.PrattData.prime_137
theorem prime_139 : Nat.Prime 139 := Elkies28.PrattData.prime_139
theorem prime_157 : Nat.Prime 157 := Elkies28.PrattData.prime_157
theorem prime_163 : Nat.Prime 163 := Elkies28.PrattData.prime_163
theorem prime_173 : Nat.Prime 173 := Elkies28.PrattData.prime_173
theorem prime_181 : Nat.Prime 181 := Elkies28.PrattData.prime_181
theorem prime_193 : Nat.Prime 193 := Elkies28.PrattData.prime_193
theorem prime_197 : Nat.Prime 197 := Elkies28.PrattData.prime_197
theorem prime_211 : Nat.Prime 211 := Elkies28.PrattData.prime_211
theorem prime_227 : Nat.Prime 227 := Elkies28.PrattData.prime_227
theorem prime_229 : Nat.Prime 229 := Elkies28.PrattData.prime_229
theorem prime_239 : Nat.Prime 239 := Elkies28.PrattData.prime_239
theorem prime_251 : Nat.Prime 251 := Elkies28.PrattData.prime_251
theorem prime_257 : Nat.Prime 257 := Elkies28.PrattData.prime_257
theorem prime_263 : Nat.Prime 263 := Elkies28.PrattData.prime_263
theorem prime_269 : Nat.Prime 269 := Elkies28.PrattData.prime_269
theorem prime_271 : Nat.Prime 271 := Elkies28.PrattData.prime_271
theorem prime_281 : Nat.Prime 281 := Elkies28.PrattData.prime_281
theorem prime_283 : Nat.Prime 283 := Elkies28.PrattData.prime_283
theorem prime_307 : Nat.Prime 307 := Elkies28.PrattData.prime_307
theorem prime_311 : Nat.Prime 311 := Elkies28.PrattData.prime_311
theorem prime_317 : Nat.Prime 317 := Elkies28.PrattData.prime_317
theorem prime_331 : Nat.Prime 331 := Elkies28.PrattData.prime_331
theorem prime_337 : Nat.Prime 337 := Elkies28.PrattData.prime_337
theorem prime_347 : Nat.Prime 347 := Elkies28.PrattData.prime_347
theorem prime_353 : Nat.Prime 353 := Elkies28.PrattData.prime_353
theorem prime_359 : Nat.Prime 359 := Elkies28.PrattData.prime_359
theorem prime_373 : Nat.Prime 373 := Elkies28.PrattData.prime_373
theorem prime_379 : Nat.Prime 379 := Elkies28.PrattData.prime_379
theorem prime_383 : Nat.Prime 383 := Elkies28.PrattData.prime_383
theorem prime_397 : Nat.Prime 397 := Elkies28.PrattData.prime_397
theorem prime_409 : Nat.Prime 409 := Elkies28.PrattData.prime_409
theorem prime_421 : Nat.Prime 421 := Elkies28.PrattData.prime_421
theorem prime_431 : Nat.Prime 431 := Elkies28.PrattData.prime_431
theorem prime_433 : Nat.Prime 433 := Elkies28.PrattData.prime_433
theorem prime_439 : Nat.Prime 439 := Elkies28.PrattData.prime_439
theorem prime_457 : Nat.Prime 457 := Elkies28.PrattData.prime_457
theorem prime_461 : Nat.Prime 461 := Elkies28.PrattData.prime_461
theorem prime_467 : Nat.Prime 467 := Elkies28.PrattData.prime_467
theorem prime_479 : Nat.Prime 479 := Elkies28.PrattData.prime_479
theorem prime_491 : Nat.Prime 491 := Elkies28.PrattData.prime_491
theorem prime_499 : Nat.Prime 499 := Elkies28.PrattData.prime_499
theorem prime_503 : Nat.Prime 503 := Elkies28.PrattData.prime_503
theorem prime_509 : Nat.Prime 509 := Elkies28.PrattData.prime_509
theorem prime_541 : Nat.Prime 541 := Elkies28.PrattData.prime_541
theorem prime_547 : Nat.Prime 547 := Elkies28.PrattData.prime_547
theorem prime_557 : Nat.Prime 557 := Elkies28.PrattData.prime_557
theorem prime_563 : Nat.Prime 563 := Elkies28.PrattData.prime_563
theorem prime_569 : Nat.Prime 569 := Elkies28.PrattData.prime_569
theorem prime_577 : Nat.Prime 577 := Elkies28.PrattData.prime_577
theorem prime_593 : Nat.Prime 593 := Elkies28.PrattData.prime_593
theorem prime_599 : Nat.Prime 599 := Elkies28.PrattData.prime_599
theorem prime_601 : Nat.Prime 601 := Elkies28.PrattData.prime_601
theorem prime_607 : Nat.Prime 607 := Elkies28.PrattData.prime_607
theorem prime_613 : Nat.Prime 613 := Elkies28.PrattData.prime_613
theorem prime_619 : Nat.Prime 619 := Elkies28.PrattData.prime_619
theorem prime_641 : Nat.Prime 641 := Elkies28.PrattData.prime_641
theorem prime_643 : Nat.Prime 643 := Elkies28.PrattData.prime_643
theorem prime_647 : Nat.Prime 647 := Elkies28.PrattData.prime_647
theorem prime_659 : Nat.Prime 659 := Elkies28.PrattData.prime_659
theorem prime_677 : Nat.Prime 677 := Elkies28.PrattData.prime_677
theorem prime_683 : Nat.Prime 683 := Elkies28.PrattData.prime_683
theorem prime_709 : Nat.Prime 709 := Elkies28.PrattData.prime_709
theorem prime_727 : Nat.Prime 727 := Elkies28.PrattData.prime_727
theorem prime_733 : Nat.Prime 733 := Elkies28.PrattData.prime_733
theorem prime_739 : Nat.Prime 739 := Elkies28.PrattData.prime_739
theorem prime_743 : Nat.Prime 743 := Elkies28.PrattData.prime_743
theorem prime_751 : Nat.Prime 751 := Elkies28.PrattData.prime_751
theorem prime_757 : Nat.Prime 757 := Elkies28.PrattData.prime_757
theorem prime_761 : Nat.Prime 761 := Elkies28.PrattData.prime_761
theorem prime_769 : Nat.Prime 769 := Elkies28.PrattData.prime_769
theorem prime_773 : Nat.Prime 773 := Elkies28.PrattData.prime_773
theorem prime_787 : Nat.Prime 787 := Elkies28.PrattData.prime_787
theorem prime_797 : Nat.Prime 797 := Elkies28.PrattData.prime_797
theorem prime_809 : Nat.Prime 809 := Elkies28.PrattData.prime_809
theorem prime_821 : Nat.Prime 821 := Elkies28.PrattData.prime_821
theorem prime_823 : Nat.Prime 823 := Elkies28.PrattData.prime_823
theorem prime_827 : Nat.Prime 827 := Elkies28.PrattData.prime_827
theorem prime_829 : Nat.Prime 829 := Elkies28.PrattData.prime_829
theorem prime_839 : Nat.Prime 839 := Elkies28.PrattData.prime_839
theorem prime_857 : Nat.Prime 857 := Elkies28.PrattData.prime_857
theorem prime_863 : Nat.Prime 863 := Elkies28.PrattData.prime_863
theorem prime_877 : Nat.Prime 877 := Elkies28.PrattData.prime_877
theorem prime_887 : Nat.Prime 887 := Elkies28.PrattData.prime_887
theorem prime_907 : Nat.Prime 907 := Elkies28.PrattData.prime_907
theorem prime_919 : Nat.Prime 919 := Elkies28.PrattData.prime_919
theorem prime_929 : Nat.Prime 929 := Elkies28.PrattData.prime_929
theorem prime_937 : Nat.Prime 937 := Elkies28.PrattData.prime_937
theorem prime_947 : Nat.Prime 947 := Elkies28.PrattData.prime_947
theorem prime_953 : Nat.Prime 953 := Elkies28.PrattData.prime_953
theorem prime_967 : Nat.Prime 967 := Elkies28.PrattData.prime_967
theorem prime_971 : Nat.Prime 971 := Elkies28.PrattData.prime_971
theorem prime_977 : Nat.Prime 977 := Elkies28.PrattData.prime_977
theorem prime_997 : Nat.Prime 997 := Elkies28.PrattData.prime_997
theorem prime_1009 : Nat.Prime 1009 := Elkies28.PrattData.prime_1009
theorem prime_1013 : Nat.Prime 1013 := Elkies28.PrattData.prime_1013
theorem prime_1019 : Nat.Prime 1019 := Elkies28.PrattData.prime_1019
theorem prime_1039 : Nat.Prime 1039 := Elkies28.PrattData.prime_1039
theorem prime_1049 : Nat.Prime 1049 := Elkies28.PrattData.prime_1049
theorem prime_1051 : Nat.Prime 1051 := Elkies28.PrattData.prime_1051
theorem prime_1061 : Nat.Prime 1061 := Elkies28.PrattData.prime_1061
theorem prime_1063 : Nat.Prime 1063 := Elkies28.PrattData.prime_1063
theorem prime_1069 : Nat.Prime 1069 := Elkies28.PrattData.prime_1069
theorem prime_1091 : Nat.Prime 1091 := Elkies28.PrattData.prime_1091
theorem prime_1093 : Nat.Prime 1093 := Elkies28.PrattData.prime_1093
theorem prime_1097 : Nat.Prime 1097 := Elkies28.PrattData.prime_1097
theorem prime_1103 : Nat.Prime 1103 := Elkies28.PrattData.prime_1103
theorem prime_1117 : Nat.Prime 1117 := Elkies28.PrattData.prime_1117
theorem prime_1123 : Nat.Prime 1123 := Elkies28.PrattData.prime_1123
theorem prime_1129 : Nat.Prime 1129 := Elkies28.PrattData.prime_1129
theorem prime_1151 : Nat.Prime 1151 := Elkies28.PrattData.prime_1151
theorem prime_1153 : Nat.Prime 1153 := Elkies28.PrattData.prime_1153
theorem exponent_29 : ¬ 29 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 29 (by decide)
theorem exponent_31 : ¬ 31 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 31 (by decide)
theorem exponent_41 : ¬ 41 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 41 (by decide)
theorem exponent_43 : ¬ 43 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 43 (by decide)
theorem exponent_47 : ¬ 47 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 47 (by decide)
theorem exponent_59 : ¬ 59 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 59 (by decide)
theorem exponent_67 : ¬ 67 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 67 (by decide)
theorem exponent_71 : ¬ 71 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 71 (by decide)
theorem exponent_83 : ¬ 83 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 83 (by decide)
theorem exponent_89 : ¬ 89 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 89 (by decide)
theorem exponent_101 : ¬ 101 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 101 (by decide)
theorem exponent_103 : ¬ 103 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 103 (by decide)
theorem exponent_107 : ¬ 107 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 107 (by decide)
theorem exponent_109 : ¬ 109 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 109 (by decide)
theorem exponent_131 : ¬ 131 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 131 (by decide)
theorem exponent_137 : ¬ 137 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 137 (by decide)
theorem exponent_139 : ¬ 139 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 139 (by decide)
theorem exponent_157 : ¬ 157 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 157 (by decide)
theorem exponent_163 : ¬ 163 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 163 (by decide)
theorem exponent_173 : ¬ 173 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 173 (by decide)
theorem exponent_181 : ¬ 181 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 181 (by decide)
theorem exponent_193 : ¬ 193 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 193 (by decide)
theorem exponent_197 : ¬ 197 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197 (by decide)
theorem exponent_211 : ¬ 211 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211 (by decide)
theorem exponent_227 : ¬ 227 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 227 (by decide)
theorem exponent_229 : ¬ 229 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 229 (by decide)
theorem exponent_239 : ¬ 239 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 239 (by decide)
theorem exponent_251 : ¬ 251 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251 (by decide)
theorem exponent_257 : ¬ 257 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257 (by decide)
theorem exponent_263 : ¬ 263 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 263 (by decide)
theorem exponent_269 : ¬ 269 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 269 (by decide)
theorem exponent_271 : ¬ 271 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 271 (by decide)
theorem exponent_281 : ¬ 281 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 281 (by decide)
theorem exponent_283 : ¬ 283 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 283 (by decide)
theorem exponent_307 : ¬ 307 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 307 (by decide)
theorem exponent_311 : ¬ 311 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311 (by decide)
theorem exponent_317 : ¬ 317 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 317 (by decide)
theorem exponent_331 : ¬ 331 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 331 (by decide)
theorem exponent_337 : ¬ 337 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 337 (by decide)
theorem exponent_347 : ¬ 347 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 347 (by decide)
theorem exponent_353 : ¬ 353 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 353 (by decide)
theorem exponent_359 : ¬ 359 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 359 (by decide)
theorem exponent_373 : ¬ 373 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 373 (by decide)
theorem exponent_379 : ¬ 379 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 379 (by decide)
theorem exponent_383 : ¬ 383 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 383 (by decide)
theorem exponent_397 : ¬ 397 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 397 (by decide)
theorem exponent_409 : ¬ 409 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 409 (by decide)
theorem exponent_421 : ¬ 421 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 421 (by decide)
theorem exponent_431 : ¬ 431 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 431 (by decide)
theorem exponent_433 : ¬ 433 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 433 (by decide)
theorem exponent_439 : ¬ 439 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 439 (by decide)
theorem exponent_457 : ¬ 457 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 457 (by decide)
theorem exponent_461 : ¬ 461 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 461 (by decide)
theorem exponent_467 : ¬ 467 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 467 (by decide)
theorem exponent_479 : ¬ 479 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479 (by decide)
theorem exponent_491 : ¬ 491 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 491 (by decide)
theorem exponent_499 : ¬ 499 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 499 (by decide)
theorem exponent_503 : ¬ 503 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 503 (by decide)
theorem exponent_509 : ¬ 509 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 509 (by decide)
theorem exponent_541 : ¬ 541 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 541 (by decide)
theorem exponent_547 : ¬ 547 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547 (by decide)
theorem exponent_557 : ¬ 557 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557 (by decide)
theorem exponent_563 : ¬ 563 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 563 (by decide)
theorem exponent_569 : ¬ 569 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 569 (by decide)
theorem exponent_577 : ¬ 577 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577 (by decide)
theorem exponent_593 : ¬ 593 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 593 (by decide)
theorem exponent_599 : ¬ 599 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 599 (by decide)
theorem exponent_601 : ¬ 601 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 601 (by decide)
theorem exponent_607 : ¬ 607 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 607 (by decide)
theorem exponent_613 : ¬ 613 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 613 (by decide)
theorem exponent_619 : ¬ 619 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 619 (by decide)
theorem exponent_641 : ¬ 641 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 641 (by decide)
theorem exponent_643 : ¬ 643 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 643 (by decide)
theorem exponent_647 : ¬ 647 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 647 (by decide)
theorem exponent_659 : ¬ 659 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 659 (by decide)
theorem exponent_677 : ¬ 677 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 677 (by decide)
theorem exponent_683 : ¬ 683 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 683 (by decide)
theorem exponent_709 : ¬ 709 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 709 (by decide)
theorem exponent_727 : ¬ 727 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 727 (by decide)
theorem exponent_733 : ¬ 733 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 733 (by decide)
theorem exponent_739 : ¬ 739 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 739 (by decide)
theorem exponent_743 : ¬ 743 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 743 (by decide)
theorem exponent_751 : ¬ 751 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 751 (by decide)
theorem exponent_757 : ¬ 757 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 757 (by decide)
theorem exponent_761 : ¬ 761 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 761 (by decide)
theorem exponent_769 : ¬ 769 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 769 (by decide)
theorem exponent_773 : ¬ 773 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 773 (by decide)
theorem exponent_787 : ¬ 787 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 787 (by decide)
theorem exponent_797 : ¬ 797 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797 (by decide)
theorem exponent_809 : ¬ 809 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 809 (by decide)
theorem exponent_821 : ¬ 821 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 821 (by decide)
theorem exponent_823 : ¬ 823 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 823 (by decide)
theorem exponent_827 : ¬ 827 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 827 (by decide)
theorem exponent_829 : ¬ 829 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 829 (by decide)
theorem exponent_839 : ¬ 839 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 839 (by decide)
theorem exponent_857 : ¬ 857 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 857 (by decide)
theorem exponent_863 : ¬ 863 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 863 (by decide)
theorem exponent_877 : ¬ 877 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 877 (by decide)
theorem exponent_887 : ¬ 887 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 887 (by decide)
theorem exponent_907 : ¬ 907 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 907 (by decide)
theorem exponent_919 : ¬ 919 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 919 (by decide)
theorem exponent_929 : ¬ 929 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929 (by decide)
theorem exponent_937 : ¬ 937 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 937 (by decide)
theorem exponent_947 : ¬ 947 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 947 (by decide)
theorem exponent_953 : ¬ 953 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 953 (by decide)
theorem exponent_967 : ¬ 967 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 967 (by decide)
theorem exponent_971 : ¬ 971 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 971 (by decide)
theorem exponent_977 : ¬ 977 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977 (by decide)
theorem exponent_997 : ¬ 997 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 997 (by decide)
theorem exponent_1009 : ¬ 1009 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1009 (by decide)
theorem exponent_1013 : ¬ 1013 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1013 (by decide)
theorem exponent_1019 : ¬ 1019 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1019 (by decide)
theorem exponent_1039 : ¬ 1039 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1039 (by decide)
theorem exponent_1049 : ¬ 1049 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1049 (by decide)
theorem exponent_1051 : ¬ 1051 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051 (by decide)
theorem exponent_1061 : ¬ 1061 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061 (by decide)
theorem exponent_1063 : ¬ 1063 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1063 (by decide)
theorem exponent_1069 : ¬ 1069 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1069 (by decide)
theorem exponent_1091 : ¬ 1091 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1091 (by decide)
theorem exponent_1093 : ¬ 1093 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1093 (by decide)
theorem exponent_1097 : ¬ 1097 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1097 (by decide)
theorem exponent_1103 : ¬ 1103 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1103 (by decide)
theorem exponent_1117 : ¬ 1117 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1117 (by decide)
theorem exponent_1123 : ¬ 1123 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1123 (by decide)
theorem exponent_1129 : ¬ 1129 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1129 (by decide)
theorem exponent_1151 : ¬ 1151 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1151 (by decide)
theorem exponent_1153 : ¬ 1153 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153 (by decide)
def datum000 : Datum :=
  ⟨15, 29, 11, 9, prime_29, exponent_29, by decide, by decide, by decide⟩
def datum001 : Datum :=
  ⟨16, 31, 3, 7, prime_31, exponent_31, by decide, by decide, by decide⟩
def datum002 : Datum :=
  ⟨17, 41, 17, 32, prime_41, exponent_41, by decide, by decide, by decide⟩
def datum003 : Datum :=
  ⟨18, 41, 19, 0, prime_41, exponent_41, by decide, by decide, by decide⟩
def datum004 : Datum :=
  ⟨19, 41, 21, 9, prime_41, exponent_41, by decide, by decide, by decide⟩
def datum005 : Datum :=
  ⟨20, 43, 15, 12, prime_43, exponent_43, by decide, by decide, by decide⟩
def datum006 : Datum :=
  ⟨21, 47, 30, 26, prime_47, exponent_47, by decide, by decide, by decide⟩
def datum007 : Datum :=
  ⟨22, 59, 22, 49, prime_59, exponent_59, by decide, by decide, by decide⟩
def datum008 : Datum :=
  ⟨23, 59, 42, 26, prime_59, exponent_59, by decide, by decide, by decide⟩
def datum009 : Datum :=
  ⟨24, 59, 58, 43, prime_59, exponent_59, by decide, by decide, by decide⟩
def datum010 : Datum :=
  ⟨25, 67, 51, 34, prime_67, exponent_67, by decide, by decide, by decide⟩
def datum011 : Datum :=
  ⟨26, 71, 62, 20, prime_71, exponent_71, by decide, by decide, by decide⟩
def datum012 : Datum :=
  ⟨27, 83, 16, 43, prime_83, exponent_83, by decide, by decide, by decide⟩
def datum013 : Datum :=
  ⟨28, 89, 3, 29, prime_89, exponent_89, by decide, by decide, by decide⟩
def datum014 : Datum :=
  ⟨29, 101, 56, 72, prime_101, exponent_101, by decide, by decide, by decide⟩
def datum015 : Datum :=
  ⟨30, 103, 32, 90, prime_103, exponent_103, by decide, by decide, by decide⟩
def datum016 : Datum :=
  ⟨31, 107, 16, 30, prime_107, exponent_107, by decide, by decide, by decide⟩
def datum017 : Datum :=
  ⟨32, 107, 33, 75, prime_107, exponent_107, by decide, by decide, by decide⟩
def datum018 : Datum :=
  ⟨33, 107, 72, 2, prime_107, exponent_107, by decide, by decide, by decide⟩
def datum019 : Datum :=
  ⟨34, 109, 97, 92, prime_109, exponent_109, by decide, by decide, by decide⟩
def datum020 : Datum :=
  ⟨35, 131, 0, 38, prime_131, exponent_131, by decide, by decide, by decide⟩
def datum021 : Datum :=
  ⟨36, 131, 60, 15, prime_131, exponent_131, by decide, by decide, by decide⟩
def datum022 : Datum :=
  ⟨37, 131, 95, 78, prime_131, exponent_131, by decide, by decide, by decide⟩
def datum023 : Datum :=
  ⟨38, 137, 49, 130, prime_137, exponent_137, by decide, by decide, by decide⟩
def datum024 : Datum :=
  ⟨39, 137, 102, 23, prime_137, exponent_137, by decide, by decide, by decide⟩
def datum025 : Datum :=
  ⟨40, 137, 129, 121, prime_137, exponent_137, by decide, by decide, by decide⟩
def datum026 : Datum :=
  ⟨41, 139, 48, 126, prime_139, exponent_139, by decide, by decide, by decide⟩
def datum027 : Datum :=
  ⟨42, 157, 93, 49, prime_157, exponent_157, by decide, by decide, by decide⟩
def datum028 : Datum :=
  ⟨43, 163, 128, 123, prime_163, exponent_163, by decide, by decide, by decide⟩
def datum029 : Datum :=
  ⟨44, 173, 133, 93, prime_173, exponent_173, by decide, by decide, by decide⟩
def datum030 : Datum :=
  ⟨45, 181, 91, 135, prime_181, exponent_181, by decide, by decide, by decide⟩
def datum031 : Datum :=
  ⟨46, 193, 105, 102, prime_193, exponent_193, by decide, by decide, by decide⟩
def datum032 : Datum :=
  ⟨47, 197, 164, 76, prime_197, exponent_197, by decide, by decide, by decide⟩
def datum033 : Datum :=
  ⟨48, 211, 19, 194, prime_211, exponent_211, by decide, by decide, by decide⟩
def datum034 : Datum :=
  ⟨49, 211, 157, 13, prime_211, exponent_211, by decide, by decide, by decide⟩
def datum035 : Datum :=
  ⟨50, 211, 200, 4, prime_211, exponent_211, by decide, by decide, by decide⟩
def datum036 : Datum :=
  ⟨51, 227, 117, 138, prime_227, exponent_227, by decide, by decide, by decide⟩
def datum037 : Datum :=
  ⟨52, 229, 45, 31, prime_229, exponent_229, by decide, by decide, by decide⟩
def datum038 : Datum :=
  ⟨53, 239, 43, 190, prime_239, exponent_239, by decide, by decide, by decide⟩
def datum039 : Datum :=
  ⟨54, 251, 23, 210, prime_251, exponent_251, by decide, by decide, by decide⟩
def datum040 : Datum :=
  ⟨55, 251, 103, 136, prime_251, exponent_251, by decide, by decide, by decide⟩
def datum041 : Datum :=
  ⟨56, 251, 156, 156, prime_251, exponent_251, by decide, by decide, by decide⟩
def datum042 : Datum :=
  ⟨57, 257, 205, 215, prime_257, exponent_257, by decide, by decide, by decide⟩
def datum043 : Datum :=
  ⟨58, 263, 23, 37, prime_263, exponent_263, by decide, by decide, by decide⟩
def datum044 : Datum :=
  ⟨59, 269, 2, 141, prime_269, exponent_269, by decide, by decide, by decide⟩
def datum045 : Datum :=
  ⟨60, 269, 115, 57, prime_269, exponent_269, by decide, by decide, by decide⟩
def datum046 : Datum :=
  ⟨61, 269, 141, 71, prime_269, exponent_269, by decide, by decide, by decide⟩
def datum047 : Datum :=
  ⟨62, 271, 16, 85, prime_271, exponent_271, by decide, by decide, by decide⟩
def datum048 : Datum :=
  ⟨63, 271, 133, 177, prime_271, exponent_271, by decide, by decide, by decide⟩
def datum049 : Datum :=
  ⟨64, 271, 155, 9, prime_271, exponent_271, by decide, by decide, by decide⟩
def datum050 : Datum :=
  ⟨65, 281, 48, 140, prime_281, exponent_281, by decide, by decide, by decide⟩
def datum051 : Datum :=
  ⟨66, 283, 131, 241, prime_283, exponent_283, by decide, by decide, by decide⟩
def datum052 : Datum :=
  ⟨67, 307, 183, 7, prime_307, exponent_307, by decide, by decide, by decide⟩
def datum053 : Datum :=
  ⟨68, 311, 243, 160, prime_311, exponent_311, by decide, by decide, by decide⟩
def datum054 : Datum :=
  ⟨69, 317, 126, 117, prime_317, exponent_317, by decide, by decide, by decide⟩
def datum055 : Datum :=
  ⟨70, 331, 193, 45, prime_331, exponent_331, by decide, by decide, by decide⟩
def datum056 : Datum :=
  ⟨71, 337, 98, 125, prime_337, exponent_337, by decide, by decide, by decide⟩
def datum057 : Datum :=
  ⟨72, 337, 122, 23, prime_337, exponent_337, by decide, by decide, by decide⟩
def datum058 : Datum :=
  ⟨73, 337, 301, 189, prime_337, exponent_337, by decide, by decide, by decide⟩
def datum059 : Datum :=
  ⟨74, 347, 101, 42, prime_347, exponent_347, by decide, by decide, by decide⟩
def datum060 : Datum :=
  ⟨75, 347, 117, 282, prime_347, exponent_347, by decide, by decide, by decide⟩
def datum061 : Datum :=
  ⟨76, 347, 146, 23, prime_347, exponent_347, by decide, by decide, by decide⟩
def datum062 : Datum :=
  ⟨77, 353, 59, 323, prime_353, exponent_353, by decide, by decide, by decide⟩
def datum063 : Datum :=
  ⟨78, 359, 154, 0, prime_359, exponent_359, by decide, by decide, by decide⟩
def datum064 : Datum :=
  ⟨79, 373, 206, 71, prime_373, exponent_373, by decide, by decide, by decide⟩
def datum065 : Datum :=
  ⟨80, 373, 356, 186, prime_373, exponent_373, by decide, by decide, by decide⟩
def datum066 : Datum :=
  ⟨81, 373, 362, 116, prime_373, exponent_373, by decide, by decide, by decide⟩
def datum067 : Datum :=
  ⟨82, 379, 271, 350, prime_379, exponent_379, by decide, by decide, by decide⟩
def datum068 : Datum :=
  ⟨83, 383, 30, 2, prime_383, exponent_383, by decide, by decide, by decide⟩
def datum069 : Datum :=
  ⟨84, 397, 321, 200, prime_397, exponent_397, by decide, by decide, by decide⟩
def datum070 : Datum :=
  ⟨85, 409, 149, 234, prime_409, exponent_409, by decide, by decide, by decide⟩
def datum071 : Datum :=
  ⟨86, 409, 208, 364, prime_409, exponent_409, by decide, by decide, by decide⟩
def datum072 : Datum :=
  ⟨87, 409, 344, 220, prime_409, exponent_409, by decide, by decide, by decide⟩
def datum073 : Datum :=
  ⟨88, 421, 398, 364, prime_421, exponent_421, by decide, by decide, by decide⟩
def datum074 : Datum :=
  ⟨89, 431, 394, 352, prime_431, exponent_431, by decide, by decide, by decide⟩
def datum075 : Datum :=
  ⟨90, 433, 105, 181, prime_433, exponent_433, by decide, by decide, by decide⟩
def datum076 : Datum :=
  ⟨91, 433, 316, 217, prime_433, exponent_433, by decide, by decide, by decide⟩
def datum077 : Datum :=
  ⟨92, 433, 428, 35, prime_433, exponent_433, by decide, by decide, by decide⟩
def datum078 : Datum :=
  ⟨93, 439, 90, 235, prime_439, exponent_439, by decide, by decide, by decide⟩
def datum079 : Datum :=
  ⟨94, 457, 48, 239, prime_457, exponent_457, by decide, by decide, by decide⟩
def datum080 : Datum :=
  ⟨95, 461, 429, 234, prime_461, exponent_461, by decide, by decide, by decide⟩
def datum081 : Datum :=
  ⟨96, 467, 116, 197, prime_467, exponent_467, by decide, by decide, by decide⟩
def datum082 : Datum :=
  ⟨97, 479, 62, 121, prime_479, exponent_479, by decide, by decide, by decide⟩
def datum083 : Datum :=
  ⟨98, 491, 218, 176, prime_491, exponent_491, by decide, by decide, by decide⟩
def datum084 : Datum :=
  ⟨99, 499, 221, 101, prime_499, exponent_499, by decide, by decide, by decide⟩
def datum085 : Datum :=
  ⟨100, 503, 343, 37, prime_503, exponent_503, by decide, by decide, by decide⟩
def datum086 : Datum :=
  ⟨101, 509, 101, 477, prime_509, exponent_509, by decide, by decide, by decide⟩
def datum087 : Datum :=
  ⟨102, 541, 381, 465, prime_541, exponent_541, by decide, by decide, by decide⟩
def datum088 : Datum :=
  ⟨103, 541, 406, 414, prime_541, exponent_541, by decide, by decide, by decide⟩
def datum089 : Datum :=
  ⟨104, 541, 467, 203, prime_541, exponent_541, by decide, by decide, by decide⟩
def datum090 : Datum :=
  ⟨105, 547, 298, 427, prime_547, exponent_547, by decide, by decide, by decide⟩
def datum091 : Datum :=
  ⟨106, 547, 322, 119, prime_547, exponent_547, by decide, by decide, by decide⟩
def datum092 : Datum :=
  ⟨107, 547, 523, 1, prime_547, exponent_547, by decide, by decide, by decide⟩
def datum093 : Datum :=
  ⟨108, 557, 67, 296, prime_557, exponent_557, by decide, by decide, by decide⟩
def datum094 : Datum :=
  ⟨109, 557, 309, 144, prime_557, exponent_557, by decide, by decide, by decide⟩
def datum095 : Datum :=
  ⟨110, 557, 330, 117, prime_557, exponent_557, by decide, by decide, by decide⟩
def datum096 : Datum :=
  ⟨111, 563, 370, 535, prime_563, exponent_563, by decide, by decide, by decide⟩
def datum097 : Datum :=
  ⟨112, 569, 496, 117, prime_569, exponent_569, by decide, by decide, by decide⟩
def datum098 : Datum :=
  ⟨113, 577, 156, 438, prime_577, exponent_577, by decide, by decide, by decide⟩
def datum099 : Datum :=
  ⟨114, 577, 194, 535, prime_577, exponent_577, by decide, by decide, by decide⟩
def datum100 : Datum :=
  ⟨115, 577, 323, 181, prime_577, exponent_577, by decide, by decide, by decide⟩
def datum101 : Datum :=
  ⟨116, 593, 256, 254, prime_593, exponent_593, by decide, by decide, by decide⟩
def datum102 : Datum :=
  ⟨117, 599, 179, 238, prime_599, exponent_599, by decide, by decide, by decide⟩
def datum103 : Datum :=
  ⟨118, 601, 421, 528, prime_601, exponent_601, by decide, by decide, by decide⟩
def datum104 : Datum :=
  ⟨119, 607, 456, 539, prime_607, exponent_607, by decide, by decide, by decide⟩
def datum105 : Datum :=
  ⟨120, 613, 229, 488, prime_613, exponent_613, by decide, by decide, by decide⟩
def datum106 : Datum :=
  ⟨121, 619, 116, 404, prime_619, exponent_619, by decide, by decide, by decide⟩
def datum107 : Datum :=
  ⟨122, 619, 501, 83, prime_619, exponent_619, by decide, by decide, by decide⟩
def datum108 : Datum :=
  ⟨123, 619, 583, 132, prime_619, exponent_619, by decide, by decide, by decide⟩
def datum109 : Datum :=
  ⟨124, 641, 206, 591, prime_641, exponent_641, by decide, by decide, by decide⟩
def datum110 : Datum :=
  ⟨125, 641, 405, 170, prime_641, exponent_641, by decide, by decide, by decide⟩
def datum111 : Datum :=
  ⟨126, 641, 638, 521, prime_641, exponent_641, by decide, by decide, by decide⟩
def datum112 : Datum :=
  ⟨127, 643, 276, 274, prime_643, exponent_643, by decide, by decide, by decide⟩
def datum113 : Datum :=
  ⟨128, 643, 318, 112, prime_643, exponent_643, by decide, by decide, by decide⟩
def datum114 : Datum :=
  ⟨129, 643, 590, 257, prime_643, exponent_643, by decide, by decide, by decide⟩
def datum115 : Datum :=
  ⟨130, 647, 395, 574, prime_647, exponent_647, by decide, by decide, by decide⟩
def datum116 : Datum :=
  ⟨131, 659, 229, 333, prime_659, exponent_659, by decide, by decide, by decide⟩
def datum117 : Datum :=
  ⟨132, 659, 363, 466, prime_659, exponent_659, by decide, by decide, by decide⟩
def datum118 : Datum :=
  ⟨133, 659, 570, 519, prime_659, exponent_659, by decide, by decide, by decide⟩
def datum119 : Datum :=
  ⟨134, 677, 266, 595, prime_677, exponent_677, by decide, by decide, by decide⟩
def datum120 : Datum :=
  ⟨135, 683, 58, 334, prime_683, exponent_683, by decide, by decide, by decide⟩
def datum121 : Datum :=
  ⟨136, 709, 140, 542, prime_709, exponent_709, by decide, by decide, by decide⟩
def datum122 : Datum :=
  ⟨137, 709, 146, 600, prime_709, exponent_709, by decide, by decide, by decide⟩
def datum123 : Datum :=
  ⟨138, 709, 577, 276, prime_709, exponent_709, by decide, by decide, by decide⟩
def datum124 : Datum :=
  ⟨139, 727, 409, 169, prime_727, exponent_727, by decide, by decide, by decide⟩
def datum125 : Datum :=
  ⟨140, 733, 206, 624, prime_733, exponent_733, by decide, by decide, by decide⟩
def datum126 : Datum :=
  ⟨141, 739, 578, 83, prime_739, exponent_739, by decide, by decide, by decide⟩
def datum127 : Datum :=
  ⟨142, 743, 434, 155, prime_743, exponent_743, by decide, by decide, by decide⟩
def datum128 : Datum :=
  ⟨143, 751, 84, 83, prime_751, exponent_751, by decide, by decide, by decide⟩
def datum129 : Datum :=
  ⟨144, 757, 123, 745, prime_757, exponent_757, by decide, by decide, by decide⟩
def datum130 : Datum :=
  ⟨145, 761, 232, 115, prime_761, exponent_761, by decide, by decide, by decide⟩
def datum131 : Datum :=
  ⟨146, 769, 57, 383, prime_769, exponent_769, by decide, by decide, by decide⟩
def datum132 : Datum :=
  ⟨147, 769, 313, 370, prime_769, exponent_769, by decide, by decide, by decide⟩
def datum133 : Datum :=
  ⟨148, 769, 718, 16, prime_769, exponent_769, by decide, by decide, by decide⟩
def datum134 : Datum :=
  ⟨149, 773, 85, 607, prime_773, exponent_773, by decide, by decide, by decide⟩
def datum135 : Datum :=
  ⟨150, 773, 298, 291, prime_773, exponent_773, by decide, by decide, by decide⟩
def datum136 : Datum :=
  ⟨151, 773, 324, 648, prime_773, exponent_773, by decide, by decide, by decide⟩
def datum137 : Datum :=
  ⟨152, 787, 757, 224, prime_787, exponent_787, by decide, by decide, by decide⟩
def datum138 : Datum :=
  ⟨153, 797, 173, 199, prime_797, exponent_797, by decide, by decide, by decide⟩
def datum139 : Datum :=
  ⟨154, 797, 273, 12, prime_797, exponent_797, by decide, by decide, by decide⟩
def datum140 : Datum :=
  ⟨155, 797, 746, 586, prime_797, exponent_797, by decide, by decide, by decide⟩
def datum141 : Datum :=
  ⟨156, 809, 644, 586, prime_809, exponent_809, by decide, by decide, by decide⟩
def datum142 : Datum :=
  ⟨157, 821, 128, 746, prime_821, exponent_821, by decide, by decide, by decide⟩
def datum143 : Datum :=
  ⟨158, 821, 397, 516, prime_821, exponent_821, by decide, by decide, by decide⟩
def datum144 : Datum :=
  ⟨159, 821, 399, 380, prime_821, exponent_821, by decide, by decide, by decide⟩
def datum145 : Datum :=
  ⟨160, 823, 584, 637, prime_823, exponent_823, by decide, by decide, by decide⟩
def datum146 : Datum :=
  ⟨161, 827, 270, 266, prime_827, exponent_827, by decide, by decide, by decide⟩
def datum147 : Datum :=
  ⟨162, 829, 728, 27, prime_829, exponent_829, by decide, by decide, by decide⟩
def datum148 : Datum :=
  ⟨163, 839, 772, 327, prime_839, exponent_839, by decide, by decide, by decide⟩
def datum149 : Datum :=
  ⟨164, 857, 230, 671, prime_857, exponent_857, by decide, by decide, by decide⟩
def datum150 : Datum :=
  ⟨165, 863, 23, 756, prime_863, exponent_863, by decide, by decide, by decide⟩
def datum151 : Datum :=
  ⟨166, 877, 564, 841, prime_877, exponent_877, by decide, by decide, by decide⟩
def datum152 : Datum :=
  ⟨167, 887, 219, 314, prime_887, exponent_887, by decide, by decide, by decide⟩
def datum153 : Datum :=
  ⟨168, 907, 254, 713, prime_907, exponent_907, by decide, by decide, by decide⟩
def datum154 : Datum :=
  ⟨169, 907, 347, 84, prime_907, exponent_907, by decide, by decide, by decide⟩
def datum155 : Datum :=
  ⟨170, 907, 434, 110, prime_907, exponent_907, by decide, by decide, by decide⟩
def datum156 : Datum :=
  ⟨171, 919, 917, 161, prime_919, exponent_919, by decide, by decide, by decide⟩
def datum157 : Datum :=
  ⟨172, 929, 861, 659, prime_929, exponent_929, by decide, by decide, by decide⟩
def datum158 : Datum :=
  ⟨173, 937, 573, 840, prime_937, exponent_937, by decide, by decide, by decide⟩
def datum159 : Datum :=
  ⟨174, 947, 53, 830, prime_947, exponent_947, by decide, by decide, by decide⟩
def datum160 : Datum :=
  ⟨175, 947, 369, 791, prime_947, exponent_947, by decide, by decide, by decide⟩
def datum161 : Datum :=
  ⟨176, 947, 681, 273, prime_947, exponent_947, by decide, by decide, by decide⟩
def datum162 : Datum :=
  ⟨177, 953, 660, 602, prime_953, exponent_953, by decide, by decide, by decide⟩
def datum163 : Datum :=
  ⟨178, 953, 860, 1, prime_953, exponent_953, by decide, by decide, by decide⟩
def datum164 : Datum :=
  ⟨179, 953, 950, 350, prime_953, exponent_953, by decide, by decide, by decide⟩
def datum165 : Datum :=
  ⟨180, 967, 733, 479, prime_967, exponent_967, by decide, by decide, by decide⟩
def datum166 : Datum :=
  ⟨181, 967, 789, 22, prime_967, exponent_967, by decide, by decide, by decide⟩
def datum167 : Datum :=
  ⟨182, 967, 815, 466, prime_967, exponent_967, by decide, by decide, by decide⟩
def datum168 : Datum :=
  ⟨183, 971, 275, 814, prime_971, exponent_971, by decide, by decide, by decide⟩
def datum169 : Datum :=
  ⟨184, 977, 662, 778, prime_977, exponent_977, by decide, by decide, by decide⟩
def datum170 : Datum :=
  ⟨185, 997, 1, 520, prime_997, exponent_997, by decide, by decide, by decide⟩
def datum171 : Datum :=
  ⟨186, 997, 570, 573, prime_997, exponent_997, by decide, by decide, by decide⟩
def datum172 : Datum :=
  ⟨187, 997, 837, 901, prime_997, exponent_997, by decide, by decide, by decide⟩
def datum173 : Datum :=
  ⟨188, 1009, 949, 332, prime_1009, exponent_1009, by decide, by decide, by decide⟩
def datum174 : Datum :=
  ⟨189, 1013, 340, 491, prime_1013, exponent_1013, by decide, by decide, by decide⟩
def datum175 : Datum :=
  ⟨190, 1013, 835, 841, prime_1013, exponent_1013, by decide, by decide, by decide⟩
def datum176 : Datum :=
  ⟨191, 1013, 931, 694, prime_1013, exponent_1013, by decide, by decide, by decide⟩
def datum177 : Datum :=
  ⟨192, 1019, 113, 438, prime_1019, exponent_1019, by decide, by decide, by decide⟩
def datum178 : Datum :=
  ⟨193, 1019, 162, 888, prime_1019, exponent_1019, by decide, by decide, by decide⟩
def datum179 : Datum :=
  ⟨194, 1019, 247, 712, prime_1019, exponent_1019, by decide, by decide, by decide⟩
def datum180 : Datum :=
  ⟨195, 1039, 881, 985, prime_1039, exponent_1039, by decide, by decide, by decide⟩
def datum181 : Datum :=
  ⟨196, 1049, 671, 374, prime_1049, exponent_1049, by decide, by decide, by decide⟩
def datum182 : Datum :=
  ⟨197, 1049, 674, 528, prime_1049, exponent_1049, by decide, by decide, by decide⟩
def datum183 : Datum :=
  ⟨198, 1049, 796, 147, prime_1049, exponent_1049, by decide, by decide, by decide⟩
def datum184 : Datum :=
  ⟨199, 1051, 97, 501, prime_1051, exponent_1051, by decide, by decide, by decide⟩
def datum185 : Datum :=
  ⟨200, 1061, 988, 70, prime_1061, exponent_1061, by decide, by decide, by decide⟩
def datum186 : Datum :=
  ⟨201, 1063, 314, 488, prime_1063, exponent_1063, by decide, by decide, by decide⟩
def datum187 : Datum :=
  ⟨202, 1069, 656, 319, prime_1069, exponent_1069, by decide, by decide, by decide⟩
def datum188 : Datum :=
  ⟨203, 1069, 934, 696, prime_1069, exponent_1069, by decide, by decide, by decide⟩
def datum189 : Datum :=
  ⟨204, 1069, 988, 54, prime_1069, exponent_1069, by decide, by decide, by decide⟩
def datum190 : Datum :=
  ⟨205, 1091, 602, 625, prime_1091, exponent_1091, by decide, by decide, by decide⟩
def datum191 : Datum :=
  ⟨206, 1093, 233, 485, prime_1093, exponent_1093, by decide, by decide, by decide⟩
def datum192 : Datum :=
  ⟨207, 1097, 384, 654, prime_1097, exponent_1097, by decide, by decide, by decide⟩
def datum193 : Datum :=
  ⟨208, 1103, 263, 5, prime_1103, exponent_1103, by decide, by decide, by decide⟩
def datum194 : Datum :=
  ⟨209, 1117, 404, 21, prime_1117, exponent_1117, by decide, by decide, by decide⟩
def datum195 : Datum :=
  ⟨210, 1123, 554, 190, prime_1123, exponent_1123, by decide, by decide, by decide⟩
def datum196 : Datum :=
  ⟨211, 1129, 775, 421, prime_1129, exponent_1129, by decide, by decide, by decide⟩
def datum197 : Datum :=
  ⟨212, 1151, 860, 945, prime_1151, exponent_1151, by decide, by decide, by decide⟩
def datum198 : Datum :=
  ⟨213, 1153, 408, 294, prime_1153, exponent_1153, by decide, by decide, by decide⟩
def datum199 : Datum :=
  ⟨214, 1153, 964, 1134, prime_1153, exponent_1153, by decide, by decide, by decide⟩

noncomputable def prime000 : HeightOneSpectrum (𝓞 K28Cubic.K) := datum000.primeIdeal
#print axioms Elkies28.K28R000.prime000

end Elkies28.K28R000
