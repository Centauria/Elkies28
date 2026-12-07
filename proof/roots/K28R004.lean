import K28RootDatum
import pratt.K28P000
import pratt.K28P001

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28R004
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28RootDatum
open Elkies28.K28GlobalPrime
open Elkies28.K28PrimeThree
theorem prime_6301 : Nat.Prime 6301 := Elkies28.PrattData.prime_6301
theorem prime_6317 : Nat.Prime 6317 := Elkies28.PrattData.prime_6317
theorem prime_6329 : Nat.Prime 6329 := Elkies28.PrattData.prime_6329
theorem prime_6343 : Nat.Prime 6343 := Elkies28.PrattData.prime_6343
theorem prime_6353 : Nat.Prime 6353 := Elkies28.PrattData.prime_6353
theorem prime_6361 : Nat.Prime 6361 := Elkies28.PrattData.prime_6361
theorem prime_6367 : Nat.Prime 6367 := Elkies28.PrattData.prime_6367
theorem prime_6373 : Nat.Prime 6373 := Elkies28.PrattData.prime_6373
theorem prime_6389 : Nat.Prime 6389 := Elkies28.PrattData.prime_6389
theorem prime_6421 : Nat.Prime 6421 := Elkies28.PrattData.prime_6421
theorem prime_6469 : Nat.Prime 6469 := Elkies28.PrattData.prime_6469
theorem prime_6473 : Nat.Prime 6473 := Elkies28.PrattData.prime_6473
theorem prime_6481 : Nat.Prime 6481 := Elkies28.PrattData.prime_6481
theorem prime_6491 : Nat.Prime 6491 := Elkies28.PrattData.prime_6491
theorem prime_6547 : Nat.Prime 6547 := Elkies28.PrattData.prime_6547
theorem prime_6551 : Nat.Prime 6551 := Elkies28.PrattData.prime_6551
theorem prime_6553 : Nat.Prime 6553 := Elkies28.PrattData.prime_6553
theorem prime_6563 : Nat.Prime 6563 := Elkies28.PrattData.prime_6563
theorem prime_6569 : Nat.Prime 6569 := Elkies28.PrattData.prime_6569
theorem prime_6577 : Nat.Prime 6577 := Elkies28.PrattData.prime_6577
theorem prime_6599 : Nat.Prime 6599 := Elkies28.PrattData.prime_6599
theorem prime_6607 : Nat.Prime 6607 := Elkies28.PrattData.prime_6607
theorem prime_6619 : Nat.Prime 6619 := Elkies28.PrattData.prime_6619
theorem prime_6637 : Nat.Prime 6637 := Elkies28.PrattData.prime_6637
theorem prime_6653 : Nat.Prime 6653 := Elkies28.PrattData.prime_6653
theorem prime_6659 : Nat.Prime 6659 := Elkies28.PrattData.prime_6659
theorem prime_6673 : Nat.Prime 6673 := Elkies28.PrattData.prime_6673
theorem prime_6679 : Nat.Prime 6679 := Elkies28.PrattData.prime_6679
theorem prime_6689 : Nat.Prime 6689 := Elkies28.PrattData.prime_6689
theorem prime_6701 : Nat.Prime 6701 := Elkies28.PrattData.prime_6701
theorem prime_6703 : Nat.Prime 6703 := Elkies28.PrattData.prime_6703
theorem prime_6709 : Nat.Prime 6709 := Elkies28.PrattData.prime_6709
theorem prime_6719 : Nat.Prime 6719 := Elkies28.PrattData.prime_6719
theorem prime_6761 : Nat.Prime 6761 := Elkies28.PrattData.prime_6761
theorem prime_6763 : Nat.Prime 6763 := Elkies28.PrattData.prime_6763
theorem prime_6779 : Nat.Prime 6779 := Elkies28.PrattData.prime_6779
theorem prime_6781 : Nat.Prime 6781 := Elkies28.PrattData.prime_6781
theorem prime_6791 : Nat.Prime 6791 := Elkies28.PrattData.prime_6791
theorem prime_6793 : Nat.Prime 6793 := Elkies28.PrattData.prime_6793
theorem prime_6803 : Nat.Prime 6803 := Elkies28.PrattData.prime_6803
theorem prime_6827 : Nat.Prime 6827 := Elkies28.PrattData.prime_6827
theorem prime_6833 : Nat.Prime 6833 := Elkies28.PrattData.prime_6833
theorem prime_6841 : Nat.Prime 6841 := Elkies28.PrattData.prime_6841
theorem prime_6857 : Nat.Prime 6857 := Elkies28.PrattData.prime_6857
theorem prime_6863 : Nat.Prime 6863 := Elkies28.PrattData.prime_6863
theorem prime_6871 : Nat.Prime 6871 := Elkies28.PrattData.prime_6871
theorem prime_6947 : Nat.Prime 6947 := Elkies28.PrattData.prime_6947
theorem prime_6961 : Nat.Prime 6961 := Elkies28.PrattData.prime_6961
theorem prime_6967 : Nat.Prime 6967 := Elkies28.PrattData.prime_6967
theorem prime_6977 : Nat.Prime 6977 := Elkies28.PrattData.prime_6977
theorem prime_6983 : Nat.Prime 6983 := Elkies28.PrattData.prime_6983
theorem prime_6991 : Nat.Prime 6991 := Elkies28.PrattData.prime_6991
theorem prime_6997 : Nat.Prime 6997 := Elkies28.PrattData.prime_6997
theorem prime_7001 : Nat.Prime 7001 := Elkies28.PrattData.prime_7001
theorem prime_7019 : Nat.Prime 7019 := Elkies28.PrattData.prime_7019
theorem prime_7039 : Nat.Prime 7039 := Elkies28.PrattData.prime_7039
theorem prime_7057 : Nat.Prime 7057 := Elkies28.PrattData.prime_7057
theorem prime_7069 : Nat.Prime 7069 := Elkies28.PrattData.prime_7069
theorem prime_7079 : Nat.Prime 7079 := Elkies28.PrattData.prime_7079
theorem prime_7103 : Nat.Prime 7103 := Elkies28.PrattData.prime_7103
theorem prime_7109 : Nat.Prime 7109 := Elkies28.PrattData.prime_7109
theorem prime_7121 : Nat.Prime 7121 := Elkies28.PrattData.prime_7121
theorem prime_7127 : Nat.Prime 7127 := Elkies28.PrattData.prime_7127
theorem prime_7129 : Nat.Prime 7129 := Elkies28.PrattData.prime_7129
theorem prime_7151 : Nat.Prime 7151 := Elkies28.PrattData.prime_7151
theorem prime_7177 : Nat.Prime 7177 := Elkies28.PrattData.prime_7177
theorem prime_7187 : Nat.Prime 7187 := Elkies28.PrattData.prime_7187
theorem prime_7193 : Nat.Prime 7193 := Elkies28.PrattData.prime_7193
theorem prime_7207 : Nat.Prime 7207 := Elkies28.PrattData.prime_7207
theorem prime_7219 : Nat.Prime 7219 := Elkies28.PrattData.prime_7219
theorem prime_7237 : Nat.Prime 7237 := Elkies28.PrattData.prime_7237
theorem prime_7243 : Nat.Prime 7243 := Elkies28.PrattData.prime_7243
theorem prime_7283 : Nat.Prime 7283 := Elkies28.PrattData.prime_7283
theorem prime_7297 : Nat.Prime 7297 := Elkies28.PrattData.prime_7297
theorem prime_7307 : Nat.Prime 7307 := Elkies28.PrattData.prime_7307
theorem prime_7309 : Nat.Prime 7309 := Elkies28.PrattData.prime_7309
theorem prime_7331 : Nat.Prime 7331 := Elkies28.PrattData.prime_7331
theorem prime_7349 : Nat.Prime 7349 := Elkies28.PrattData.prime_7349
theorem prime_7351 : Nat.Prime 7351 := Elkies28.PrattData.prime_7351
theorem prime_7369 : Nat.Prime 7369 := Elkies28.PrattData.prime_7369
theorem prime_7393 : Nat.Prime 7393 := Elkies28.PrattData.prime_7393
theorem prime_7411 : Nat.Prime 7411 := Elkies28.PrattData.prime_7411
theorem prime_7433 : Nat.Prime 7433 := Elkies28.PrattData.prime_7433
theorem prime_7457 : Nat.Prime 7457 := Elkies28.PrattData.prime_7457
theorem prime_7459 : Nat.Prime 7459 := Elkies28.PrattData.prime_7459
theorem prime_7477 : Nat.Prime 7477 := Elkies28.PrattData.prime_7477
theorem prime_7481 : Nat.Prime 7481 := Elkies28.PrattData.prime_7481
theorem prime_7487 : Nat.Prime 7487 := Elkies28.PrattData.prime_7487
theorem prime_7523 : Nat.Prime 7523 := Elkies28.PrattData.prime_7523
theorem prime_7547 : Nat.Prime 7547 := Elkies28.PrattData.prime_7547
theorem prime_7549 : Nat.Prime 7549 := Elkies28.PrattData.prime_7549
theorem prime_7561 : Nat.Prime 7561 := Elkies28.PrattData.prime_7561
theorem prime_7573 : Nat.Prime 7573 := Elkies28.PrattData.prime_7573
theorem prime_7577 : Nat.Prime 7577 := Elkies28.PrattData.prime_7577
theorem prime_7589 : Nat.Prime 7589 := Elkies28.PrattData.prime_7589
theorem prime_7591 : Nat.Prime 7591 := Elkies28.PrattData.prime_7591
theorem prime_7603 : Nat.Prime 7603 := Elkies28.PrattData.prime_7603
theorem prime_7621 : Nat.Prime 7621 := Elkies28.PrattData.prime_7621
theorem prime_7639 : Nat.Prime 7639 := Elkies28.PrattData.prime_7639
theorem prime_7643 : Nat.Prime 7643 := Elkies28.PrattData.prime_7643
theorem prime_7669 : Nat.Prime 7669 := Elkies28.PrattData.prime_7669
theorem prime_7673 : Nat.Prime 7673 := Elkies28.PrattData.prime_7673
theorem prime_7681 : Nat.Prime 7681 := Elkies28.PrattData.prime_7681
theorem prime_7687 : Nat.Prime 7687 := Elkies28.PrattData.prime_7687
theorem prime_7691 : Nat.Prime 7691 := Elkies28.PrattData.prime_7691
theorem prime_7699 : Nat.Prime 7699 := Elkies28.PrattData.prime_7699
theorem prime_7727 : Nat.Prime 7727 := Elkies28.PrattData.prime_7727
theorem prime_7741 : Nat.Prime 7741 := Elkies28.PrattData.prime_7741
theorem prime_7753 : Nat.Prime 7753 := Elkies28.PrattData.prime_7753
theorem prime_7757 : Nat.Prime 7757 := Elkies28.PrattData.prime_7757
theorem prime_7759 : Nat.Prime 7759 := Elkies28.PrattData.prime_7759
theorem prime_7789 : Nat.Prime 7789 := Elkies28.PrattData.prime_7789
theorem prime_7793 : Nat.Prime 7793 := Elkies28.PrattData.prime_7793
theorem prime_7817 : Nat.Prime 7817 := Elkies28.PrattData.prime_7817
theorem prime_7841 : Nat.Prime 7841 := Elkies28.PrattData.prime_7841
theorem prime_7853 : Nat.Prime 7853 := Elkies28.PrattData.prime_7853
theorem prime_7867 : Nat.Prime 7867 := Elkies28.PrattData.prime_7867
theorem prime_7877 : Nat.Prime 7877 := Elkies28.PrattData.prime_7877
theorem prime_7879 : Nat.Prime 7879 := Elkies28.PrattData.prime_7879
theorem prime_7901 : Nat.Prime 7901 := Elkies28.PrattData.prime_7901
theorem prime_7919 : Nat.Prime 7919 := Elkies28.PrattData.prime_7919
theorem prime_7937 : Nat.Prime 7937 := Elkies28.PrattData.prime_7937
theorem prime_7951 : Nat.Prime 7951 := Elkies28.PrattData.prime_7951
theorem prime_7963 : Nat.Prime 7963 := Elkies28.PrattData.prime_7963
theorem exponent_6301 : ¬ 6301 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6301 (by decide)
theorem exponent_6317 : ¬ 6317 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6317 (by decide)
theorem exponent_6329 : ¬ 6329 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6329 (by decide)
theorem exponent_6343 : ¬ 6343 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6343 (by decide)
theorem exponent_6353 : ¬ 6353 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6353 (by decide)
theorem exponent_6361 : ¬ 6361 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6361 (by decide)
theorem exponent_6367 : ¬ 6367 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6367 (by decide)
theorem exponent_6373 : ¬ 6373 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6373 (by decide)
theorem exponent_6389 : ¬ 6389 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6389 (by decide)
theorem exponent_6421 : ¬ 6421 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6421 (by decide)
theorem exponent_6469 : ¬ 6469 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6469 (by decide)
theorem exponent_6473 : ¬ 6473 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6473 (by decide)
theorem exponent_6481 : ¬ 6481 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6481 (by decide)
theorem exponent_6491 : ¬ 6491 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6491 (by decide)
theorem exponent_6547 : ¬ 6547 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6547 (by decide)
theorem exponent_6551 : ¬ 6551 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6551 (by decide)
theorem exponent_6553 : ¬ 6553 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6553 (by decide)
theorem exponent_6563 : ¬ 6563 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6563 (by decide)
theorem exponent_6569 : ¬ 6569 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6569 (by decide)
theorem exponent_6577 : ¬ 6577 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6577 (by decide)
theorem exponent_6599 : ¬ 6599 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6599 (by decide)
theorem exponent_6607 : ¬ 6607 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6607 (by decide)
theorem exponent_6619 : ¬ 6619 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6619 (by decide)
theorem exponent_6637 : ¬ 6637 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6637 (by decide)
theorem exponent_6653 : ¬ 6653 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6653 (by decide)
theorem exponent_6659 : ¬ 6659 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6659 (by decide)
theorem exponent_6673 : ¬ 6673 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6673 (by decide)
theorem exponent_6679 : ¬ 6679 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6679 (by decide)
theorem exponent_6689 : ¬ 6689 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6689 (by decide)
theorem exponent_6701 : ¬ 6701 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6701 (by decide)
theorem exponent_6703 : ¬ 6703 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6703 (by decide)
theorem exponent_6709 : ¬ 6709 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6709 (by decide)
theorem exponent_6719 : ¬ 6719 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6719 (by decide)
theorem exponent_6761 : ¬ 6761 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6761 (by decide)
theorem exponent_6763 : ¬ 6763 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6763 (by decide)
theorem exponent_6779 : ¬ 6779 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6779 (by decide)
theorem exponent_6781 : ¬ 6781 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6781 (by decide)
theorem exponent_6791 : ¬ 6791 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6791 (by decide)
theorem exponent_6793 : ¬ 6793 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6793 (by decide)
theorem exponent_6803 : ¬ 6803 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6803 (by decide)
theorem exponent_6827 : ¬ 6827 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6827 (by decide)
theorem exponent_6833 : ¬ 6833 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6833 (by decide)
theorem exponent_6841 : ¬ 6841 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6841 (by decide)
theorem exponent_6857 : ¬ 6857 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6857 (by decide)
theorem exponent_6863 : ¬ 6863 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6863 (by decide)
theorem exponent_6871 : ¬ 6871 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6871 (by decide)
theorem exponent_6947 : ¬ 6947 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6947 (by decide)
theorem exponent_6961 : ¬ 6961 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6961 (by decide)
theorem exponent_6967 : ¬ 6967 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6967 (by decide)
theorem exponent_6977 : ¬ 6977 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6977 (by decide)
theorem exponent_6983 : ¬ 6983 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6983 (by decide)
theorem exponent_6991 : ¬ 6991 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6991 (by decide)
theorem exponent_6997 : ¬ 6997 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 6997 (by decide)
theorem exponent_7001 : ¬ 7001 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7001 (by decide)
theorem exponent_7019 : ¬ 7019 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7019 (by decide)
theorem exponent_7039 : ¬ 7039 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7039 (by decide)
theorem exponent_7057 : ¬ 7057 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7057 (by decide)
theorem exponent_7069 : ¬ 7069 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7069 (by decide)
theorem exponent_7079 : ¬ 7079 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7079 (by decide)
theorem exponent_7103 : ¬ 7103 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7103 (by decide)
theorem exponent_7109 : ¬ 7109 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7109 (by decide)
theorem exponent_7121 : ¬ 7121 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7121 (by decide)
theorem exponent_7127 : ¬ 7127 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7127 (by decide)
theorem exponent_7129 : ¬ 7129 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7129 (by decide)
theorem exponent_7151 : ¬ 7151 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7151 (by decide)
theorem exponent_7177 : ¬ 7177 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7177 (by decide)
theorem exponent_7187 : ¬ 7187 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7187 (by decide)
theorem exponent_7193 : ¬ 7193 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7193 (by decide)
theorem exponent_7207 : ¬ 7207 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7207 (by decide)
theorem exponent_7219 : ¬ 7219 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7219 (by decide)
theorem exponent_7237 : ¬ 7237 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7237 (by decide)
theorem exponent_7243 : ¬ 7243 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7243 (by decide)
theorem exponent_7283 : ¬ 7283 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7283 (by decide)
theorem exponent_7297 : ¬ 7297 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7297 (by decide)
theorem exponent_7307 : ¬ 7307 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7307 (by decide)
theorem exponent_7309 : ¬ 7309 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7309 (by decide)
theorem exponent_7331 : ¬ 7331 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7331 (by decide)
theorem exponent_7349 : ¬ 7349 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7349 (by decide)
theorem exponent_7351 : ¬ 7351 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7351 (by decide)
theorem exponent_7369 : ¬ 7369 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7369 (by decide)
theorem exponent_7393 : ¬ 7393 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7393 (by decide)
theorem exponent_7411 : ¬ 7411 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7411 (by decide)
theorem exponent_7433 : ¬ 7433 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7433 (by decide)
theorem exponent_7457 : ¬ 7457 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7457 (by decide)
theorem exponent_7459 : ¬ 7459 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7459 (by decide)
theorem exponent_7477 : ¬ 7477 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7477 (by decide)
theorem exponent_7481 : ¬ 7481 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7481 (by decide)
theorem exponent_7487 : ¬ 7487 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7487 (by decide)
theorem exponent_7523 : ¬ 7523 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7523 (by decide)
theorem exponent_7547 : ¬ 7547 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7547 (by decide)
theorem exponent_7549 : ¬ 7549 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7549 (by decide)
theorem exponent_7561 : ¬ 7561 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7561 (by decide)
theorem exponent_7573 : ¬ 7573 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7573 (by decide)
theorem exponent_7577 : ¬ 7577 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7577 (by decide)
theorem exponent_7589 : ¬ 7589 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7589 (by decide)
theorem exponent_7591 : ¬ 7591 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7591 (by decide)
theorem exponent_7603 : ¬ 7603 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7603 (by decide)
theorem exponent_7621 : ¬ 7621 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7621 (by decide)
theorem exponent_7639 : ¬ 7639 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7639 (by decide)
theorem exponent_7643 : ¬ 7643 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7643 (by decide)
theorem exponent_7669 : ¬ 7669 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7669 (by decide)
theorem exponent_7673 : ¬ 7673 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7673 (by decide)
theorem exponent_7681 : ¬ 7681 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7681 (by decide)
theorem exponent_7687 : ¬ 7687 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7687 (by decide)
theorem exponent_7691 : ¬ 7691 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7691 (by decide)
theorem exponent_7699 : ¬ 7699 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7699 (by decide)
theorem exponent_7727 : ¬ 7727 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7727 (by decide)
theorem exponent_7741 : ¬ 7741 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7741 (by decide)
theorem exponent_7753 : ¬ 7753 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7753 (by decide)
theorem exponent_7757 : ¬ 7757 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7757 (by decide)
theorem exponent_7759 : ¬ 7759 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7759 (by decide)
theorem exponent_7789 : ¬ 7789 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7789 (by decide)
theorem exponent_7793 : ¬ 7793 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7793 (by decide)
theorem exponent_7817 : ¬ 7817 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7817 (by decide)
theorem exponent_7841 : ¬ 7841 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7841 (by decide)
theorem exponent_7853 : ¬ 7853 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7853 (by decide)
theorem exponent_7867 : ¬ 7867 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7867 (by decide)
theorem exponent_7877 : ¬ 7877 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7877 (by decide)
theorem exponent_7879 : ¬ 7879 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7879 (by decide)
theorem exponent_7901 : ¬ 7901 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7901 (by decide)
theorem exponent_7919 : ¬ 7919 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7919 (by decide)
theorem exponent_7937 : ¬ 7937 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7937 (by decide)
theorem exponent_7951 : ¬ 7951 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7951 (by decide)
theorem exponent_7963 : ¬ 7963 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 7963 (by decide)
def datum000 : Datum :=
  ⟨815, 6301, 5545, 965, prime_6301, exponent_6301, by decide, by decide, by decide⟩
def datum001 : Datum :=
  ⟨816, 6317, 461, 4128, prime_6317, exponent_6317, by decide, by decide, by decide⟩
def datum002 : Datum :=
  ⟨817, 6317, 3261, 3987, prime_6317, exponent_6317, by decide, by decide, by decide⟩
def datum003 : Datum :=
  ⟨818, 6317, 3404, 4519, prime_6317, exponent_6317, by decide, by decide, by decide⟩
def datum004 : Datum :=
  ⟨819, 6329, 620, 2310, prime_6329, exponent_6329, by decide, by decide, by decide⟩
def datum005 : Datum :=
  ⟨820, 6329, 2501, 5063, prime_6329, exponent_6329, by decide, by decide, by decide⟩
def datum006 : Datum :=
  ⟨821, 6329, 3924, 5285, prime_6329, exponent_6329, by decide, by decide, by decide⟩
def datum007 : Datum :=
  ⟨822, 6343, 4183, 3407, prime_6343, exponent_6343, by decide, by decide, by decide⟩
def datum008 : Datum :=
  ⟨823, 6353, 6126, 2685, prime_6353, exponent_6353, by decide, by decide, by decide⟩
def datum009 : Datum :=
  ⟨824, 6361, 422, 4435, prime_6361, exponent_6361, by decide, by decide, by decide⟩
def datum010 : Datum :=
  ⟨825, 6361, 3451, 3863, prime_6361, exponent_6361, by decide, by decide, by decide⟩
def datum011 : Datum :=
  ⟨826, 6361, 5251, 4424, prime_6361, exponent_6361, by decide, by decide, by decide⟩
def datum012 : Datum :=
  ⟨827, 6367, 4830, 5933, prime_6367, exponent_6367, by decide, by decide, by decide⟩
def datum013 : Datum :=
  ⟨828, 6373, 3175, 2611, prime_6373, exponent_6373, by decide, by decide, by decide⟩
def datum014 : Datum :=
  ⟨829, 6389, 1754, 3763, prime_6389, exponent_6389, by decide, by decide, by decide⟩
def datum015 : Datum :=
  ⟨830, 6421, 1217, 6226, prime_6421, exponent_6421, by decide, by decide, by decide⟩
def datum016 : Datum :=
  ⟨831, 6421, 4624, 387, prime_6421, exponent_6421, by decide, by decide, by decide⟩
def datum017 : Datum :=
  ⟨832, 6421, 5438, 6229, prime_6421, exponent_6421, by decide, by decide, by decide⟩
def datum018 : Datum :=
  ⟨833, 6469, 3788, 791, prime_6469, exponent_6469, by decide, by decide, by decide⟩
def datum019 : Datum :=
  ⟨834, 6473, 2355, 4031, prime_6473, exponent_6473, by decide, by decide, by decide⟩
def datum020 : Datum :=
  ⟨835, 6473, 2846, 652, prime_6473, exponent_6473, by decide, by decide, by decide⟩
def datum021 : Datum :=
  ⟨836, 6473, 5784, 1790, prime_6473, exponent_6473, by decide, by decide, by decide⟩
def datum022 : Datum :=
  ⟨837, 6481, 1266, 2230, prime_6481, exponent_6481, by decide, by decide, by decide⟩
def datum023 : Datum :=
  ⟨838, 6481, 3222, 673, prime_6481, exponent_6481, by decide, by decide, by decide⟩
def datum024 : Datum :=
  ⟨839, 6481, 4118, 3578, prime_6481, exponent_6481, by decide, by decide, by decide⟩
def datum025 : Datum :=
  ⟨840, 6491, 6380, 3329, prime_6491, exponent_6491, by decide, by decide, by decide⟩
def datum026 : Datum :=
  ⟨841, 6547, 2556, 4575, prime_6547, exponent_6547, by decide, by decide, by decide⟩
def datum027 : Datum :=
  ⟨842, 6551, 4892, 4599, prime_6551, exponent_6551, by decide, by decide, by decide⟩
def datum028 : Datum :=
  ⟨843, 6553, 97, 4305, prime_6553, exponent_6553, by decide, by decide, by decide⟩
def datum029 : Datum :=
  ⟨844, 6553, 1312, 3312, prime_6553, exponent_6553, by decide, by decide, by decide⟩
def datum030 : Datum :=
  ⟨845, 6553, 6013, 5489, prime_6553, exponent_6553, by decide, by decide, by decide⟩
def datum031 : Datum :=
  ⟨846, 6563, 5425, 6111, prime_6563, exponent_6563, by decide, by decide, by decide⟩
def datum032 : Datum :=
  ⟨847, 6569, 5429, 2047, prime_6569, exponent_6569, by decide, by decide, by decide⟩
def datum033 : Datum :=
  ⟨848, 6577, 3349, 4897, prime_6577, exponent_6577, by decide, by decide, by decide⟩
def datum034 : Datum :=
  ⟨849, 6599, 6159, 5418, prime_6599, exponent_6599, by decide, by decide, by decide⟩
def datum035 : Datum :=
  ⟨850, 6607, 795, 6184, prime_6607, exponent_6607, by decide, by decide, by decide⟩
def datum036 : Datum :=
  ⟨851, 6619, 371, 3468, prime_6619, exponent_6619, by decide, by decide, by decide⟩
def datum037 : Datum :=
  ⟨852, 6619, 1407, 6407, prime_6619, exponent_6619, by decide, by decide, by decide⟩
def datum038 : Datum :=
  ⟨853, 6619, 5113, 3363, prime_6619, exponent_6619, by decide, by decide, by decide⟩
def datum039 : Datum :=
  ⟨854, 6637, 1090, 2492, prime_6637, exponent_6637, by decide, by decide, by decide⟩
def datum040 : Datum :=
  ⟨855, 6653, 345, 1996, prime_6653, exponent_6653, by decide, by decide, by decide⟩
def datum041 : Datum :=
  ⟨856, 6653, 4690, 6532, prime_6653, exponent_6653, by decide, by decide, by decide⟩
def datum042 : Datum :=
  ⟨857, 6653, 5559, 4778, prime_6653, exponent_6653, by decide, by decide, by decide⟩
def datum043 : Datum :=
  ⟨858, 6659, 109, 472, prime_6659, exponent_6659, by decide, by decide, by decide⟩
def datum044 : Datum :=
  ⟨859, 6659, 1082, 741, prime_6659, exponent_6659, by decide, by decide, by decide⟩
def datum045 : Datum :=
  ⟨860, 6659, 6342, 5446, prime_6659, exponent_6659, by decide, by decide, by decide⟩
def datum046 : Datum :=
  ⟨861, 6673, 4470, 3526, prime_6673, exponent_6673, by decide, by decide, by decide⟩
def datum047 : Datum :=
  ⟨862, 6679, 547, 1317, prime_6679, exponent_6679, by decide, by decide, by decide⟩
def datum048 : Datum :=
  ⟨863, 6679, 3091, 6318, prime_6679, exponent_6679, by decide, by decide, by decide⟩
def datum049 : Datum :=
  ⟨864, 6679, 5020, 5723, prime_6679, exponent_6679, by decide, by decide, by decide⟩
def datum050 : Datum :=
  ⟨865, 6689, 566, 2922, prime_6689, exponent_6689, by decide, by decide, by decide⟩
def datum051 : Datum :=
  ⟨866, 6701, 2347, 3007, prime_6701, exponent_6701, by decide, by decide, by decide⟩
def datum052 : Datum :=
  ⟨867, 6701, 2727, 36, prime_6701, exponent_6701, by decide, by decide, by decide⟩
def datum053 : Datum :=
  ⟨868, 6701, 4641, 3658, prime_6701, exponent_6701, by decide, by decide, by decide⟩
def datum054 : Datum :=
  ⟨869, 6703, 2788, 2420, prime_6703, exponent_6703, by decide, by decide, by decide⟩
def datum055 : Datum :=
  ⟨870, 6703, 2952, 1468, prime_6703, exponent_6703, by decide, by decide, by decide⟩
def datum056 : Datum :=
  ⟨871, 6703, 3931, 2815, prime_6703, exponent_6703, by decide, by decide, by decide⟩
def datum057 : Datum :=
  ⟨872, 6709, 2906, 6159, prime_6709, exponent_6709, by decide, by decide, by decide⟩
def datum058 : Datum :=
  ⟨873, 6719, 645, 120, prime_6719, exponent_6719, by decide, by decide, by decide⟩
def datum059 : Datum :=
  ⟨874, 6719, 4341, 1117, prime_6719, exponent_6719, by decide, by decide, by decide⟩
def datum060 : Datum :=
  ⟨875, 6719, 5575, 5482, prime_6719, exponent_6719, by decide, by decide, by decide⟩
def datum061 : Datum :=
  ⟨876, 6761, 1346, 1548, prime_6761, exponent_6761, by decide, by decide, by decide⟩
def datum062 : Datum :=
  ⟨877, 6763, 6266, 6242, prime_6763, exponent_6763, by decide, by decide, by decide⟩
def datum063 : Datum :=
  ⟨878, 6779, 4342, 1764, prime_6779, exponent_6779, by decide, by decide, by decide⟩
def datum064 : Datum :=
  ⟨879, 6781, 3308, 1655, prime_6781, exponent_6781, by decide, by decide, by decide⟩
def datum065 : Datum :=
  ⟨880, 6791, 875, 3200, prime_6791, exponent_6791, by decide, by decide, by decide⟩
def datum066 : Datum :=
  ⟨881, 6791, 2286, 2440, prime_6791, exponent_6791, by decide, by decide, by decide⟩
def datum067 : Datum :=
  ⟨882, 6791, 4420, 1151, prime_6791, exponent_6791, by decide, by decide, by decide⟩
def datum068 : Datum :=
  ⟨883, 6793, 3206, 1222, prime_6793, exponent_6793, by decide, by decide, by decide⟩
def datum069 : Datum :=
  ⟨884, 6803, 2430, 1231, prime_6803, exponent_6803, by decide, by decide, by decide⟩
def datum070 : Datum :=
  ⟨885, 6803, 2997, 2292, prime_6803, exponent_6803, by decide, by decide, by decide⟩
def datum071 : Datum :=
  ⟨886, 6803, 4179, 3280, prime_6803, exponent_6803, by decide, by decide, by decide⟩
def datum072 : Datum :=
  ⟨887, 6827, 2512, 1484, prime_6827, exponent_6827, by decide, by decide, by decide⟩
def datum073 : Datum :=
  ⟨888, 6833, 4509, 5632, prime_6833, exponent_6833, by decide, by decide, by decide⟩
def datum074 : Datum :=
  ⟨889, 6841, 2884, 2451, prime_6841, exponent_6841, by decide, by decide, by decide⟩
def datum075 : Datum :=
  ⟨890, 6857, 3182, 5703, prime_6857, exponent_6857, by decide, by decide, by decide⟩
def datum076 : Datum :=
  ⟨891, 6857, 3551, 5110, prime_6857, exponent_6857, by decide, by decide, by decide⟩
def datum077 : Datum :=
  ⟨892, 6857, 6741, 2901, prime_6857, exponent_6857, by decide, by decide, by decide⟩
def datum078 : Datum :=
  ⟨893, 6863, 2296, 4977, prime_6863, exponent_6863, by decide, by decide, by decide⟩
def datum079 : Datum :=
  ⟨894, 6863, 2930, 4216, prime_6863, exponent_6863, by decide, by decide, by decide⟩
def datum080 : Datum :=
  ⟨895, 6863, 3694, 4533, prime_6863, exponent_6863, by decide, by decide, by decide⟩
def datum081 : Datum :=
  ⟨896, 6871, 1535, 1396, prime_6871, exponent_6871, by decide, by decide, by decide⟩
def datum082 : Datum :=
  ⟨897, 6871, 4394, 6482, prime_6871, exponent_6871, by decide, by decide, by decide⟩
def datum083 : Datum :=
  ⟨898, 6871, 6146, 5864, prime_6871, exponent_6871, by decide, by decide, by decide⟩
def datum084 : Datum :=
  ⟨899, 6947, 1616, 6277, prime_6947, exponent_6947, by decide, by decide, by decide⟩
def datum085 : Datum :=
  ⟨900, 6947, 1656, 326, prime_6947, exponent_6947, by decide, by decide, by decide⟩
def datum086 : Datum :=
  ⟨901, 6947, 3247, 344, prime_6947, exponent_6947, by decide, by decide, by decide⟩
def datum087 : Datum :=
  ⟨902, 6961, 5427, 2955, prime_6961, exponent_6961, by decide, by decide, by decide⟩
def datum088 : Datum :=
  ⟨903, 6967, 10, 2884, prime_6967, exponent_6967, by decide, by decide, by decide⟩
def datum089 : Datum :=
  ⟨904, 6977, 3030, 4667, prime_6977, exponent_6977, by decide, by decide, by decide⟩
def datum090 : Datum :=
  ⟨905, 6983, 2543, 1502, prime_6983, exponent_6983, by decide, by decide, by decide⟩
def datum091 : Datum :=
  ⟨906, 6991, 2246, 6882, prime_6991, exponent_6991, by decide, by decide, by decide⟩
def datum092 : Datum :=
  ⟨907, 6997, 2955, 1996, prime_6997, exponent_6997, by decide, by decide, by decide⟩
def datum093 : Datum :=
  ⟨908, 7001, 1452, 4186, prime_7001, exponent_7001, by decide, by decide, by decide⟩
def datum094 : Datum :=
  ⟨909, 7019, 6806, 385, prime_7019, exponent_7019, by decide, by decide, by decide⟩
def datum095 : Datum :=
  ⟨910, 7039, 5365, 2259, prime_7039, exponent_7039, by decide, by decide, by decide⟩
def datum096 : Datum :=
  ⟨911, 7057, 1327, 738, prime_7057, exponent_7057, by decide, by decide, by decide⟩
def datum097 : Datum :=
  ⟨912, 7057, 4434, 1486, prime_7057, exponent_7057, by decide, by decide, by decide⟩
def datum098 : Datum :=
  ⟨913, 7057, 4666, 4833, prime_7057, exponent_7057, by decide, by decide, by decide⟩
def datum099 : Datum :=
  ⟨914, 7069, 6695, 4459, prime_7069, exponent_7069, by decide, by decide, by decide⟩
def datum100 : Datum :=
  ⟨915, 7079, 4680, 3085, prime_7079, exponent_7079, by decide, by decide, by decide⟩
def datum101 : Datum :=
  ⟨916, 7103, 6708, 598, prime_7103, exponent_7103, by decide, by decide, by decide⟩
def datum102 : Datum :=
  ⟨917, 7109, 4545, 324, prime_7109, exponent_7109, by decide, by decide, by decide⟩
def datum103 : Datum :=
  ⟨918, 7121, 3126, 5962, prime_7121, exponent_7121, by decide, by decide, by decide⟩
def datum104 : Datum :=
  ⟨919, 7127, 555, 921, prime_7127, exponent_7127, by decide, by decide, by decide⟩
def datum105 : Datum :=
  ⟨920, 7129, 370, 3766, prime_7129, exponent_7129, by decide, by decide, by decide⟩
def datum106 : Datum :=
  ⟨921, 7151, 3080, 1899, prime_7151, exponent_7151, by decide, by decide, by decide⟩
def datum107 : Datum :=
  ⟨922, 7177, 1483, 6135, prime_7177, exponent_7177, by decide, by decide, by decide⟩
def datum108 : Datum :=
  ⟨923, 7177, 2779, 2332, prime_7177, exponent_7177, by decide, by decide, by decide⟩
def datum109 : Datum :=
  ⟨924, 7177, 6595, 5887, prime_7177, exponent_7177, by decide, by decide, by decide⟩
def datum110 : Datum :=
  ⟨925, 7187, 2048, 811, prime_7187, exponent_7187, by decide, by decide, by decide⟩
def datum111 : Datum :=
  ⟨926, 7193, 279, 607, prime_7193, exponent_7193, by decide, by decide, by decide⟩
def datum112 : Datum :=
  ⟨927, 7193, 6891, 2493, prime_7193, exponent_7193, by decide, by decide, by decide⟩
def datum113 : Datum :=
  ⟨928, 7193, 7138, 4093, prime_7193, exponent_7193, by decide, by decide, by decide⟩
def datum114 : Datum :=
  ⟨929, 7207, 3173, 6858, prime_7207, exponent_7207, by decide, by decide, by decide⟩
def datum115 : Datum :=
  ⟨930, 7219, 3567, 4866, prime_7219, exponent_7219, by decide, by decide, by decide⟩
def datum116 : Datum :=
  ⟨931, 7237, 5543, 1172, prime_7237, exponent_7237, by decide, by decide, by decide⟩
def datum117 : Datum :=
  ⟨932, 7243, 1378, 1594, prime_7243, exponent_7243, by decide, by decide, by decide⟩
def datum118 : Datum :=
  ⟨933, 7283, 1429, 4337, prime_7283, exponent_7283, by decide, by decide, by decide⟩
def datum119 : Datum :=
  ⟨934, 7283, 2250, 3923, prime_7283, exponent_7283, by decide, by decide, by decide⟩
def datum120 : Datum :=
  ⟨935, 7283, 7147, 6306, prime_7283, exponent_7283, by decide, by decide, by decide⟩
def datum121 : Datum :=
  ⟨936, 7297, 4452, 2753, prime_7297, exponent_7297, by decide, by decide, by decide⟩
def datum122 : Datum :=
  ⟨937, 7307, 4689, 3224, prime_7307, exponent_7307, by decide, by decide, by decide⟩
def datum123 : Datum :=
  ⟨938, 7309, 2744, 7160, prime_7309, exponent_7309, by decide, by decide, by decide⟩
def datum124 : Datum :=
  ⟨939, 7331, 4924, 3422, prime_7331, exponent_7331, by decide, by decide, by decide⟩
def datum125 : Datum :=
  ⟨940, 7331, 5492, 2052, prime_7331, exponent_7331, by decide, by decide, by decide⟩
def datum126 : Datum :=
  ⟨941, 7331, 6322, 1857, prime_7331, exponent_7331, by decide, by decide, by decide⟩
def datum127 : Datum :=
  ⟨942, 7349, 1352, 3124, prime_7349, exponent_7349, by decide, by decide, by decide⟩
def datum128 : Datum :=
  ⟨943, 7351, 3641, 1503, prime_7351, exponent_7351, by decide, by decide, by decide⟩
def datum129 : Datum :=
  ⟨944, 7369, 374, 2882, prime_7369, exponent_7369, by decide, by decide, by decide⟩
def datum130 : Datum :=
  ⟨945, 7369, 3992, 4513, prime_7369, exponent_7369, by decide, by decide, by decide⟩
def datum131 : Datum :=
  ⟨946, 7369, 4098, 7343, prime_7369, exponent_7369, by decide, by decide, by decide⟩
def datum132 : Datum :=
  ⟨947, 7393, 6018, 881, prime_7393, exponent_7393, by decide, by decide, by decide⟩
def datum133 : Datum :=
  ⟨948, 7411, 715, 4289, prime_7411, exponent_7411, by decide, by decide, by decide⟩
def datum134 : Datum :=
  ⟨949, 7433, 5888, 5415, prime_7433, exponent_7433, by decide, by decide, by decide⟩
def datum135 : Datum :=
  ⟨950, 7457, 295, 7103, prime_7457, exponent_7457, by decide, by decide, by decide⟩
def datum136 : Datum :=
  ⟨951, 7459, 3549, 755, prime_7459, exponent_7459, by decide, by decide, by decide⟩
def datum137 : Datum :=
  ⟨952, 7477, 3475, 5416, prime_7477, exponent_7477, by decide, by decide, by decide⟩
def datum138 : Datum :=
  ⟨953, 7477, 4839, 6321, prime_7477, exponent_7477, by decide, by decide, by decide⟩
def datum139 : Datum :=
  ⟨954, 7477, 5060, 3217, prime_7477, exponent_7477, by decide, by decide, by decide⟩
def datum140 : Datum :=
  ⟨955, 7481, 6759, 6550, prime_7481, exponent_7481, by decide, by decide, by decide⟩
def datum141 : Datum :=
  ⟨956, 7487, 2118, 5299, prime_7487, exponent_7487, by decide, by decide, by decide⟩
def datum142 : Datum :=
  ⟨957, 7487, 2938, 1859, prime_7487, exponent_7487, by decide, by decide, by decide⟩
def datum143 : Datum :=
  ⟨958, 7487, 3738, 329, prime_7487, exponent_7487, by decide, by decide, by decide⟩
def datum144 : Datum :=
  ⟨959, 7523, 3281, 95, prime_7523, exponent_7523, by decide, by decide, by decide⟩
def datum145 : Datum :=
  ⟨960, 7547, 5818, 6097, prime_7547, exponent_7547, by decide, by decide, by decide⟩
def datum146 : Datum :=
  ⟨961, 7549, 6115, 1797, prime_7549, exponent_7549, by decide, by decide, by decide⟩
def datum147 : Datum :=
  ⟨962, 7561, 574, 4235, prime_7561, exponent_7561, by decide, by decide, by decide⟩
def datum148 : Datum :=
  ⟨963, 7573, 1169, 941, prime_7573, exponent_7573, by decide, by decide, by decide⟩
def datum149 : Datum :=
  ⟨964, 7573, 4228, 1305, prime_7573, exponent_7573, by decide, by decide, by decide⟩
def datum150 : Datum :=
  ⟨965, 7573, 7445, 5327, prime_7573, exponent_7573, by decide, by decide, by decide⟩
def datum151 : Datum :=
  ⟨966, 7577, 163, 5770, prime_7577, exponent_7577, by decide, by decide, by decide⟩
def datum152 : Datum :=
  ⟨967, 7589, 2886, 5426, prime_7589, exponent_7589, by decide, by decide, by decide⟩
def datum153 : Datum :=
  ⟨968, 7589, 4217, 5516, prime_7589, exponent_7589, by decide, by decide, by decide⟩
def datum154 : Datum :=
  ⟨969, 7589, 7211, 4236, prime_7589, exponent_7589, by decide, by decide, by decide⟩
def datum155 : Datum :=
  ⟨970, 7591, 7586, 1560, prime_7591, exponent_7591, by decide, by decide, by decide⟩
def datum156 : Datum :=
  ⟨971, 7603, 4378, 2484, prime_7603, exponent_7603, by decide, by decide, by decide⟩
def datum157 : Datum :=
  ⟨972, 7621, 5379, 1650, prime_7621, exponent_7621, by decide, by decide, by decide⟩
def datum158 : Datum :=
  ⟨973, 7621, 6918, 546, prime_7621, exponent_7621, by decide, by decide, by decide⟩
def datum159 : Datum :=
  ⟨974, 7621, 7137, 5425, prime_7621, exponent_7621, by decide, by decide, by decide⟩
def datum160 : Datum :=
  ⟨975, 7639, 166, 7126, prime_7639, exponent_7639, by decide, by decide, by decide⟩
def datum161 : Datum :=
  ⟨976, 7643, 4989, 1996, prime_7643, exponent_7643, by decide, by decide, by decide⟩
def datum162 : Datum :=
  ⟨977, 7643, 6210, 5946, prime_7643, exponent_7643, by decide, by decide, by decide⟩
def datum163 : Datum :=
  ⟨978, 7643, 7598, 7344, prime_7643, exponent_7643, by decide, by decide, by decide⟩
def datum164 : Datum :=
  ⟨979, 7669, 1785, 3046, prime_7669, exponent_7669, by decide, by decide, by decide⟩
def datum165 : Datum :=
  ⟨980, 7673, 6006, 2918, prime_7673, exponent_7673, by decide, by decide, by decide⟩
def datum166 : Datum :=
  ⟨981, 7681, 6709, 7032, prime_7681, exponent_7681, by decide, by decide, by decide⟩
def datum167 : Datum :=
  ⟨982, 7687, 5664, 3433, prime_7687, exponent_7687, by decide, by decide, by decide⟩
def datum168 : Datum :=
  ⟨983, 7691, 3517, 80, prime_7691, exponent_7691, by decide, by decide, by decide⟩
def datum169 : Datum :=
  ⟨984, 7699, 862, 142, prime_7699, exponent_7699, by decide, by decide, by decide⟩
def datum170 : Datum :=
  ⟨985, 7699, 1220, 2731, prime_7699, exponent_7699, by decide, by decide, by decide⟩
def datum171 : Datum :=
  ⟨986, 7699, 4192, 4826, prime_7699, exponent_7699, by decide, by decide, by decide⟩
def datum172 : Datum :=
  ⟨987, 7727, 2632, 7083, prime_7727, exponent_7727, by decide, by decide, by decide⟩
def datum173 : Datum :=
  ⟨988, 7727, 6783, 5136, prime_7727, exponent_7727, by decide, by decide, by decide⟩
def datum174 : Datum :=
  ⟨989, 7727, 7280, 3235, prime_7727, exponent_7727, by decide, by decide, by decide⟩
def datum175 : Datum :=
  ⟨990, 7741, 3205, 2336, prime_7741, exponent_7741, by decide, by decide, by decide⟩
def datum176 : Datum :=
  ⟨991, 7741, 3620, 6753, prime_7741, exponent_7741, by decide, by decide, by decide⟩
def datum177 : Datum :=
  ⟨992, 7741, 3637, 6393, prime_7741, exponent_7741, by decide, by decide, by decide⟩
def datum178 : Datum :=
  ⟨993, 7753, 4962, 2008, prime_7753, exponent_7753, by decide, by decide, by decide⟩
def datum179 : Datum :=
  ⟨994, 7757, 207, 4178, prime_7757, exponent_7757, by decide, by decide, by decide⟩
def datum180 : Datum :=
  ⟨995, 7759, 2900, 1273, prime_7759, exponent_7759, by decide, by decide, by decide⟩
def datum181 : Datum :=
  ⟨996, 7789, 298, 4100, prime_7789, exponent_7789, by decide, by decide, by decide⟩
def datum182 : Datum :=
  ⟨997, 7793, 5156, 6414, prime_7793, exponent_7793, by decide, by decide, by decide⟩
def datum183 : Datum :=
  ⟨998, 7793, 7656, 2886, prime_7793, exponent_7793, by decide, by decide, by decide⟩
def datum184 : Datum :=
  ⟨999, 7793, 7703, 6286, prime_7793, exponent_7793, by decide, by decide, by decide⟩
def datum185 : Datum :=
  ⟨1000, 7817, 2050, 3030, prime_7817, exponent_7817, by decide, by decide, by decide⟩
def datum186 : Datum :=
  ⟨1001, 7841, 6621, 7629, prime_7841, exponent_7841, by decide, by decide, by decide⟩
def datum187 : Datum :=
  ⟨1002, 7853, 3461, 1912, prime_7853, exponent_7853, by decide, by decide, by decide⟩
def datum188 : Datum :=
  ⟨1003, 7853, 5866, 1251, prime_7853, exponent_7853, by decide, by decide, by decide⟩
def datum189 : Datum :=
  ⟨1004, 7853, 7812, 4690, prime_7853, exponent_7853, by decide, by decide, by decide⟩
def datum190 : Datum :=
  ⟨1005, 7867, 4335, 1079, prime_7867, exponent_7867, by decide, by decide, by decide⟩
def datum191 : Datum :=
  ⟨1006, 7877, 3760, 4813, prime_7877, exponent_7877, by decide, by decide, by decide⟩
def datum192 : Datum :=
  ⟨1007, 7879, 420, 2242, prime_7879, exponent_7879, by decide, by decide, by decide⟩
def datum193 : Datum :=
  ⟨1008, 7879, 4426, 3120, prime_7879, exponent_7879, by decide, by decide, by decide⟩
def datum194 : Datum :=
  ⟨1009, 7879, 6377, 2517, prime_7879, exponent_7879, by decide, by decide, by decide⟩
def datum195 : Datum :=
  ⟨1010, 7901, 5333, 7391, prime_7901, exponent_7901, by decide, by decide, by decide⟩
def datum196 : Datum :=
  ⟨1011, 7919, 6402, 808, prime_7919, exponent_7919, by decide, by decide, by decide⟩
def datum197 : Datum :=
  ⟨1012, 7937, 4821, 5567, prime_7937, exponent_7937, by decide, by decide, by decide⟩
def datum198 : Datum :=
  ⟨1013, 7951, 565, 5413, prime_7951, exponent_7951, by decide, by decide, by decide⟩
def datum199 : Datum :=
  ⟨1014, 7963, 4905, 183, prime_7963, exponent_7963, by decide, by decide, by decide⟩

noncomputable def prime000 : HeightOneSpectrum (𝓞 K28Cubic.K) := datum000.primeIdeal
#print axioms Elkies28.K28R004.prime000

end Elkies28.K28R004
