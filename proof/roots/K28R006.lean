import K28RootDatum
import pratt.K28P001

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28R006
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28RootDatum
open Elkies28.K28GlobalPrime
open Elkies28.K28PrimeThree
theorem prime_9941 : Nat.Prime 9941 := Elkies28.PrattData.prime_9941
theorem prime_9949 : Nat.Prime 9949 := Elkies28.PrattData.prime_9949
theorem prime_9967 : Nat.Prime 9967 := Elkies28.PrattData.prime_9967
theorem prime_9973 : Nat.Prime 9973 := Elkies28.PrattData.prime_9973
theorem prime_10007 : Nat.Prime 10007 := Elkies28.PrattData.prime_10007
theorem prime_10009 : Nat.Prime 10009 := Elkies28.PrattData.prime_10009
theorem prime_10061 : Nat.Prime 10061 := Elkies28.PrattData.prime_10061
theorem prime_10067 : Nat.Prime 10067 := Elkies28.PrattData.prime_10067
theorem prime_10079 : Nat.Prime 10079 := Elkies28.PrattData.prime_10079
theorem prime_10091 : Nat.Prime 10091 := Elkies28.PrattData.prime_10091
theorem prime_10103 : Nat.Prime 10103 := Elkies28.PrattData.prime_10103
theorem prime_10133 : Nat.Prime 10133 := Elkies28.PrattData.prime_10133
theorem prime_10139 : Nat.Prime 10139 := Elkies28.PrattData.prime_10139
theorem prime_10141 : Nat.Prime 10141 := Elkies28.PrattData.prime_10141
theorem prime_10151 : Nat.Prime 10151 := Elkies28.PrattData.prime_10151
theorem prime_10163 : Nat.Prime 10163 := Elkies28.PrattData.prime_10163
theorem prime_10169 : Nat.Prime 10169 := Elkies28.PrattData.prime_10169
theorem prime_10177 : Nat.Prime 10177 := Elkies28.PrattData.prime_10177
theorem prime_10193 : Nat.Prime 10193 := Elkies28.PrattData.prime_10193
theorem prime_10247 : Nat.Prime 10247 := Elkies28.PrattData.prime_10247
theorem prime_10253 : Nat.Prime 10253 := Elkies28.PrattData.prime_10253
theorem prime_10259 : Nat.Prime 10259 := Elkies28.PrattData.prime_10259
theorem prime_10267 : Nat.Prime 10267 := Elkies28.PrattData.prime_10267
theorem prime_10273 : Nat.Prime 10273 := Elkies28.PrattData.prime_10273
theorem prime_10289 : Nat.Prime 10289 := Elkies28.PrattData.prime_10289
theorem prime_10301 : Nat.Prime 10301 := Elkies28.PrattData.prime_10301
theorem prime_10313 : Nat.Prime 10313 := Elkies28.PrattData.prime_10313
theorem prime_10321 : Nat.Prime 10321 := Elkies28.PrattData.prime_10321
theorem prime_10331 : Nat.Prime 10331 := Elkies28.PrattData.prime_10331
theorem prime_10333 : Nat.Prime 10333 := Elkies28.PrattData.prime_10333
theorem prime_10357 : Nat.Prime 10357 := Elkies28.PrattData.prime_10357
theorem prime_10391 : Nat.Prime 10391 := Elkies28.PrattData.prime_10391
theorem prime_10399 : Nat.Prime 10399 := Elkies28.PrattData.prime_10399
theorem prime_10427 : Nat.Prime 10427 := Elkies28.PrattData.prime_10427
theorem prime_10429 : Nat.Prime 10429 := Elkies28.PrattData.prime_10429
theorem prime_10433 : Nat.Prime 10433 := Elkies28.PrattData.prime_10433
theorem prime_10457 : Nat.Prime 10457 := Elkies28.PrattData.prime_10457
theorem prime_10463 : Nat.Prime 10463 := Elkies28.PrattData.prime_10463
theorem prime_10477 : Nat.Prime 10477 := Elkies28.PrattData.prime_10477
theorem prime_10487 : Nat.Prime 10487 := Elkies28.PrattData.prime_10487
theorem prime_10499 : Nat.Prime 10499 := Elkies28.PrattData.prime_10499
theorem prime_10501 : Nat.Prime 10501 := Elkies28.PrattData.prime_10501
theorem prime_10513 : Nat.Prime 10513 := Elkies28.PrattData.prime_10513
theorem prime_10559 : Nat.Prime 10559 := Elkies28.PrattData.prime_10559
theorem prime_10589 : Nat.Prime 10589 := Elkies28.PrattData.prime_10589
theorem prime_10607 : Nat.Prime 10607 := Elkies28.PrattData.prime_10607
theorem prime_10613 : Nat.Prime 10613 := Elkies28.PrattData.prime_10613
theorem prime_10631 : Nat.Prime 10631 := Elkies28.PrattData.prime_10631
theorem prime_10651 : Nat.Prime 10651 := Elkies28.PrattData.prime_10651
theorem prime_10657 : Nat.Prime 10657 := Elkies28.PrattData.prime_10657
theorem prime_10663 : Nat.Prime 10663 := Elkies28.PrattData.prime_10663
theorem prime_10667 : Nat.Prime 10667 := Elkies28.PrattData.prime_10667
theorem prime_10687 : Nat.Prime 10687 := Elkies28.PrattData.prime_10687
theorem prime_10691 : Nat.Prime 10691 := Elkies28.PrattData.prime_10691
theorem prime_10709 : Nat.Prime 10709 := Elkies28.PrattData.prime_10709
theorem prime_10711 : Nat.Prime 10711 := Elkies28.PrattData.prime_10711
theorem prime_10723 : Nat.Prime 10723 := Elkies28.PrattData.prime_10723
theorem prime_10729 : Nat.Prime 10729 := Elkies28.PrattData.prime_10729
theorem prime_10733 : Nat.Prime 10733 := Elkies28.PrattData.prime_10733
theorem prime_10753 : Nat.Prime 10753 := Elkies28.PrattData.prime_10753
theorem prime_10771 : Nat.Prime 10771 := Elkies28.PrattData.prime_10771
theorem prime_10789 : Nat.Prime 10789 := Elkies28.PrattData.prime_10789
theorem prime_10831 : Nat.Prime 10831 := Elkies28.PrattData.prime_10831
theorem prime_10837 : Nat.Prime 10837 := Elkies28.PrattData.prime_10837
theorem prime_10847 : Nat.Prime 10847 := Elkies28.PrattData.prime_10847
theorem prime_10853 : Nat.Prime 10853 := Elkies28.PrattData.prime_10853
theorem prime_10859 : Nat.Prime 10859 := Elkies28.PrattData.prime_10859
theorem prime_10867 : Nat.Prime 10867 := Elkies28.PrattData.prime_10867
theorem prime_10889 : Nat.Prime 10889 := Elkies28.PrattData.prime_10889
theorem prime_10891 : Nat.Prime 10891 := Elkies28.PrattData.prime_10891
theorem prime_10903 : Nat.Prime 10903 := Elkies28.PrattData.prime_10903
theorem prime_10949 : Nat.Prime 10949 := Elkies28.PrattData.prime_10949
theorem prime_10957 : Nat.Prime 10957 := Elkies28.PrattData.prime_10957
theorem prime_10987 : Nat.Prime 10987 := Elkies28.PrattData.prime_10987
theorem prime_11003 : Nat.Prime 11003 := Elkies28.PrattData.prime_11003
theorem prime_11027 : Nat.Prime 11027 := Elkies28.PrattData.prime_11027
theorem prime_11057 : Nat.Prime 11057 := Elkies28.PrattData.prime_11057
theorem prime_11059 : Nat.Prime 11059 := Elkies28.PrattData.prime_11059
theorem prime_11069 : Nat.Prime 11069 := Elkies28.PrattData.prime_11069
theorem prime_11071 : Nat.Prime 11071 := Elkies28.PrattData.prime_11071
theorem prime_11083 : Nat.Prime 11083 := Elkies28.PrattData.prime_11083
theorem prime_11113 : Nat.Prime 11113 := Elkies28.PrattData.prime_11113
theorem prime_11131 : Nat.Prime 11131 := Elkies28.PrattData.prime_11131
theorem prime_11159 : Nat.Prime 11159 := Elkies28.PrattData.prime_11159
theorem prime_11161 : Nat.Prime 11161 := Elkies28.PrattData.prime_11161
theorem prime_11171 : Nat.Prime 11171 := Elkies28.PrattData.prime_11171
theorem prime_11173 : Nat.Prime 11173 := Elkies28.PrattData.prime_11173
theorem prime_11197 : Nat.Prime 11197 := Elkies28.PrattData.prime_11197
theorem prime_11213 : Nat.Prime 11213 := Elkies28.PrattData.prime_11213
theorem prime_11239 : Nat.Prime 11239 := Elkies28.PrattData.prime_11239
theorem prime_11243 : Nat.Prime 11243 := Elkies28.PrattData.prime_11243
theorem prime_11273 : Nat.Prime 11273 := Elkies28.PrattData.prime_11273
theorem prime_11287 : Nat.Prime 11287 := Elkies28.PrattData.prime_11287
theorem prime_11299 : Nat.Prime 11299 := Elkies28.PrattData.prime_11299
theorem prime_11311 : Nat.Prime 11311 := Elkies28.PrattData.prime_11311
theorem prime_11317 : Nat.Prime 11317 := Elkies28.PrattData.prime_11317
theorem prime_11321 : Nat.Prime 11321 := Elkies28.PrattData.prime_11321
theorem prime_11351 : Nat.Prime 11351 := Elkies28.PrattData.prime_11351
theorem prime_11353 : Nat.Prime 11353 := Elkies28.PrattData.prime_11353
theorem prime_11369 : Nat.Prime 11369 := Elkies28.PrattData.prime_11369
theorem prime_11423 : Nat.Prime 11423 := Elkies28.PrattData.prime_11423
theorem prime_11437 : Nat.Prime 11437 := Elkies28.PrattData.prime_11437
theorem prime_11447 : Nat.Prime 11447 := Elkies28.PrattData.prime_11447
theorem prime_11467 : Nat.Prime 11467 := Elkies28.PrattData.prime_11467
theorem prime_11471 : Nat.Prime 11471 := Elkies28.PrattData.prime_11471
theorem prime_11491 : Nat.Prime 11491 := Elkies28.PrattData.prime_11491
theorem prime_11497 : Nat.Prime 11497 := Elkies28.PrattData.prime_11497
theorem prime_11503 : Nat.Prime 11503 := Elkies28.PrattData.prime_11503
theorem prime_11519 : Nat.Prime 11519 := Elkies28.PrattData.prime_11519
theorem prime_11527 : Nat.Prime 11527 := Elkies28.PrattData.prime_11527
theorem prime_11551 : Nat.Prime 11551 := Elkies28.PrattData.prime_11551
theorem prime_11579 : Nat.Prime 11579 := Elkies28.PrattData.prime_11579
theorem prime_11587 : Nat.Prime 11587 := Elkies28.PrattData.prime_11587
theorem prime_11593 : Nat.Prime 11593 := Elkies28.PrattData.prime_11593
theorem prime_11597 : Nat.Prime 11597 := Elkies28.PrattData.prime_11597
theorem prime_11617 : Nat.Prime 11617 := Elkies28.PrattData.prime_11617
theorem prime_11621 : Nat.Prime 11621 := Elkies28.PrattData.prime_11621
theorem prime_11633 : Nat.Prime 11633 := Elkies28.PrattData.prime_11633
theorem prime_11657 : Nat.Prime 11657 := Elkies28.PrattData.prime_11657
theorem prime_11681 : Nat.Prime 11681 := Elkies28.PrattData.prime_11681
theorem prime_11689 : Nat.Prime 11689 := Elkies28.PrattData.prime_11689
theorem prime_11701 : Nat.Prime 11701 := Elkies28.PrattData.prime_11701
theorem prime_11719 : Nat.Prime 11719 := Elkies28.PrattData.prime_11719
theorem prime_11743 : Nat.Prime 11743 := Elkies28.PrattData.prime_11743
theorem prime_11777 : Nat.Prime 11777 := Elkies28.PrattData.prime_11777
theorem prime_11783 : Nat.Prime 11783 := Elkies28.PrattData.prime_11783
theorem prime_11789 : Nat.Prime 11789 := Elkies28.PrattData.prime_11789
theorem prime_11807 : Nat.Prime 11807 := Elkies28.PrattData.prime_11807
theorem prime_11813 : Nat.Prime 11813 := Elkies28.PrattData.prime_11813
theorem prime_11827 : Nat.Prime 11827 := Elkies28.PrattData.prime_11827
theorem prime_11831 : Nat.Prime 11831 := Elkies28.PrattData.prime_11831
theorem prime_11833 : Nat.Prime 11833 := Elkies28.PrattData.prime_11833
theorem prime_11839 : Nat.Prime 11839 := Elkies28.PrattData.prime_11839
theorem prime_11863 : Nat.Prime 11863 := Elkies28.PrattData.prime_11863
theorem prime_11867 : Nat.Prime 11867 := Elkies28.PrattData.prime_11867
theorem prime_11887 : Nat.Prime 11887 := Elkies28.PrattData.prime_11887
theorem prime_11897 : Nat.Prime 11897 := Elkies28.PrattData.prime_11897
theorem prime_11903 : Nat.Prime 11903 := Elkies28.PrattData.prime_11903
theorem prime_11909 : Nat.Prime 11909 := Elkies28.PrattData.prime_11909
theorem prime_11933 : Nat.Prime 11933 := Elkies28.PrattData.prime_11933
theorem prime_11939 : Nat.Prime 11939 := Elkies28.PrattData.prime_11939
theorem exponent_9941 : ¬ 9941 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 9941 (by decide)
theorem exponent_9949 : ¬ 9949 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 9949 (by decide)
theorem exponent_9967 : ¬ 9967 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 9967 (by decide)
theorem exponent_9973 : ¬ 9973 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 9973 (by decide)
theorem exponent_10007 : ¬ 10007 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10007 (by decide)
theorem exponent_10009 : ¬ 10009 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10009 (by decide)
theorem exponent_10061 : ¬ 10061 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10061 (by decide)
theorem exponent_10067 : ¬ 10067 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10067 (by decide)
theorem exponent_10079 : ¬ 10079 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10079 (by decide)
theorem exponent_10091 : ¬ 10091 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10091 (by decide)
theorem exponent_10103 : ¬ 10103 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10103 (by decide)
theorem exponent_10133 : ¬ 10133 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10133 (by decide)
theorem exponent_10139 : ¬ 10139 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10139 (by decide)
theorem exponent_10141 : ¬ 10141 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10141 (by decide)
theorem exponent_10151 : ¬ 10151 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10151 (by decide)
theorem exponent_10163 : ¬ 10163 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10163 (by decide)
theorem exponent_10169 : ¬ 10169 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10169 (by decide)
theorem exponent_10177 : ¬ 10177 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10177 (by decide)
theorem exponent_10193 : ¬ 10193 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10193 (by decide)
theorem exponent_10247 : ¬ 10247 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10247 (by decide)
theorem exponent_10253 : ¬ 10253 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10253 (by decide)
theorem exponent_10259 : ¬ 10259 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10259 (by decide)
theorem exponent_10267 : ¬ 10267 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10267 (by decide)
theorem exponent_10273 : ¬ 10273 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10273 (by decide)
theorem exponent_10289 : ¬ 10289 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10289 (by decide)
theorem exponent_10301 : ¬ 10301 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10301 (by decide)
theorem exponent_10313 : ¬ 10313 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10313 (by decide)
theorem exponent_10321 : ¬ 10321 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10321 (by decide)
theorem exponent_10331 : ¬ 10331 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10331 (by decide)
theorem exponent_10333 : ¬ 10333 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10333 (by decide)
theorem exponent_10357 : ¬ 10357 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10357 (by decide)
theorem exponent_10391 : ¬ 10391 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10391 (by decide)
theorem exponent_10399 : ¬ 10399 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10399 (by decide)
theorem exponent_10427 : ¬ 10427 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10427 (by decide)
theorem exponent_10429 : ¬ 10429 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10429 (by decide)
theorem exponent_10433 : ¬ 10433 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10433 (by decide)
theorem exponent_10457 : ¬ 10457 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10457 (by decide)
theorem exponent_10463 : ¬ 10463 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10463 (by decide)
theorem exponent_10477 : ¬ 10477 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10477 (by decide)
theorem exponent_10487 : ¬ 10487 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10487 (by decide)
theorem exponent_10499 : ¬ 10499 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10499 (by decide)
theorem exponent_10501 : ¬ 10501 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10501 (by decide)
theorem exponent_10513 : ¬ 10513 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10513 (by decide)
theorem exponent_10559 : ¬ 10559 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10559 (by decide)
theorem exponent_10589 : ¬ 10589 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10589 (by decide)
theorem exponent_10607 : ¬ 10607 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10607 (by decide)
theorem exponent_10613 : ¬ 10613 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10613 (by decide)
theorem exponent_10631 : ¬ 10631 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10631 (by decide)
theorem exponent_10651 : ¬ 10651 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10651 (by decide)
theorem exponent_10657 : ¬ 10657 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10657 (by decide)
theorem exponent_10663 : ¬ 10663 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10663 (by decide)
theorem exponent_10667 : ¬ 10667 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10667 (by decide)
theorem exponent_10687 : ¬ 10687 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10687 (by decide)
theorem exponent_10691 : ¬ 10691 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10691 (by decide)
theorem exponent_10709 : ¬ 10709 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10709 (by decide)
theorem exponent_10711 : ¬ 10711 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10711 (by decide)
theorem exponent_10723 : ¬ 10723 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10723 (by decide)
theorem exponent_10729 : ¬ 10729 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10729 (by decide)
theorem exponent_10733 : ¬ 10733 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10733 (by decide)
theorem exponent_10753 : ¬ 10753 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10753 (by decide)
theorem exponent_10771 : ¬ 10771 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10771 (by decide)
theorem exponent_10789 : ¬ 10789 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10789 (by decide)
theorem exponent_10831 : ¬ 10831 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10831 (by decide)
theorem exponent_10837 : ¬ 10837 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10837 (by decide)
theorem exponent_10847 : ¬ 10847 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10847 (by decide)
theorem exponent_10853 : ¬ 10853 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10853 (by decide)
theorem exponent_10859 : ¬ 10859 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10859 (by decide)
theorem exponent_10867 : ¬ 10867 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10867 (by decide)
theorem exponent_10889 : ¬ 10889 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10889 (by decide)
theorem exponent_10891 : ¬ 10891 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10891 (by decide)
theorem exponent_10903 : ¬ 10903 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10903 (by decide)
theorem exponent_10949 : ¬ 10949 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10949 (by decide)
theorem exponent_10957 : ¬ 10957 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10957 (by decide)
theorem exponent_10987 : ¬ 10987 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 10987 (by decide)
theorem exponent_11003 : ¬ 11003 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11003 (by decide)
theorem exponent_11027 : ¬ 11027 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11027 (by decide)
theorem exponent_11057 : ¬ 11057 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11057 (by decide)
theorem exponent_11059 : ¬ 11059 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11059 (by decide)
theorem exponent_11069 : ¬ 11069 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11069 (by decide)
theorem exponent_11071 : ¬ 11071 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11071 (by decide)
theorem exponent_11083 : ¬ 11083 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11083 (by decide)
theorem exponent_11113 : ¬ 11113 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11113 (by decide)
theorem exponent_11131 : ¬ 11131 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11131 (by decide)
theorem exponent_11159 : ¬ 11159 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11159 (by decide)
theorem exponent_11161 : ¬ 11161 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11161 (by decide)
theorem exponent_11171 : ¬ 11171 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11171 (by decide)
theorem exponent_11173 : ¬ 11173 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11173 (by decide)
theorem exponent_11197 : ¬ 11197 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11197 (by decide)
theorem exponent_11213 : ¬ 11213 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11213 (by decide)
theorem exponent_11239 : ¬ 11239 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11239 (by decide)
theorem exponent_11243 : ¬ 11243 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11243 (by decide)
theorem exponent_11273 : ¬ 11273 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11273 (by decide)
theorem exponent_11287 : ¬ 11287 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11287 (by decide)
theorem exponent_11299 : ¬ 11299 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11299 (by decide)
theorem exponent_11311 : ¬ 11311 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11311 (by decide)
theorem exponent_11317 : ¬ 11317 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11317 (by decide)
theorem exponent_11321 : ¬ 11321 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11321 (by decide)
theorem exponent_11351 : ¬ 11351 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11351 (by decide)
theorem exponent_11353 : ¬ 11353 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11353 (by decide)
theorem exponent_11369 : ¬ 11369 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11369 (by decide)
theorem exponent_11423 : ¬ 11423 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11423 (by decide)
theorem exponent_11437 : ¬ 11437 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11437 (by decide)
theorem exponent_11447 : ¬ 11447 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11447 (by decide)
theorem exponent_11467 : ¬ 11467 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11467 (by decide)
theorem exponent_11471 : ¬ 11471 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11471 (by decide)
theorem exponent_11491 : ¬ 11491 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11491 (by decide)
theorem exponent_11497 : ¬ 11497 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11497 (by decide)
theorem exponent_11503 : ¬ 11503 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11503 (by decide)
theorem exponent_11519 : ¬ 11519 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11519 (by decide)
theorem exponent_11527 : ¬ 11527 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11527 (by decide)
theorem exponent_11551 : ¬ 11551 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11551 (by decide)
theorem exponent_11579 : ¬ 11579 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11579 (by decide)
theorem exponent_11587 : ¬ 11587 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11587 (by decide)
theorem exponent_11593 : ¬ 11593 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11593 (by decide)
theorem exponent_11597 : ¬ 11597 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11597 (by decide)
theorem exponent_11617 : ¬ 11617 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11617 (by decide)
theorem exponent_11621 : ¬ 11621 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11621 (by decide)
theorem exponent_11633 : ¬ 11633 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11633 (by decide)
theorem exponent_11657 : ¬ 11657 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11657 (by decide)
theorem exponent_11681 : ¬ 11681 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11681 (by decide)
theorem exponent_11689 : ¬ 11689 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11689 (by decide)
theorem exponent_11701 : ¬ 11701 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11701 (by decide)
theorem exponent_11719 : ¬ 11719 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11719 (by decide)
theorem exponent_11743 : ¬ 11743 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11743 (by decide)
theorem exponent_11777 : ¬ 11777 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11777 (by decide)
theorem exponent_11783 : ¬ 11783 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11783 (by decide)
theorem exponent_11789 : ¬ 11789 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11789 (by decide)
theorem exponent_11807 : ¬ 11807 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11807 (by decide)
theorem exponent_11813 : ¬ 11813 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11813 (by decide)
theorem exponent_11827 : ¬ 11827 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11827 (by decide)
theorem exponent_11831 : ¬ 11831 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11831 (by decide)
theorem exponent_11833 : ¬ 11833 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11833 (by decide)
theorem exponent_11839 : ¬ 11839 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11839 (by decide)
theorem exponent_11863 : ¬ 11863 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11863 (by decide)
theorem exponent_11867 : ¬ 11867 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11867 (by decide)
theorem exponent_11887 : ¬ 11887 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11887 (by decide)
theorem exponent_11897 : ¬ 11897 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11897 (by decide)
theorem exponent_11903 : ¬ 11903 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11903 (by decide)
theorem exponent_11909 : ¬ 11909 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11909 (by decide)
theorem exponent_11933 : ¬ 11933 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11933 (by decide)
theorem exponent_11939 : ¬ 11939 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 11939 (by decide)
def datum000 : Datum :=
  ⟨1215, 9941, 5441, 9034, prime_9941, exponent_9941, by decide, by decide, by decide⟩
def datum001 : Datum :=
  ⟨1216, 9949, 728, 7962, prime_9949, exponent_9949, by decide, by decide, by decide⟩
def datum002 : Datum :=
  ⟨1217, 9967, 1950, 1964, prime_9967, exponent_9967, by decide, by decide, by decide⟩
def datum003 : Datum :=
  ⟨1218, 9967, 7484, 8593, prime_9967, exponent_9967, by decide, by decide, by decide⟩
def datum004 : Datum :=
  ⟨1219, 9967, 7928, 9377, prime_9967, exponent_9967, by decide, by decide, by decide⟩
def datum005 : Datum :=
  ⟨1220, 9973, 2409, 2377, prime_9973, exponent_9973, by decide, by decide, by decide⟩
def datum006 : Datum :=
  ⟨1221, 10007, 3563, 5589, prime_10007, exponent_10007, by decide, by decide, by decide⟩
def datum007 : Datum :=
  ⟨1222, 10009, 1616, 5686, prime_10009, exponent_10009, by decide, by decide, by decide⟩
def datum008 : Datum :=
  ⟨1223, 10009, 6686, 5551, prime_10009, exponent_10009, by decide, by decide, by decide⟩
def datum009 : Datum :=
  ⟨1224, 10009, 9938, 8781, prime_10009, exponent_10009, by decide, by decide, by decide⟩
def datum010 : Datum :=
  ⟨1225, 10061, 7482, 6033, prime_10061, exponent_10061, by decide, by decide, by decide⟩
def datum011 : Datum :=
  ⟨1226, 10067, 3319, 4107, prime_10067, exponent_10067, by decide, by decide, by decide⟩
def datum012 : Datum :=
  ⟨1227, 10079, 2551, 306, prime_10079, exponent_10079, by decide, by decide, by decide⟩
def datum013 : Datum :=
  ⟨1228, 10091, 3990, 9052, prime_10091, exponent_10091, by decide, by decide, by decide⟩
def datum014 : Datum :=
  ⟨1229, 10103, 306, 9649, prime_10103, exponent_10103, by decide, by decide, by decide⟩
def datum015 : Datum :=
  ⟨1230, 10133, 6639, 2155, prime_10133, exponent_10133, by decide, by decide, by decide⟩
def datum016 : Datum :=
  ⟨1231, 10139, 3519, 6436, prime_10139, exponent_10139, by decide, by decide, by decide⟩
def datum017 : Datum :=
  ⟨1232, 10139, 5911, 9992, prime_10139, exponent_10139, by decide, by decide, by decide⟩
def datum018 : Datum :=
  ⟨1233, 10139, 9877, 3850, prime_10139, exponent_10139, by decide, by decide, by decide⟩
def datum019 : Datum :=
  ⟨1234, 10141, 6167, 8798, prime_10141, exponent_10141, by decide, by decide, by decide⟩
def datum020 : Datum :=
  ⟨1235, 10151, 5945, 6223, prime_10151, exponent_10151, by decide, by decide, by decide⟩
def datum021 : Datum :=
  ⟨1236, 10163, 5482, 1397, prime_10163, exponent_10163, by decide, by decide, by decide⟩
def datum022 : Datum :=
  ⟨1237, 10169, 9345, 4774, prime_10169, exponent_10169, by decide, by decide, by decide⟩
def datum023 : Datum :=
  ⟨1238, 10177, 4862, 1942, prime_10177, exponent_10177, by decide, by decide, by decide⟩
def datum024 : Datum :=
  ⟨1239, 10193, 2036, 4953, prime_10193, exponent_10193, by decide, by decide, by decide⟩
def datum025 : Datum :=
  ⟨1240, 10247, 5479, 4098, prime_10247, exponent_10247, by decide, by decide, by decide⟩
def datum026 : Datum :=
  ⟨1241, 10253, 5789, 6728, prime_10253, exponent_10253, by decide, by decide, by decide⟩
def datum027 : Datum :=
  ⟨1242, 10259, 24, 5449, prime_10259, exponent_10259, by decide, by decide, by decide⟩
def datum028 : Datum :=
  ⟨1243, 10267, 962, 6848, prime_10267, exponent_10267, by decide, by decide, by decide⟩
def datum029 : Datum :=
  ⟨1244, 10273, 2889, 485, prime_10273, exponent_10273, by decide, by decide, by decide⟩
def datum030 : Datum :=
  ⟨1245, 10273, 8711, 383, prime_10273, exponent_10273, by decide, by decide, by decide⟩
def datum031 : Datum :=
  ⟨1246, 10273, 10018, 9405, prime_10273, exponent_10273, by decide, by decide, by decide⟩
def datum032 : Datum :=
  ⟨1247, 10289, 3058, 6171, prime_10289, exponent_10289, by decide, by decide, by decide⟩
def datum033 : Datum :=
  ⟨1248, 10301, 533, 8919, prime_10301, exponent_10301, by decide, by decide, by decide⟩
def datum034 : Datum :=
  ⟨1249, 10301, 8846, 2172, prime_10301, exponent_10301, by decide, by decide, by decide⟩
def datum035 : Datum :=
  ⟨1250, 10301, 9129, 9511, prime_10301, exponent_10301, by decide, by decide, by decide⟩
def datum036 : Datum :=
  ⟨1251, 10313, 5817, 7040, prime_10313, exponent_10313, by decide, by decide, by decide⟩
def datum037 : Datum :=
  ⟨1252, 10313, 8640, 4891, prime_10313, exponent_10313, by decide, by decide, by decide⟩
def datum038 : Datum :=
  ⟨1253, 10313, 8965, 8695, prime_10313, exponent_10313, by decide, by decide, by decide⟩
def datum039 : Datum :=
  ⟨1254, 10321, 10197, 6677, prime_10321, exponent_10321, by decide, by decide, by decide⟩
def datum040 : Datum :=
  ⟨1255, 10331, 6146, 10053, prime_10331, exponent_10331, by decide, by decide, by decide⟩
def datum041 : Datum :=
  ⟨1256, 10333, 9397, 1699, prime_10333, exponent_10333, by decide, by decide, by decide⟩
def datum042 : Datum :=
  ⟨1257, 10357, 9830, 4334, prime_10357, exponent_10357, by decide, by decide, by decide⟩
def datum043 : Datum :=
  ⟨1258, 10391, 6473, 4034, prime_10391, exponent_10391, by decide, by decide, by decide⟩
def datum044 : Datum :=
  ⟨1259, 10399, 1829, 678, prime_10399, exponent_10399, by decide, by decide, by decide⟩
def datum045 : Datum :=
  ⟨1260, 10427, 5764, 6771, prime_10427, exponent_10427, by decide, by decide, by decide⟩
def datum046 : Datum :=
  ⟨1261, 10429, 6079, 3467, prime_10429, exponent_10429, by decide, by decide, by decide⟩
def datum047 : Datum :=
  ⟨1262, 10433, 85, 553, prime_10433, exponent_10433, by decide, by decide, by decide⟩
def datum048 : Datum :=
  ⟨1263, 10433, 4749, 10250, prime_10433, exponent_10433, by decide, by decide, by decide⟩
def datum049 : Datum :=
  ⟨1264, 10433, 5367, 10063, prime_10433, exponent_10433, by decide, by decide, by decide⟩
def datum050 : Datum :=
  ⟨1265, 10457, 6437, 10433, prime_10457, exponent_10457, by decide, by decide, by decide⟩
def datum051 : Datum :=
  ⟨1266, 10463, 9620, 9382, prime_10463, exponent_10463, by decide, by decide, by decide⟩
def datum052 : Datum :=
  ⟨1267, 10477, 4545, 78, prime_10477, exponent_10477, by decide, by decide, by decide⟩
def datum053 : Datum :=
  ⟨1268, 10487, 327, 4644, prime_10487, exponent_10487, by decide, by decide, by decide⟩
def datum054 : Datum :=
  ⟨1269, 10487, 8602, 8313, prime_10487, exponent_10487, by decide, by decide, by decide⟩
def datum055 : Datum :=
  ⟨1270, 10487, 9798, 8017, prime_10487, exponent_10487, by decide, by decide, by decide⟩
def datum056 : Datum :=
  ⟨1271, 10499, 9840, 3810, prime_10499, exponent_10499, by decide, by decide, by decide⟩
def datum057 : Datum :=
  ⟨1272, 10501, 2581, 3008, prime_10501, exponent_10501, by decide, by decide, by decide⟩
def datum058 : Datum :=
  ⟨1273, 10501, 7236, 6542, prime_10501, exponent_10501, by decide, by decide, by decide⟩
def datum059 : Datum :=
  ⟨1274, 10501, 9074, 951, prime_10501, exponent_10501, by decide, by decide, by decide⟩
def datum060 : Datum :=
  ⟨1275, 10513, 7033, 780, prime_10513, exponent_10513, by decide, by decide, by decide⟩
def datum061 : Datum :=
  ⟨1276, 10559, 336, 8044, prime_10559, exponent_10559, by decide, by decide, by decide⟩
def datum062 : Datum :=
  ⟨1277, 10589, 4753, 5893, prime_10589, exponent_10589, by decide, by decide, by decide⟩
def datum063 : Datum :=
  ⟨1278, 10607, 114, 6560, prime_10607, exponent_10607, by decide, by decide, by decide⟩
def datum064 : Datum :=
  ⟨1279, 10607, 153, 4035, prime_10607, exponent_10607, by decide, by decide, by decide⟩
def datum065 : Datum :=
  ⟨1280, 10607, 547, 12, prime_10607, exponent_10607, by decide, by decide, by decide⟩
def datum066 : Datum :=
  ⟨1281, 10613, 3123, 740, prime_10613, exponent_10613, by decide, by decide, by decide⟩
def datum067 : Datum :=
  ⟨1282, 10631, 3585, 773, prime_10631, exponent_10631, by decide, by decide, by decide⟩
def datum068 : Datum :=
  ⟨1283, 10651, 8068, 10637, prime_10651, exponent_10651, by decide, by decide, by decide⟩
def datum069 : Datum :=
  ⟨1284, 10657, 4389, 9918, prime_10657, exponent_10657, by decide, by decide, by decide⟩
def datum070 : Datum :=
  ⟨1285, 10657, 5418, 7254, prime_10657, exponent_10657, by decide, by decide, by decide⟩
def datum071 : Datum :=
  ⟨1286, 10657, 6140, 4142, prime_10657, exponent_10657, by decide, by decide, by decide⟩
def datum072 : Datum :=
  ⟨1287, 10663, 2891, 4320, prime_10663, exponent_10663, by decide, by decide, by decide⟩
def datum073 : Datum :=
  ⟨1288, 10663, 3626, 1279, prime_10663, exponent_10663, by decide, by decide, by decide⟩
def datum074 : Datum :=
  ⟨1289, 10663, 5895, 5064, prime_10663, exponent_10663, by decide, by decide, by decide⟩
def datum075 : Datum :=
  ⟨1290, 10667, 4591, 2039, prime_10667, exponent_10667, by decide, by decide, by decide⟩
def datum076 : Datum :=
  ⟨1291, 10687, 9483, 668, prime_10687, exponent_10687, by decide, by decide, by decide⟩
def datum077 : Datum :=
  ⟨1292, 10691, 1099, 4132, prime_10691, exponent_10691, by decide, by decide, by decide⟩
def datum078 : Datum :=
  ⟨1293, 10709, 8634, 7576, prime_10709, exponent_10709, by decide, by decide, by decide⟩
def datum079 : Datum :=
  ⟨1294, 10711, 8011, 10661, prime_10711, exponent_10711, by decide, by decide, by decide⟩
def datum080 : Datum :=
  ⟨1295, 10723, 2011, 8470, prime_10723, exponent_10723, by decide, by decide, by decide⟩
def datum081 : Datum :=
  ⟨1296, 10729, 5784, 2192, prime_10729, exponent_10729, by decide, by decide, by decide⟩
def datum082 : Datum :=
  ⟨1297, 10729, 6597, 8266, prime_10729, exponent_10729, by decide, by decide, by decide⟩
def datum083 : Datum :=
  ⟨1298, 10729, 9503, 271, prime_10729, exponent_10729, by decide, by decide, by decide⟩
def datum084 : Datum :=
  ⟨1299, 10733, 8756, 1548, prime_10733, exponent_10733, by decide, by decide, by decide⟩
def datum085 : Datum :=
  ⟨1300, 10753, 4315, 5772, prime_10753, exponent_10753, by decide, by decide, by decide⟩
def datum086 : Datum :=
  ⟨1301, 10771, 10253, 3863, prime_10771, exponent_10771, by decide, by decide, by decide⟩
def datum087 : Datum :=
  ⟨1302, 10789, 8137, 3145, prime_10789, exponent_10789, by decide, by decide, by decide⟩
def datum088 : Datum :=
  ⟨1303, 10831, 9582, 2183, prime_10831, exponent_10831, by decide, by decide, by decide⟩
def datum089 : Datum :=
  ⟨1304, 10837, 2481, 4086, prime_10837, exponent_10837, by decide, by decide, by decide⟩
def datum090 : Datum :=
  ⟨1305, 10847, 854, 397, prime_10847, exponent_10847, by decide, by decide, by decide⟩
def datum091 : Datum :=
  ⟨1306, 10853, 5561, 2176, prime_10853, exponent_10853, by decide, by decide, by decide⟩
def datum092 : Datum :=
  ⟨1307, 10859, 9700, 4979, prime_10859, exponent_10859, by decide, by decide, by decide⟩
def datum093 : Datum :=
  ⟨1308, 10867, 2474, 5295, prime_10867, exponent_10867, by decide, by decide, by decide⟩
def datum094 : Datum :=
  ⟨1309, 10889, 1098, 5757, prime_10889, exponent_10889, by decide, by decide, by decide⟩
def datum095 : Datum :=
  ⟨1310, 10891, 1538, 9227, prime_10891, exponent_10891, by decide, by decide, by decide⟩
def datum096 : Datum :=
  ⟨1311, 10903, 4051, 6144, prime_10903, exponent_10903, by decide, by decide, by decide⟩
def datum097 : Datum :=
  ⟨1312, 10949, 4700, 8989, prime_10949, exponent_10949, by decide, by decide, by decide⟩
def datum098 : Datum :=
  ⟨1313, 10957, 6344, 2185, prime_10957, exponent_10957, by decide, by decide, by decide⟩
def datum099 : Datum :=
  ⟨1314, 10987, 8715, 6405, prime_10987, exponent_10987, by decide, by decide, by decide⟩
def datum100 : Datum :=
  ⟨1315, 11003, 786, 9319, prime_11003, exponent_11003, by decide, by decide, by decide⟩
def datum101 : Datum :=
  ⟨1316, 11027, 5700, 3306, prime_11027, exponent_11027, by decide, by decide, by decide⟩
def datum102 : Datum :=
  ⟨1317, 11057, 3230, 4629, prime_11057, exponent_11057, by decide, by decide, by decide⟩
def datum103 : Datum :=
  ⟨1318, 11059, 3610, 6243, prime_11059, exponent_11059, by decide, by decide, by decide⟩
def datum104 : Datum :=
  ⟨1319, 11059, 4385, 1259, prime_11059, exponent_11059, by decide, by decide, by decide⟩
def datum105 : Datum :=
  ⟨1320, 11059, 6180, 3557, prime_11059, exponent_11059, by decide, by decide, by decide⟩
def datum106 : Datum :=
  ⟨1321, 11069, 6751, 161, prime_11069, exponent_11069, by decide, by decide, by decide⟩
def datum107 : Datum :=
  ⟨1322, 11071, 4674, 3117, prime_11071, exponent_11071, by decide, by decide, by decide⟩
def datum108 : Datum :=
  ⟨1323, 11083, 1586, 5850, prime_11083, exponent_11083, by decide, by decide, by decide⟩
def datum109 : Datum :=
  ⟨1324, 11113, 4701, 9781, prime_11113, exponent_11113, by decide, by decide, by decide⟩
def datum110 : Datum :=
  ⟨1325, 11131, 7805, 6851, prime_11131, exponent_11131, by decide, by decide, by decide⟩
def datum111 : Datum :=
  ⟨1326, 11159, 7257, 1011, prime_11159, exponent_11159, by decide, by decide, by decide⟩
def datum112 : Datum :=
  ⟨1327, 11161, 10577, 2076, prime_11161, exponent_11161, by decide, by decide, by decide⟩
def datum113 : Datum :=
  ⟨1328, 11171, 4751, 1671, prime_11171, exponent_11171, by decide, by decide, by decide⟩
def datum114 : Datum :=
  ⟨1329, 11171, 4928, 8038, prime_11171, exponent_11171, by decide, by decide, by decide⟩
def datum115 : Datum :=
  ⟨1330, 11171, 7877, 1462, prime_11171, exponent_11171, by decide, by decide, by decide⟩
def datum116 : Datum :=
  ⟨1331, 11173, 10191, 7542, prime_11173, exponent_11173, by decide, by decide, by decide⟩
def datum117 : Datum :=
  ⟨1332, 11197, 9578, 2904, prime_11197, exponent_11197, by decide, by decide, by decide⟩
def datum118 : Datum :=
  ⟨1333, 11213, 4313, 1066, prime_11213, exponent_11213, by decide, by decide, by decide⟩
def datum119 : Datum :=
  ⟨1334, 11239, 9440, 1193, prime_11239, exponent_11239, by decide, by decide, by decide⟩
def datum120 : Datum :=
  ⟨1335, 11243, 6085, 3056, prime_11243, exponent_11243, by decide, by decide, by decide⟩
def datum121 : Datum :=
  ⟨1336, 11273, 8438, 8938, prime_11273, exponent_11273, by decide, by decide, by decide⟩
def datum122 : Datum :=
  ⟨1337, 11287, 2668, 9082, prime_11287, exponent_11287, by decide, by decide, by decide⟩
def datum123 : Datum :=
  ⟨1338, 11287, 5071, 6256, prime_11287, exponent_11287, by decide, by decide, by decide⟩
def datum124 : Datum :=
  ⟨1339, 11287, 9342, 7236, prime_11287, exponent_11287, by decide, by decide, by decide⟩
def datum125 : Datum :=
  ⟨1340, 11299, 8559, 1687, prime_11299, exponent_11299, by decide, by decide, by decide⟩
def datum126 : Datum :=
  ⟨1341, 11311, 11011, 4783, prime_11311, exponent_11311, by decide, by decide, by decide⟩
def datum127 : Datum :=
  ⟨1342, 11317, 2067, 8024, prime_11317, exponent_11317, by decide, by decide, by decide⟩
def datum128 : Datum :=
  ⟨1343, 11321, 7356, 4029, prime_11321, exponent_11321, by decide, by decide, by decide⟩
def datum129 : Datum :=
  ⟨1344, 11351, 9254, 6614, prime_11351, exponent_11351, by decide, by decide, by decide⟩
def datum130 : Datum :=
  ⟨1345, 11353, 5588, 4205, prime_11353, exponent_11353, by decide, by decide, by decide⟩
def datum131 : Datum :=
  ⟨1346, 11369, 3894, 10899, prime_11369, exponent_11369, by decide, by decide, by decide⟩
def datum132 : Datum :=
  ⟨1347, 11423, 8669, 707, prime_11423, exponent_11423, by decide, by decide, by decide⟩
def datum133 : Datum :=
  ⟨1348, 11437, 216, 8550, prime_11437, exponent_11437, by decide, by decide, by decide⟩
def datum134 : Datum :=
  ⟨1349, 11447, 4704, 2786, prime_11447, exponent_11447, by decide, by decide, by decide⟩
def datum135 : Datum :=
  ⟨1350, 11467, 4477, 2390, prime_11467, exponent_11467, by decide, by decide, by decide⟩
def datum136 : Datum :=
  ⟨1351, 11467, 5370, 9549, prime_11467, exponent_11467, by decide, by decide, by decide⟩
def datum137 : Datum :=
  ⟨1352, 11467, 11219, 10995, prime_11467, exponent_11467, by decide, by decide, by decide⟩
def datum138 : Datum :=
  ⟨1353, 11471, 10784, 10934, prime_11471, exponent_11471, by decide, by decide, by decide⟩
def datum139 : Datum :=
  ⟨1354, 11491, 8267, 2547, prime_11491, exponent_11491, by decide, by decide, by decide⟩
def datum140 : Datum :=
  ⟨1355, 11497, 7353, 5918, prime_11497, exponent_11497, by decide, by decide, by decide⟩
def datum141 : Datum :=
  ⟨1356, 11503, 8726, 8953, prime_11503, exponent_11503, by decide, by decide, by decide⟩
def datum142 : Datum :=
  ⟨1357, 11519, 2687, 5198, prime_11519, exponent_11519, by decide, by decide, by decide⟩
def datum143 : Datum :=
  ⟨1358, 11519, 10725, 3782, prime_11519, exponent_11519, by decide, by decide, by decide⟩
def datum144 : Datum :=
  ⟨1359, 11519, 11029, 2539, prime_11519, exponent_11519, by decide, by decide, by decide⟩
def datum145 : Datum :=
  ⟨1360, 11527, 233, 11195, prime_11527, exponent_11527, by decide, by decide, by decide⟩
def datum146 : Datum :=
  ⟨1361, 11551, 4485, 4345, prime_11551, exponent_11551, by decide, by decide, by decide⟩
def datum147 : Datum :=
  ⟨1362, 11551, 4834, 8271, prime_11551, exponent_11551, by decide, by decide, by decide⟩
def datum148 : Datum :=
  ⟨1363, 11551, 4975, 10486, prime_11551, exponent_11551, by decide, by decide, by decide⟩
def datum149 : Datum :=
  ⟨1364, 11579, 1380, 6540, prime_11579, exponent_11579, by decide, by decide, by decide⟩
def datum150 : Datum :=
  ⟨1365, 11579, 8194, 8525, prime_11579, exponent_11579, by decide, by decide, by decide⟩
def datum151 : Datum :=
  ⟨1366, 11579, 10456, 8093, prime_11579, exponent_11579, by decide, by decide, by decide⟩
def datum152 : Datum :=
  ⟨1367, 11587, 7212, 4143, prime_11587, exponent_11587, by decide, by decide, by decide⟩
def datum153 : Datum :=
  ⟨1368, 11587, 8610, 10566, prime_11587, exponent_11587, by decide, by decide, by decide⟩
def datum154 : Datum :=
  ⟨1369, 11587, 11454, 8465, prime_11587, exponent_11587, by decide, by decide, by decide⟩
def datum155 : Datum :=
  ⟨1370, 11593, 3752, 6234, prime_11593, exponent_11593, by decide, by decide, by decide⟩
def datum156 : Datum :=
  ⟨1371, 11597, 1316, 4403, prime_11597, exponent_11597, by decide, by decide, by decide⟩
def datum157 : Datum :=
  ⟨1372, 11617, 2907, 11560, prime_11617, exponent_11617, by decide, by decide, by decide⟩
def datum158 : Datum :=
  ⟨1373, 11621, 554, 9499, prime_11621, exponent_11621, by decide, by decide, by decide⟩
def datum159 : Datum :=
  ⟨1374, 11621, 1636, 11076, prime_11621, exponent_11621, by decide, by decide, by decide⟩
def datum160 : Datum :=
  ⟨1375, 11621, 6839, 2667, prime_11621, exponent_11621, by decide, by decide, by decide⟩
def datum161 : Datum :=
  ⟨1376, 11633, 8185, 6537, prime_11633, exponent_11633, by decide, by decide, by decide⟩
def datum162 : Datum :=
  ⟨1377, 11633, 8454, 7639, prime_11633, exponent_11633, by decide, by decide, by decide⟩
def datum163 : Datum :=
  ⟨1378, 11633, 10930, 9090, prime_11633, exponent_11633, by decide, by decide, by decide⟩
def datum164 : Datum :=
  ⟨1379, 11657, 670, 7964, prime_11657, exponent_11657, by decide, by decide, by decide⟩
def datum165 : Datum :=
  ⟨1380, 11657, 6708, 5165, prime_11657, exponent_11657, by decide, by decide, by decide⟩
def datum166 : Datum :=
  ⟨1381, 11657, 9714, 10185, prime_11657, exponent_11657, by decide, by decide, by decide⟩
def datum167 : Datum :=
  ⟨1382, 11681, 8766, 5861, prime_11681, exponent_11681, by decide, by decide, by decide⟩
def datum168 : Datum :=
  ⟨1383, 11689, 5618, 8576, prime_11689, exponent_11689, by decide, by decide, by decide⟩
def datum169 : Datum :=
  ⟨1384, 11689, 8845, 7745, prime_11689, exponent_11689, by decide, by decide, by decide⟩
def datum170 : Datum :=
  ⟨1385, 11689, 10307, 7057, prime_11689, exponent_11689, by decide, by decide, by decide⟩
def datum171 : Datum :=
  ⟨1386, 11701, 1755, 3452, prime_11701, exponent_11701, by decide, by decide, by decide⟩
def datum172 : Datum :=
  ⟨1387, 11719, 5398, 284, prime_11719, exponent_11719, by decide, by decide, by decide⟩
def datum173 : Datum :=
  ⟨1388, 11743, 3069, 5418, prime_11743, exponent_11743, by decide, by decide, by decide⟩
def datum174 : Datum :=
  ⟨1389, 11743, 7174, 4073, prime_11743, exponent_11743, by decide, by decide, by decide⟩
def datum175 : Datum :=
  ⟨1390, 11743, 8410, 2252, prime_11743, exponent_11743, by decide, by decide, by decide⟩
def datum176 : Datum :=
  ⟨1391, 11777, 5406, 6431, prime_11777, exponent_11777, by decide, by decide, by decide⟩
def datum177 : Datum :=
  ⟨1392, 11777, 6022, 5493, prime_11777, exponent_11777, by decide, by decide, by decide⟩
def datum178 : Datum :=
  ⟨1393, 11777, 8847, 11630, prime_11777, exponent_11777, by decide, by decide, by decide⟩
def datum179 : Datum :=
  ⟨1394, 11783, 4118, 14, prime_11783, exponent_11783, by decide, by decide, by decide⟩
def datum180 : Datum :=
  ⟨1395, 11789, 7525, 9848, prime_11789, exponent_11789, by decide, by decide, by decide⟩
def datum181 : Datum :=
  ⟨1396, 11807, 9883, 9803, prime_11807, exponent_11807, by decide, by decide, by decide⟩
def datum182 : Datum :=
  ⟨1397, 11813, 4405, 6989, prime_11813, exponent_11813, by decide, by decide, by decide⟩
def datum183 : Datum :=
  ⟨1398, 11827, 6827, 7146, prime_11827, exponent_11827, by decide, by decide, by decide⟩
def datum184 : Datum :=
  ⟨1399, 11831, 9374, 7661, prime_11831, exponent_11831, by decide, by decide, by decide⟩
def datum185 : Datum :=
  ⟨1400, 11833, 3375, 3263, prime_11833, exponent_11833, by decide, by decide, by decide⟩
def datum186 : Datum :=
  ⟨1401, 11839, 458, 3875, prime_11839, exponent_11839, by decide, by decide, by decide⟩
def datum187 : Datum :=
  ⟨1402, 11863, 3068, 6089, prime_11863, exponent_11863, by decide, by decide, by decide⟩
def datum188 : Datum :=
  ⟨1403, 11863, 10278, 4495, prime_11863, exponent_11863, by decide, by decide, by decide⟩
def datum189 : Datum :=
  ⟨1404, 11863, 11756, 1279, prime_11863, exponent_11863, by decide, by decide, by decide⟩
def datum190 : Datum :=
  ⟨1405, 11867, 10768, 2771, prime_11867, exponent_11867, by decide, by decide, by decide⟩
def datum191 : Datum :=
  ⟨1406, 11887, 4650, 8997, prime_11887, exponent_11887, by decide, by decide, by decide⟩
def datum192 : Datum :=
  ⟨1407, 11887, 11261, 2250, prime_11887, exponent_11887, by decide, by decide, by decide⟩
def datum193 : Datum :=
  ⟨1408, 11887, 11341, 640, prime_11887, exponent_11887, by decide, by decide, by decide⟩
def datum194 : Datum :=
  ⟨1409, 11897, 7099, 1813, prime_11897, exponent_11897, by decide, by decide, by decide⟩
def datum195 : Datum :=
  ⟨1410, 11903, 6274, 4939, prime_11903, exponent_11903, by decide, by decide, by decide⟩
def datum196 : Datum :=
  ⟨1411, 11909, 628, 6884, prime_11909, exponent_11909, by decide, by decide, by decide⟩
def datum197 : Datum :=
  ⟨1412, 11933, 9107, 1021, prime_11933, exponent_11933, by decide, by decide, by decide⟩
def datum198 : Datum :=
  ⟨1413, 11939, 6379, 9293, prime_11939, exponent_11939, by decide, by decide, by decide⟩
def datum199 : Datum :=
  ⟨1414, 11939, 10881, 7443, prime_11939, exponent_11939, by decide, by decide, by decide⟩

noncomputable def prime000 : HeightOneSpectrum (𝓞 K28Cubic.K) := datum000.primeIdeal
#print axioms Elkies28.K28R006.prime000

end Elkies28.K28R006
