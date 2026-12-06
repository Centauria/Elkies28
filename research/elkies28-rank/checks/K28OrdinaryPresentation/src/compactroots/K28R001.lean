import K28RootDatum
import pratt.K28P000

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.K28R001
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.K28RootDatum
open Elkies28.K28GlobalPrime
open Elkies28.K28PrimeThree
theorem prime_1153 : Nat.Prime 1153 := Elkies28.PrattData.prime_1153
theorem prime_1163 : Nat.Prime 1163 := Elkies28.PrattData.prime_1163
theorem prime_1171 : Nat.Prime 1171 := Elkies28.PrattData.prime_1171
theorem prime_1181 : Nat.Prime 1181 := Elkies28.PrattData.prime_1181
theorem prime_1193 : Nat.Prime 1193 := Elkies28.PrattData.prime_1193
theorem prime_1201 : Nat.Prime 1201 := Elkies28.PrattData.prime_1201
theorem prime_1213 : Nat.Prime 1213 := Elkies28.PrattData.prime_1213
theorem prime_1237 : Nat.Prime 1237 := Elkies28.PrattData.prime_1237
theorem prime_1249 : Nat.Prime 1249 := Elkies28.PrattData.prime_1249
theorem prime_1259 : Nat.Prime 1259 := Elkies28.PrattData.prime_1259
theorem prime_1283 : Nat.Prime 1283 := Elkies28.PrattData.prime_1283
theorem prime_1291 : Nat.Prime 1291 := Elkies28.PrattData.prime_1291
theorem prime_1297 : Nat.Prime 1297 := Elkies28.PrattData.prime_1297
theorem prime_1301 : Nat.Prime 1301 := Elkies28.PrattData.prime_1301
theorem prime_1303 : Nat.Prime 1303 := Elkies28.PrattData.prime_1303
theorem prime_1307 : Nat.Prime 1307 := Elkies28.PrattData.prime_1307
theorem prime_1319 : Nat.Prime 1319 := Elkies28.PrattData.prime_1319
theorem prime_1321 : Nat.Prime 1321 := Elkies28.PrattData.prime_1321
theorem prime_1373 : Nat.Prime 1373 := Elkies28.PrattData.prime_1373
theorem prime_1423 : Nat.Prime 1423 := Elkies28.PrattData.prime_1423
theorem prime_1433 : Nat.Prime 1433 := Elkies28.PrattData.prime_1433
theorem prime_1439 : Nat.Prime 1439 := Elkies28.PrattData.prime_1439
theorem prime_1447 : Nat.Prime 1447 := Elkies28.PrattData.prime_1447
theorem prime_1451 : Nat.Prime 1451 := Elkies28.PrattData.prime_1451
theorem prime_1459 : Nat.Prime 1459 := Elkies28.PrattData.prime_1459
theorem prime_1471 : Nat.Prime 1471 := Elkies28.PrattData.prime_1471
theorem prime_1481 : Nat.Prime 1481 := Elkies28.PrattData.prime_1481
theorem prime_1483 : Nat.Prime 1483 := Elkies28.PrattData.prime_1483
theorem prime_1493 : Nat.Prime 1493 := Elkies28.PrattData.prime_1493
theorem prime_1499 : Nat.Prime 1499 := Elkies28.PrattData.prime_1499
theorem prime_1511 : Nat.Prime 1511 := Elkies28.PrattData.prime_1511
theorem prime_1531 : Nat.Prime 1531 := Elkies28.PrattData.prime_1531
theorem prime_1543 : Nat.Prime 1543 := Elkies28.PrattData.prime_1543
theorem prime_1559 : Nat.Prime 1559 := Elkies28.PrattData.prime_1559
theorem prime_1567 : Nat.Prime 1567 := Elkies28.PrattData.prime_1567
theorem prime_1579 : Nat.Prime 1579 := Elkies28.PrattData.prime_1579
theorem prime_1597 : Nat.Prime 1597 := Elkies28.PrattData.prime_1597
theorem prime_1613 : Nat.Prime 1613 := Elkies28.PrattData.prime_1613
theorem prime_1619 : Nat.Prime 1619 := Elkies28.PrattData.prime_1619
theorem prime_1621 : Nat.Prime 1621 := Elkies28.PrattData.prime_1621
theorem prime_1657 : Nat.Prime 1657 := Elkies28.PrattData.prime_1657
theorem prime_1663 : Nat.Prime 1663 := Elkies28.PrattData.prime_1663
theorem prime_1667 : Nat.Prime 1667 := Elkies28.PrattData.prime_1667
theorem prime_1693 : Nat.Prime 1693 := Elkies28.PrattData.prime_1693
theorem prime_1697 : Nat.Prime 1697 := Elkies28.PrattData.prime_1697
theorem prime_1699 : Nat.Prime 1699 := Elkies28.PrattData.prime_1699
theorem prime_1709 : Nat.Prime 1709 := Elkies28.PrattData.prime_1709
theorem prime_1747 : Nat.Prime 1747 := Elkies28.PrattData.prime_1747
theorem prime_1753 : Nat.Prime 1753 := Elkies28.PrattData.prime_1753
theorem prime_1777 : Nat.Prime 1777 := Elkies28.PrattData.prime_1777
theorem prime_1783 : Nat.Prime 1783 := Elkies28.PrattData.prime_1783
theorem prime_1787 : Nat.Prime 1787 := Elkies28.PrattData.prime_1787
theorem prime_1801 : Nat.Prime 1801 := Elkies28.PrattData.prime_1801
theorem prime_1811 : Nat.Prime 1811 := Elkies28.PrattData.prime_1811
theorem prime_1823 : Nat.Prime 1823 := Elkies28.PrattData.prime_1823
theorem prime_1847 : Nat.Prime 1847 := Elkies28.PrattData.prime_1847
theorem prime_1861 : Nat.Prime 1861 := Elkies28.PrattData.prime_1861
theorem prime_1871 : Nat.Prime 1871 := Elkies28.PrattData.prime_1871
theorem prime_1901 : Nat.Prime 1901 := Elkies28.PrattData.prime_1901
theorem prime_1913 : Nat.Prime 1913 := Elkies28.PrattData.prime_1913
theorem prime_1949 : Nat.Prime 1949 := Elkies28.PrattData.prime_1949
theorem prime_1951 : Nat.Prime 1951 := Elkies28.PrattData.prime_1951
theorem prime_1979 : Nat.Prime 1979 := Elkies28.PrattData.prime_1979
theorem prime_1987 : Nat.Prime 1987 := Elkies28.PrattData.prime_1987
theorem prime_1997 : Nat.Prime 1997 := Elkies28.PrattData.prime_1997
theorem prime_1999 : Nat.Prime 1999 := Elkies28.PrattData.prime_1999
theorem prime_2027 : Nat.Prime 2027 := Elkies28.PrattData.prime_2027
theorem prime_2029 : Nat.Prime 2029 := Elkies28.PrattData.prime_2029
theorem prime_2069 : Nat.Prime 2069 := Elkies28.PrattData.prime_2069
theorem prime_2081 : Nat.Prime 2081 := Elkies28.PrattData.prime_2081
theorem prime_2083 : Nat.Prime 2083 := Elkies28.PrattData.prime_2083
theorem prime_2087 : Nat.Prime 2087 := Elkies28.PrattData.prime_2087
theorem prime_2089 : Nat.Prime 2089 := Elkies28.PrattData.prime_2089
theorem prime_2099 : Nat.Prime 2099 := Elkies28.PrattData.prime_2099
theorem prime_2111 : Nat.Prime 2111 := Elkies28.PrattData.prime_2111
theorem prime_2113 : Nat.Prime 2113 := Elkies28.PrattData.prime_2113
theorem prime_2141 : Nat.Prime 2141 := Elkies28.PrattData.prime_2141
theorem prime_2153 : Nat.Prime 2153 := Elkies28.PrattData.prime_2153
theorem prime_2161 : Nat.Prime 2161 := Elkies28.PrattData.prime_2161
theorem prime_2179 : Nat.Prime 2179 := Elkies28.PrattData.prime_2179
theorem prime_2203 : Nat.Prime 2203 := Elkies28.PrattData.prime_2203
theorem prime_2207 : Nat.Prime 2207 := Elkies28.PrattData.prime_2207
theorem prime_2213 : Nat.Prime 2213 := Elkies28.PrattData.prime_2213
theorem prime_2221 : Nat.Prime 2221 := Elkies28.PrattData.prime_2221
theorem prime_2237 : Nat.Prime 2237 := Elkies28.PrattData.prime_2237
theorem prime_2251 : Nat.Prime 2251 := Elkies28.PrattData.prime_2251
theorem prime_2267 : Nat.Prime 2267 := Elkies28.PrattData.prime_2267
theorem prime_2269 : Nat.Prime 2269 := Elkies28.PrattData.prime_2269
theorem prime_2281 : Nat.Prime 2281 := Elkies28.PrattData.prime_2281
theorem prime_2287 : Nat.Prime 2287 := Elkies28.PrattData.prime_2287
theorem prime_2293 : Nat.Prime 2293 := Elkies28.PrattData.prime_2293
theorem prime_2297 : Nat.Prime 2297 := Elkies28.PrattData.prime_2297
theorem prime_2309 : Nat.Prime 2309 := Elkies28.PrattData.prime_2309
theorem prime_2311 : Nat.Prime 2311 := Elkies28.PrattData.prime_2311
theorem prime_2341 : Nat.Prime 2341 := Elkies28.PrattData.prime_2341
theorem prime_2347 : Nat.Prime 2347 := Elkies28.PrattData.prime_2347
theorem prime_2357 : Nat.Prime 2357 := Elkies28.PrattData.prime_2357
theorem prime_2381 : Nat.Prime 2381 := Elkies28.PrattData.prime_2381
theorem prime_2383 : Nat.Prime 2383 := Elkies28.PrattData.prime_2383
theorem prime_2389 : Nat.Prime 2389 := Elkies28.PrattData.prime_2389
theorem prime_2411 : Nat.Prime 2411 := Elkies28.PrattData.prime_2411
theorem prime_2423 : Nat.Prime 2423 := Elkies28.PrattData.prime_2423
theorem prime_2441 : Nat.Prime 2441 := Elkies28.PrattData.prime_2441
theorem prime_2447 : Nat.Prime 2447 := Elkies28.PrattData.prime_2447
theorem prime_2473 : Nat.Prime 2473 := Elkies28.PrattData.prime_2473
theorem prime_2531 : Nat.Prime 2531 := Elkies28.PrattData.prime_2531
theorem prime_2539 : Nat.Prime 2539 := Elkies28.PrattData.prime_2539
theorem prime_2543 : Nat.Prime 2543 := Elkies28.PrattData.prime_2543
theorem prime_2549 : Nat.Prime 2549 := Elkies28.PrattData.prime_2549
theorem prime_2551 : Nat.Prime 2551 := Elkies28.PrattData.prime_2551
theorem prime_2557 : Nat.Prime 2557 := Elkies28.PrattData.prime_2557
theorem prime_2579 : Nat.Prime 2579 := Elkies28.PrattData.prime_2579
theorem prime_2609 : Nat.Prime 2609 := Elkies28.PrattData.prime_2609
theorem prime_2621 : Nat.Prime 2621 := Elkies28.PrattData.prime_2621
theorem prime_2633 : Nat.Prime 2633 := Elkies28.PrattData.prime_2633
theorem prime_2647 : Nat.Prime 2647 := Elkies28.PrattData.prime_2647
theorem prime_2657 : Nat.Prime 2657 := Elkies28.PrattData.prime_2657
theorem prime_2659 : Nat.Prime 2659 := Elkies28.PrattData.prime_2659
theorem prime_2663 : Nat.Prime 2663 := Elkies28.PrattData.prime_2663
theorem prime_2689 : Nat.Prime 2689 := Elkies28.PrattData.prime_2689
theorem prime_2693 : Nat.Prime 2693 := Elkies28.PrattData.prime_2693
theorem prime_2707 : Nat.Prime 2707 := Elkies28.PrattData.prime_2707
theorem prime_2711 : Nat.Prime 2711 := Elkies28.PrattData.prime_2711
theorem prime_2713 : Nat.Prime 2713 := Elkies28.PrattData.prime_2713
theorem prime_2729 : Nat.Prime 2729 := Elkies28.PrattData.prime_2729
theorem prime_2741 : Nat.Prime 2741 := Elkies28.PrattData.prime_2741
theorem prime_2749 : Nat.Prime 2749 := Elkies28.PrattData.prime_2749
theorem prime_2767 : Nat.Prime 2767 := Elkies28.PrattData.prime_2767
theorem prime_2791 : Nat.Prime 2791 := Elkies28.PrattData.prime_2791
theorem prime_2797 : Nat.Prime 2797 := Elkies28.PrattData.prime_2797
theorem prime_2801 : Nat.Prime 2801 := Elkies28.PrattData.prime_2801
theorem prime_2819 : Nat.Prime 2819 := Elkies28.PrattData.prime_2819
theorem prime_2833 : Nat.Prime 2833 := Elkies28.PrattData.prime_2833
theorem prime_2837 : Nat.Prime 2837 := Elkies28.PrattData.prime_2837
theorem prime_2851 : Nat.Prime 2851 := Elkies28.PrattData.prime_2851
theorem prime_2857 : Nat.Prime 2857 := Elkies28.PrattData.prime_2857
theorem exponent_1153 : ¬ 1153 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1153 (by decide)
theorem exponent_1163 : ¬ 1163 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163 (by decide)
theorem exponent_1171 : ¬ 1171 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1171 (by decide)
theorem exponent_1181 : ¬ 1181 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1181 (by decide)
theorem exponent_1193 : ¬ 1193 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193 (by decide)
theorem exponent_1201 : ¬ 1201 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1201 (by decide)
theorem exponent_1213 : ¬ 1213 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1213 (by decide)
theorem exponent_1237 : ¬ 1237 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1237 (by decide)
theorem exponent_1249 : ¬ 1249 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1249 (by decide)
theorem exponent_1259 : ¬ 1259 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1259 (by decide)
theorem exponent_1283 : ¬ 1283 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1283 (by decide)
theorem exponent_1291 : ¬ 1291 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1291 (by decide)
theorem exponent_1297 : ¬ 1297 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1297 (by decide)
theorem exponent_1301 : ¬ 1301 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1301 (by decide)
theorem exponent_1303 : ¬ 1303 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1303 (by decide)
theorem exponent_1307 : ¬ 1307 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1307 (by decide)
theorem exponent_1319 : ¬ 1319 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1319 (by decide)
theorem exponent_1321 : ¬ 1321 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1321 (by decide)
theorem exponent_1373 : ¬ 1373 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1373 (by decide)
theorem exponent_1423 : ¬ 1423 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1423 (by decide)
theorem exponent_1433 : ¬ 1433 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1433 (by decide)
theorem exponent_1439 : ¬ 1439 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1439 (by decide)
theorem exponent_1447 : ¬ 1447 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1447 (by decide)
theorem exponent_1451 : ¬ 1451 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1451 (by decide)
theorem exponent_1459 : ¬ 1459 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1459 (by decide)
theorem exponent_1471 : ¬ 1471 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1471 (by decide)
theorem exponent_1481 : ¬ 1481 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1481 (by decide)
theorem exponent_1483 : ¬ 1483 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1483 (by decide)
theorem exponent_1493 : ¬ 1493 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1493 (by decide)
theorem exponent_1499 : ¬ 1499 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1499 (by decide)
theorem exponent_1511 : ¬ 1511 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1511 (by decide)
theorem exponent_1531 : ¬ 1531 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1531 (by decide)
theorem exponent_1543 : ¬ 1543 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1543 (by decide)
theorem exponent_1559 : ¬ 1559 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1559 (by decide)
theorem exponent_1567 : ¬ 1567 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1567 (by decide)
theorem exponent_1579 : ¬ 1579 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1579 (by decide)
theorem exponent_1597 : ¬ 1597 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1597 (by decide)
theorem exponent_1613 : ¬ 1613 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1613 (by decide)
theorem exponent_1619 : ¬ 1619 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1619 (by decide)
theorem exponent_1621 : ¬ 1621 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1621 (by decide)
theorem exponent_1657 : ¬ 1657 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1657 (by decide)
theorem exponent_1663 : ¬ 1663 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1663 (by decide)
theorem exponent_1667 : ¬ 1667 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1667 (by decide)
theorem exponent_1693 : ¬ 1693 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1693 (by decide)
theorem exponent_1697 : ¬ 1697 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1697 (by decide)
theorem exponent_1699 : ¬ 1699 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1699 (by decide)
theorem exponent_1709 : ¬ 1709 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1709 (by decide)
theorem exponent_1747 : ¬ 1747 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1747 (by decide)
theorem exponent_1753 : ¬ 1753 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1753 (by decide)
theorem exponent_1777 : ¬ 1777 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1777 (by decide)
theorem exponent_1783 : ¬ 1783 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1783 (by decide)
theorem exponent_1787 : ¬ 1787 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1787 (by decide)
theorem exponent_1801 : ¬ 1801 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1801 (by decide)
theorem exponent_1811 : ¬ 1811 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1811 (by decide)
theorem exponent_1823 : ¬ 1823 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1823 (by decide)
theorem exponent_1847 : ¬ 1847 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1847 (by decide)
theorem exponent_1861 : ¬ 1861 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1861 (by decide)
theorem exponent_1871 : ¬ 1871 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1871 (by decide)
theorem exponent_1901 : ¬ 1901 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1901 (by decide)
theorem exponent_1913 : ¬ 1913 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1913 (by decide)
theorem exponent_1949 : ¬ 1949 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1949 (by decide)
theorem exponent_1951 : ¬ 1951 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1951 (by decide)
theorem exponent_1979 : ¬ 1979 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1979 (by decide)
theorem exponent_1987 : ¬ 1987 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1987 (by decide)
theorem exponent_1997 : ¬ 1997 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1997 (by decide)
theorem exponent_1999 : ¬ 1999 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1999 (by decide)
theorem exponent_2027 : ¬ 2027 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2027 (by decide)
theorem exponent_2029 : ¬ 2029 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2029 (by decide)
theorem exponent_2069 : ¬ 2069 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2069 (by decide)
theorem exponent_2081 : ¬ 2081 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2081 (by decide)
theorem exponent_2083 : ¬ 2083 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2083 (by decide)
theorem exponent_2087 : ¬ 2087 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2087 (by decide)
theorem exponent_2089 : ¬ 2089 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2089 (by decide)
theorem exponent_2099 : ¬ 2099 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2099 (by decide)
theorem exponent_2111 : ¬ 2111 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2111 (by decide)
theorem exponent_2113 : ¬ 2113 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2113 (by decide)
theorem exponent_2141 : ¬ 2141 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2141 (by decide)
theorem exponent_2153 : ¬ 2153 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2153 (by decide)
theorem exponent_2161 : ¬ 2161 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2161 (by decide)
theorem exponent_2179 : ¬ 2179 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2179 (by decide)
theorem exponent_2203 : ¬ 2203 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2203 (by decide)
theorem exponent_2207 : ¬ 2207 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2207 (by decide)
theorem exponent_2213 : ¬ 2213 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2213 (by decide)
theorem exponent_2221 : ¬ 2221 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2221 (by decide)
theorem exponent_2237 : ¬ 2237 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2237 (by decide)
theorem exponent_2251 : ¬ 2251 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2251 (by decide)
theorem exponent_2267 : ¬ 2267 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2267 (by decide)
theorem exponent_2269 : ¬ 2269 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2269 (by decide)
theorem exponent_2281 : ¬ 2281 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2281 (by decide)
theorem exponent_2287 : ¬ 2287 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2287 (by decide)
theorem exponent_2293 : ¬ 2293 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2293 (by decide)
theorem exponent_2297 : ¬ 2297 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2297 (by decide)
theorem exponent_2309 : ¬ 2309 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2309 (by decide)
theorem exponent_2311 : ¬ 2311 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2311 (by decide)
theorem exponent_2341 : ¬ 2341 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2341 (by decide)
theorem exponent_2347 : ¬ 2347 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2347 (by decide)
theorem exponent_2357 : ¬ 2357 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2357 (by decide)
theorem exponent_2381 : ¬ 2381 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2381 (by decide)
theorem exponent_2383 : ¬ 2383 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2383 (by decide)
theorem exponent_2389 : ¬ 2389 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2389 (by decide)
theorem exponent_2411 : ¬ 2411 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2411 (by decide)
theorem exponent_2423 : ¬ 2423 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2423 (by decide)
theorem exponent_2441 : ¬ 2441 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2441 (by decide)
theorem exponent_2447 : ¬ 2447 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2447 (by decide)
theorem exponent_2473 : ¬ 2473 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2473 (by decide)
theorem exponent_2531 : ¬ 2531 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2531 (by decide)
theorem exponent_2539 : ¬ 2539 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2539 (by decide)
theorem exponent_2543 : ¬ 2543 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2543 (by decide)
theorem exponent_2549 : ¬ 2549 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2549 (by decide)
theorem exponent_2551 : ¬ 2551 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2551 (by decide)
theorem exponent_2557 : ¬ 2557 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2557 (by decide)
theorem exponent_2579 : ¬ 2579 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2579 (by decide)
theorem exponent_2609 : ¬ 2609 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2609 (by decide)
theorem exponent_2621 : ¬ 2621 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2621 (by decide)
theorem exponent_2633 : ¬ 2633 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2633 (by decide)
theorem exponent_2647 : ¬ 2647 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2647 (by decide)
theorem exponent_2657 : ¬ 2657 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2657 (by decide)
theorem exponent_2659 : ¬ 2659 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2659 (by decide)
theorem exponent_2663 : ¬ 2663 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2663 (by decide)
theorem exponent_2689 : ¬ 2689 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2689 (by decide)
theorem exponent_2693 : ¬ 2693 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2693 (by decide)
theorem exponent_2707 : ¬ 2707 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2707 (by decide)
theorem exponent_2711 : ¬ 2711 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2711 (by decide)
theorem exponent_2713 : ¬ 2713 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2713 (by decide)
theorem exponent_2729 : ¬ 2729 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2729 (by decide)
theorem exponent_2741 : ¬ 2741 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2741 (by decide)
theorem exponent_2749 : ¬ 2749 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2749 (by decide)
theorem exponent_2767 : ¬ 2767 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2767 (by decide)
theorem exponent_2791 : ¬ 2791 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2791 (by decide)
theorem exponent_2797 : ¬ 2797 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2797 (by decide)
theorem exponent_2801 : ¬ 2801 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2801 (by decide)
theorem exponent_2819 : ¬ 2819 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2819 (by decide)
theorem exponent_2833 : ¬ 2833 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2833 (by decide)
theorem exponent_2837 : ¬ 2837 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2837 (by decide)
theorem exponent_2851 : ¬ 2851 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2851 (by decide)
theorem exponent_2857 : ¬ 2857 ∣ NumberField.RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 2857 (by decide)
def datum000 : Datum :=
  ⟨215, 1153, 1113, 878, prime_1153, exponent_1153, by decide, by decide, by decide⟩
def datum001 : Datum :=
  ⟨216, 1163, 243, 295, prime_1163, exponent_1163, by decide, by decide, by decide⟩
def datum002 : Datum :=
  ⟨217, 1171, 888, 617, prime_1171, exponent_1171, by decide, by decide, by decide⟩
def datum003 : Datum :=
  ⟨218, 1181, 348, 684, prime_1181, exponent_1181, by decide, by decide, by decide⟩
def datum004 : Datum :=
  ⟨219, 1181, 751, 332, prime_1181, exponent_1181, by decide, by decide, by decide⟩
def datum005 : Datum :=
  ⟨220, 1181, 912, 165, prime_1181, exponent_1181, by decide, by decide, by decide⟩
def datum006 : Datum :=
  ⟨221, 1193, 124, 335, prime_1193, exponent_1193, by decide, by decide, by decide⟩
def datum007 : Datum :=
  ⟨222, 1193, 592, 184, prime_1193, exponent_1193, by decide, by decide, by decide⟩
def datum008 : Datum :=
  ⟨223, 1193, 1167, 674, prime_1193, exponent_1193, by decide, by decide, by decide⟩
def datum009 : Datum :=
  ⟨224, 1201, 918, 763, prime_1201, exponent_1201, by decide, by decide, by decide⟩
def datum010 : Datum :=
  ⟨225, 1213, 297, 151, prime_1213, exponent_1213, by decide, by decide, by decide⟩
def datum011 : Datum :=
  ⟨226, 1237, 78, 1003, prime_1237, exponent_1237, by decide, by decide, by decide⟩
def datum012 : Datum :=
  ⟨227, 1237, 662, 473, prime_1237, exponent_1237, by decide, by decide, by decide⟩
def datum013 : Datum :=
  ⟨228, 1237, 667, 998, prime_1237, exponent_1237, by decide, by decide, by decide⟩
def datum014 : Datum :=
  ⟨229, 1249, 331, 463, prime_1249, exponent_1249, by decide, by decide, by decide⟩
def datum015 : Datum :=
  ⟨230, 1259, 420, 851, prime_1259, exponent_1259, by decide, by decide, by decide⟩
def datum016 : Datum :=
  ⟨231, 1259, 580, 1091, prime_1259, exponent_1259, by decide, by decide, by decide⟩
def datum017 : Datum :=
  ⟨232, 1259, 1076, 576, prime_1259, exponent_1259, by decide, by decide, by decide⟩
def datum018 : Datum :=
  ⟨233, 1283, 93, 531, prime_1283, exponent_1283, by decide, by decide, by decide⟩
def datum019 : Datum :=
  ⟨234, 1283, 334, 594, prime_1283, exponent_1283, by decide, by decide, by decide⟩
def datum020 : Datum :=
  ⟨235, 1283, 723, 158, prime_1283, exponent_1283, by decide, by decide, by decide⟩
def datum021 : Datum :=
  ⟨236, 1291, 989, 67, prime_1291, exponent_1291, by decide, by decide, by decide⟩
def datum022 : Datum :=
  ⟨237, 1297, 62, 1173, prime_1297, exponent_1297, by decide, by decide, by decide⟩
def datum023 : Datum :=
  ⟨238, 1297, 808, 263, prime_1297, exponent_1297, by decide, by decide, by decide⟩
def datum024 : Datum :=
  ⟨239, 1297, 1129, 1158, prime_1297, exponent_1297, by decide, by decide, by decide⟩
def datum025 : Datum :=
  ⟨240, 1301, 1073, 247, prime_1301, exponent_1301, by decide, by decide, by decide⟩
def datum026 : Datum :=
  ⟨241, 1303, 1162, 1040, prime_1303, exponent_1303, by decide, by decide, by decide⟩
def datum027 : Datum :=
  ⟨242, 1307, 443, 65, prime_1307, exponent_1307, by decide, by decide, by decide⟩
def datum028 : Datum :=
  ⟨243, 1319, 554, 1090, prime_1319, exponent_1319, by decide, by decide, by decide⟩
def datum029 : Datum :=
  ⟨244, 1321, 591, 184, prime_1321, exponent_1321, by decide, by decide, by decide⟩
def datum030 : Datum :=
  ⟨245, 1373, 23, 99, prime_1373, exponent_1373, by decide, by decide, by decide⟩
def datum031 : Datum :=
  ⟨246, 1423, 71, 1074, prime_1423, exponent_1423, by decide, by decide, by decide⟩
def datum032 : Datum :=
  ⟨247, 1433, 905, 297, prime_1433, exponent_1433, by decide, by decide, by decide⟩
def datum033 : Datum :=
  ⟨248, 1439, 230, 710, prime_1439, exponent_1439, by decide, by decide, by decide⟩
def datum034 : Datum :=
  ⟨249, 1447, 1377, 201, prime_1447, exponent_1447, by decide, by decide, by decide⟩
def datum035 : Datum :=
  ⟨250, 1451, 28, 1051, prime_1451, exponent_1451, by decide, by decide, by decide⟩
def datum036 : Datum :=
  ⟨251, 1451, 475, 722, prime_1451, exponent_1451, by decide, by decide, by decide⟩
def datum037 : Datum :=
  ⟨252, 1451, 1448, 1129, prime_1451, exponent_1451, by decide, by decide, by decide⟩
def datum038 : Datum :=
  ⟨253, 1459, 22, 907, prime_1459, exponent_1459, by decide, by decide, by decide⟩
def datum039 : Datum :=
  ⟨254, 1471, 1098, 143, prime_1471, exponent_1471, by decide, by decide, by decide⟩
def datum040 : Datum :=
  ⟨255, 1481, 47, 735, prime_1481, exponent_1481, by decide, by decide, by decide⟩
def datum041 : Datum :=
  ⟨256, 1483, 702, 72, prime_1483, exponent_1483, by decide, by decide, by decide⟩
def datum042 : Datum :=
  ⟨257, 1493, 485, 615, prime_1493, exponent_1493, by decide, by decide, by decide⟩
def datum043 : Datum :=
  ⟨258, 1499, 898, 1246, prime_1499, exponent_1499, by decide, by decide, by decide⟩
def datum044 : Datum :=
  ⟨259, 1511, 1131, 217, prime_1511, exponent_1511, by decide, by decide, by decide⟩
def datum045 : Datum :=
  ⟨260, 1531, 925, 56, prime_1531, exponent_1531, by decide, by decide, by decide⟩
def datum046 : Datum :=
  ⟨261, 1543, 145, 379, prime_1543, exponent_1543, by decide, by decide, by decide⟩
def datum047 : Datum :=
  ⟨262, 1559, 186, 494, prime_1559, exponent_1559, by decide, by decide, by decide⟩
def datum048 : Datum :=
  ⟨263, 1559, 223, 78, prime_1559, exponent_1559, by decide, by decide, by decide⟩
def datum049 : Datum :=
  ⟨264, 1559, 768, 987, prime_1559, exponent_1559, by decide, by decide, by decide⟩
def datum050 : Datum :=
  ⟨265, 1567, 1190, 1031, prime_1567, exponent_1567, by decide, by decide, by decide⟩
def datum051 : Datum :=
  ⟨266, 1579, 441, 215, prime_1579, exponent_1579, by decide, by decide, by decide⟩
def datum052 : Datum :=
  ⟨267, 1579, 498, 645, prime_1579, exponent_1579, by decide, by decide, by decide⟩
def datum053 : Datum :=
  ⟨268, 1579, 1088, 719, prime_1579, exponent_1579, by decide, by decide, by decide⟩
def datum054 : Datum :=
  ⟨269, 1597, 72, 677, prime_1597, exponent_1597, by decide, by decide, by decide⟩
def datum055 : Datum :=
  ⟨270, 1597, 415, 1302, prime_1597, exponent_1597, by decide, by decide, by decide⟩
def datum056 : Datum :=
  ⟨271, 1597, 1397, 1215, prime_1597, exponent_1597, by decide, by decide, by decide⟩
def datum057 : Datum :=
  ⟨272, 1613, 1384, 2, prime_1613, exponent_1613, by decide, by decide, by decide⟩
def datum058 : Datum :=
  ⟨273, 1619, 36, 389, prime_1619, exponent_1619, by decide, by decide, by decide⟩
def datum059 : Datum :=
  ⟨274, 1621, 109, 516, prime_1621, exponent_1621, by decide, by decide, by decide⟩
def datum060 : Datum :=
  ⟨275, 1621, 325, 492, prime_1621, exponent_1621, by decide, by decide, by decide⟩
def datum061 : Datum :=
  ⟨276, 1621, 857, 613, prime_1621, exponent_1621, by decide, by decide, by decide⟩
def datum062 : Datum :=
  ⟨277, 1657, 934, 1579, prime_1657, exponent_1657, by decide, by decide, by decide⟩
def datum063 : Datum :=
  ⟨278, 1663, 1496, 1208, prime_1663, exponent_1663, by decide, by decide, by decide⟩
def datum064 : Datum :=
  ⟨279, 1667, 1063, 728, prime_1667, exponent_1667, by decide, by decide, by decide⟩
def datum065 : Datum :=
  ⟨280, 1693, 675, 170, prime_1693, exponent_1693, by decide, by decide, by decide⟩
def datum066 : Datum :=
  ⟨281, 1697, 1669, 495, prime_1697, exponent_1697, by decide, by decide, by decide⟩
def datum067 : Datum :=
  ⟨282, 1699, 1529, 75, prime_1699, exponent_1699, by decide, by decide, by decide⟩
def datum068 : Datum :=
  ⟨283, 1709, 61, 321, prime_1709, exponent_1709, by decide, by decide, by decide⟩
def datum069 : Datum :=
  ⟨284, 1709, 392, 1489, prime_1709, exponent_1709, by decide, by decide, by decide⟩
def datum070 : Datum :=
  ⟨285, 1709, 1150, 1608, prime_1709, exponent_1709, by decide, by decide, by decide⟩
def datum071 : Datum :=
  ⟨286, 1747, 1069, 151, prime_1747, exponent_1747, by decide, by decide, by decide⟩
def datum072 : Datum :=
  ⟨287, 1747, 1079, 1576, prime_1747, exponent_1747, by decide, by decide, by decide⟩
def datum073 : Datum :=
  ⟨288, 1747, 1442, 20, prime_1747, exponent_1747, by decide, by decide, by decide⟩
def datum074 : Datum :=
  ⟨289, 1753, 1342, 740, prime_1753, exponent_1753, by decide, by decide, by decide⟩
def datum075 : Datum :=
  ⟨290, 1777, 1311, 417, prime_1777, exponent_1777, by decide, by decide, by decide⟩
def datum076 : Datum :=
  ⟨291, 1783, 1257, 1287, prime_1783, exponent_1783, by decide, by decide, by decide⟩
def datum077 : Datum :=
  ⟨292, 1787, 59, 1325, prime_1787, exponent_1787, by decide, by decide, by decide⟩
def datum078 : Datum :=
  ⟨293, 1801, 738, 424, prime_1801, exponent_1801, by decide, by decide, by decide⟩
def datum079 : Datum :=
  ⟨294, 1811, 130, 1478, prime_1811, exponent_1811, by decide, by decide, by decide⟩
def datum080 : Datum :=
  ⟨295, 1823, 87, 1775, prime_1823, exponent_1823, by decide, by decide, by decide⟩
def datum081 : Datum :=
  ⟨296, 1823, 243, 1558, prime_1823, exponent_1823, by decide, by decide, by decide⟩
def datum082 : Datum :=
  ⟨297, 1823, 928, 313, prime_1823, exponent_1823, by decide, by decide, by decide⟩
def datum083 : Datum :=
  ⟨298, 1847, 911, 174, prime_1847, exponent_1847, by decide, by decide, by decide⟩
def datum084 : Datum :=
  ⟨299, 1861, 948, 1287, prime_1861, exponent_1861, by decide, by decide, by decide⟩
def datum085 : Datum :=
  ⟨300, 1871, 470, 1154, prime_1871, exponent_1871, by decide, by decide, by decide⟩
def datum086 : Datum :=
  ⟨301, 1901, 951, 768, prime_1901, exponent_1901, by decide, by decide, by decide⟩
def datum087 : Datum :=
  ⟨302, 1901, 1049, 1846, prime_1901, exponent_1901, by decide, by decide, by decide⟩
def datum088 : Datum :=
  ⟨303, 1901, 1162, 1188, prime_1901, exponent_1901, by decide, by decide, by decide⟩
def datum089 : Datum :=
  ⟨304, 1913, 896, 1281, prime_1913, exponent_1913, by decide, by decide, by decide⟩
def datum090 : Datum :=
  ⟨305, 1949, 1700, 770, prime_1949, exponent_1949, by decide, by decide, by decide⟩
def datum091 : Datum :=
  ⟨306, 1951, 53, 763, prime_1951, exponent_1951, by decide, by decide, by decide⟩
def datum092 : Datum :=
  ⟨307, 1979, 634, 190, prime_1979, exponent_1979, by decide, by decide, by decide⟩
def datum093 : Datum :=
  ⟨308, 1979, 1311, 1499, prime_1979, exponent_1979, by decide, by decide, by decide⟩
def datum094 : Datum :=
  ⟨309, 1979, 1360, 290, prime_1979, exponent_1979, by decide, by decide, by decide⟩
def datum095 : Datum :=
  ⟨310, 1987, 969, 109, prime_1987, exponent_1987, by decide, by decide, by decide⟩
def datum096 : Datum :=
  ⟨311, 1997, 685, 1205, prime_1997, exponent_1997, by decide, by decide, by decide⟩
def datum097 : Datum :=
  ⟨312, 1999, 934, 1706, prime_1999, exponent_1999, by decide, by decide, by decide⟩
def datum098 : Datum :=
  ⟨313, 2027, 814, 1577, prime_2027, exponent_2027, by decide, by decide, by decide⟩
def datum099 : Datum :=
  ⟨314, 2029, 1888, 534, prime_2029, exponent_2029, by decide, by decide, by decide⟩
def datum100 : Datum :=
  ⟨315, 2069, 677, 565, prime_2069, exponent_2069, by decide, by decide, by decide⟩
def datum101 : Datum :=
  ⟨316, 2081, 586, 382, prime_2081, exponent_2081, by decide, by decide, by decide⟩
def datum102 : Datum :=
  ⟨317, 2083, 655, 316, prime_2083, exponent_2083, by decide, by decide, by decide⟩
def datum103 : Datum :=
  ⟨318, 2087, 382, 1302, prime_2087, exponent_2087, by decide, by decide, by decide⟩
def datum104 : Datum :=
  ⟨319, 2087, 482, 816, prime_2087, exponent_2087, by decide, by decide, by decide⟩
def datum105 : Datum :=
  ⟨320, 2087, 1163, 2056, prime_2087, exponent_2087, by decide, by decide, by decide⟩
def datum106 : Datum :=
  ⟨321, 2089, 1583, 1917, prime_2089, exponent_2089, by decide, by decide, by decide⟩
def datum107 : Datum :=
  ⟨322, 2099, 1964, 1918, prime_2099, exponent_2099, by decide, by decide, by decide⟩
def datum108 : Datum :=
  ⟨323, 2111, 18, 622, prime_2111, exponent_2111, by decide, by decide, by decide⟩
def datum109 : Datum :=
  ⟨324, 2113, 256, 1441, prime_2113, exponent_2113, by decide, by decide, by decide⟩
def datum110 : Datum :=
  ⟨325, 2113, 1491, 1596, prime_2113, exponent_2113, by decide, by decide, by decide⟩
def datum111 : Datum :=
  ⟨326, 2113, 1997, 1189, prime_2113, exponent_2113, by decide, by decide, by decide⟩
def datum112 : Datum :=
  ⟨327, 2141, 262, 873, prime_2141, exponent_2141, by decide, by decide, by decide⟩
def datum113 : Datum :=
  ⟨328, 2153, 1763, 1737, prime_2153, exponent_2153, by decide, by decide, by decide⟩
def datum114 : Datum :=
  ⟨329, 2161, 278, 1018, prime_2161, exponent_2161, by decide, by decide, by decide⟩
def datum115 : Datum :=
  ⟨330, 2179, 361, 1949, prime_2179, exponent_2179, by decide, by decide, by decide⟩
def datum116 : Datum :=
  ⟨331, 2203, 1353, 210, prime_2203, exponent_2203, by decide, by decide, by decide⟩
def datum117 : Datum :=
  ⟨332, 2207, 559, 455, prime_2207, exponent_2207, by decide, by decide, by decide⟩
def datum118 : Datum :=
  ⟨333, 2213, 316, 1140, prime_2213, exponent_2213, by decide, by decide, by decide⟩
def datum119 : Datum :=
  ⟨334, 2221, 772, 1114, prime_2221, exponent_2221, by decide, by decide, by decide⟩
def datum120 : Datum :=
  ⟨335, 2237, 171, 1489, prime_2237, exponent_2237, by decide, by decide, by decide⟩
def datum121 : Datum :=
  ⟨336, 2251, 1515, 1633, prime_2251, exponent_2251, by decide, by decide, by decide⟩
def datum122 : Datum :=
  ⟨337, 2267, 2170, 1265, prime_2267, exponent_2267, by decide, by decide, by decide⟩
def datum123 : Datum :=
  ⟨338, 2269, 1366, 617, prime_2269, exponent_2269, by decide, by decide, by decide⟩
def datum124 : Datum :=
  ⟨339, 2281, 277, 1910, prime_2281, exponent_2281, by decide, by decide, by decide⟩
def datum125 : Datum :=
  ⟨340, 2287, 914, 2191, prime_2287, exponent_2287, by decide, by decide, by decide⟩
def datum126 : Datum :=
  ⟨341, 2287, 1034, 1950, prime_2287, exponent_2287, by decide, by decide, by decide⟩
def datum127 : Datum :=
  ⟨342, 2287, 2112, 433, prime_2287, exponent_2287, by decide, by decide, by decide⟩
def datum128 : Datum :=
  ⟨343, 2293, 201, 1724, prime_2293, exponent_2293, by decide, by decide, by decide⟩
def datum129 : Datum :=
  ⟨344, 2293, 969, 1595, prime_2293, exponent_2293, by decide, by decide, by decide⟩
def datum130 : Datum :=
  ⟨345, 2293, 1162, 1267, prime_2293, exponent_2293, by decide, by decide, by decide⟩
def datum131 : Datum :=
  ⟨346, 2297, 1661, 1237, prime_2297, exponent_2297, by decide, by decide, by decide⟩
def datum132 : Datum :=
  ⟨347, 2309, 1947, 809, prime_2309, exponent_2309, by decide, by decide, by decide⟩
def datum133 : Datum :=
  ⟨348, 2311, 430, 1408, prime_2311, exponent_2311, by decide, by decide, by decide⟩
def datum134 : Datum :=
  ⟨349, 2341, 846, 1404, prime_2341, exponent_2341, by decide, by decide, by decide⟩
def datum135 : Datum :=
  ⟨350, 2347, 781, 1366, prime_2347, exponent_2347, by decide, by decide, by decide⟩
def datum136 : Datum :=
  ⟨351, 2347, 816, 494, prime_2347, exponent_2347, by decide, by decide, by decide⟩
def datum137 : Datum :=
  ⟨352, 2347, 1508, 487, prime_2347, exponent_2347, by decide, by decide, by decide⟩
def datum138 : Datum :=
  ⟨353, 2357, 476, 469, prime_2357, exponent_2357, by decide, by decide, by decide⟩
def datum139 : Datum :=
  ⟨354, 2357, 2176, 1355, prime_2357, exponent_2357, by decide, by decide, by decide⟩
def datum140 : Datum :=
  ⟨355, 2357, 2179, 533, prime_2357, exponent_2357, by decide, by decide, by decide⟩
def datum141 : Datum :=
  ⟨356, 2381, 1521, 385, prime_2381, exponent_2381, by decide, by decide, by decide⟩
def datum142 : Datum :=
  ⟨357, 2381, 1618, 1329, prime_2381, exponent_2381, by decide, by decide, by decide⟩
def datum143 : Datum :=
  ⟨358, 2381, 1666, 667, prime_2381, exponent_2381, by decide, by decide, by decide⟩
def datum144 : Datum :=
  ⟨359, 2383, 489, 2110, prime_2383, exponent_2383, by decide, by decide, by decide⟩
def datum145 : Datum :=
  ⟨360, 2389, 586, 2319, prime_2389, exponent_2389, by decide, by decide, by decide⟩
def datum146 : Datum :=
  ⟨361, 2411, 836, 1855, prime_2411, exponent_2411, by decide, by decide, by decide⟩
def datum147 : Datum :=
  ⟨362, 2423, 1077, 1000, prime_2423, exponent_2423, by decide, by decide, by decide⟩
def datum148 : Datum :=
  ⟨363, 2441, 1357, 133, prime_2441, exponent_2441, by decide, by decide, by decide⟩
def datum149 : Datum :=
  ⟨364, 2447, 951, 2091, prime_2447, exponent_2447, by decide, by decide, by decide⟩
def datum150 : Datum :=
  ⟨365, 2473, 1291, 2018, prime_2473, exponent_2473, by decide, by decide, by decide⟩
def datum151 : Datum :=
  ⟨366, 2531, 2387, 605, prime_2531, exponent_2531, by decide, by decide, by decide⟩
def datum152 : Datum :=
  ⟨367, 2539, 2238, 840, prime_2539, exponent_2539, by decide, by decide, by decide⟩
def datum153 : Datum :=
  ⟨368, 2543, 580, 2215, prime_2543, exponent_2543, by decide, by decide, by decide⟩
def datum154 : Datum :=
  ⟨369, 2549, 243, 664, prime_2549, exponent_2549, by decide, by decide, by decide⟩
def datum155 : Datum :=
  ⟨370, 2551, 483, 1388, prime_2551, exponent_2551, by decide, by decide, by decide⟩
def datum156 : Datum :=
  ⟨371, 2551, 737, 847, prime_2551, exponent_2551, by decide, by decide, by decide⟩
def datum157 : Datum :=
  ⟨372, 2551, 1538, 316, prime_2551, exponent_2551, by decide, by decide, by decide⟩
def datum158 : Datum :=
  ⟨373, 2557, 555, 963, prime_2557, exponent_2557, by decide, by decide, by decide⟩
def datum159 : Datum :=
  ⟨374, 2579, 835, 376, prime_2579, exponent_2579, by decide, by decide, by decide⟩
def datum160 : Datum :=
  ⟨375, 2579, 941, 2189, prime_2579, exponent_2579, by decide, by decide, by decide⟩
def datum161 : Datum :=
  ⟨376, 2579, 1646, 14, prime_2579, exponent_2579, by decide, by decide, by decide⟩
def datum162 : Datum :=
  ⟨377, 2609, 2012, 68, prime_2609, exponent_2609, by decide, by decide, by decide⟩
def datum163 : Datum :=
  ⟨378, 2621, 1165, 912, prime_2621, exponent_2621, by decide, by decide, by decide⟩
def datum164 : Datum :=
  ⟨379, 2633, 610, 859, prime_2633, exponent_2633, by decide, by decide, by decide⟩
def datum165 : Datum :=
  ⟨380, 2633, 1924, 2116, prime_2633, exponent_2633, by decide, by decide, by decide⟩
def datum166 : Datum :=
  ⟨381, 2633, 2396, 2291, prime_2633, exponent_2633, by decide, by decide, by decide⟩
def datum167 : Datum :=
  ⟨382, 2647, 456, 1453, prime_2647, exponent_2647, by decide, by decide, by decide⟩
def datum168 : Datum :=
  ⟨383, 2657, 847, 2046, prime_2657, exponent_2657, by decide, by decide, by decide⟩
def datum169 : Datum :=
  ⟨384, 2659, 71, 1309, prime_2659, exponent_2659, by decide, by decide, by decide⟩
def datum170 : Datum :=
  ⟨385, 2659, 1262, 446, prime_2659, exponent_2659, by decide, by decide, by decide⟩
def datum171 : Datum :=
  ⟨386, 2659, 2380, 904, prime_2659, exponent_2659, by decide, by decide, by decide⟩
def datum172 : Datum :=
  ⟨387, 2663, 1030, 2165, prime_2663, exponent_2663, by decide, by decide, by decide⟩
def datum173 : Datum :=
  ⟨388, 2689, 1128, 2331, prime_2689, exponent_2689, by decide, by decide, by decide⟩
def datum174 : Datum :=
  ⟨389, 2693, 48, 2096, prime_2693, exponent_2693, by decide, by decide, by decide⟩
def datum175 : Datum :=
  ⟨390, 2693, 374, 77, prime_2693, exponent_2693, by decide, by decide, by decide⟩
def datum176 : Datum :=
  ⟨391, 2693, 2626, 520, prime_2693, exponent_2693, by decide, by decide, by decide⟩
def datum177 : Datum :=
  ⟨392, 2707, 1136, 968, prime_2707, exponent_2707, by decide, by decide, by decide⟩
def datum178 : Datum :=
  ⟨393, 2707, 1790, 1050, prime_2707, exponent_2707, by decide, by decide, by decide⟩
def datum179 : Datum :=
  ⟨394, 2707, 2146, 689, prime_2707, exponent_2707, by decide, by decide, by decide⟩
def datum180 : Datum :=
  ⟨395, 2711, 1292, 1436, prime_2711, exponent_2711, by decide, by decide, by decide⟩
def datum181 : Datum :=
  ⟨396, 2713, 669, 2108, prime_2713, exponent_2713, by decide, by decide, by decide⟩
def datum182 : Datum :=
  ⟨397, 2729, 1368, 1857, prime_2729, exponent_2729, by decide, by decide, by decide⟩
def datum183 : Datum :=
  ⟨398, 2741, 373, 2044, prime_2741, exponent_2741, by decide, by decide, by decide⟩
def datum184 : Datum :=
  ⟨399, 2749, 1436, 2330, prime_2749, exponent_2749, by decide, by decide, by decide⟩
def datum185 : Datum :=
  ⟨400, 2767, 609, 2313, prime_2767, exponent_2767, by decide, by decide, by decide⟩
def datum186 : Datum :=
  ⟨401, 2767, 1584, 705, prime_2767, exponent_2767, by decide, by decide, by decide⟩
def datum187 : Datum :=
  ⟨402, 2767, 2556, 2516, prime_2767, exponent_2767, by decide, by decide, by decide⟩
def datum188 : Datum :=
  ⟨403, 2791, 1596, 1351, prime_2791, exponent_2791, by decide, by decide, by decide⟩
def datum189 : Datum :=
  ⟨404, 2797, 698, 362, prime_2797, exponent_2797, by decide, by decide, by decide⟩
def datum190 : Datum :=
  ⟨405, 2801, 504, 2744, prime_2801, exponent_2801, by decide, by decide, by decide⟩
def datum191 : Datum :=
  ⟨406, 2801, 1562, 1303, prime_2801, exponent_2801, by decide, by decide, by decide⟩
def datum192 : Datum :=
  ⟨407, 2801, 2137, 1555, prime_2801, exponent_2801, by decide, by decide, by decide⟩
def datum193 : Datum :=
  ⟨408, 2819, 560, 620, prime_2819, exponent_2819, by decide, by decide, by decide⟩
def datum194 : Datum :=
  ⟨409, 2819, 1281, 587, prime_2819, exponent_2819, by decide, by decide, by decide⟩
def datum195 : Datum :=
  ⟨410, 2819, 1780, 1612, prime_2819, exponent_2819, by decide, by decide, by decide⟩
def datum196 : Datum :=
  ⟨411, 2833, 2709, 1520, prime_2833, exponent_2833, by decide, by decide, by decide⟩
def datum197 : Datum :=
  ⟨412, 2837, 2232, 604, prime_2837, exponent_2837, by decide, by decide, by decide⟩
def datum198 : Datum :=
  ⟨413, 2851, 2816, 22, prime_2851, exponent_2851, by decide, by decide, by decide⟩
def datum199 : Datum :=
  ⟨414, 2857, 1247, 407, prime_2857, exponent_2857, by decide, by decide, by decide⟩

noncomputable def prime000 : HeightOneSpectrum (𝓞 K28Cubic.K) := datum000.primeIdeal
#print axioms Elkies28.K28R001.prime000

end Elkies28.K28R001
