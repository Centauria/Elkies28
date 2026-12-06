import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block18688
theorem hp208843 : Nat.Prime 208843 := by norm_num
theorem hc1208843 : (K28Cubic.c1 : ZMod 208843) ≠ 0 := by decide
theorem hpExp208843 : ¬ 208843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208877 : Nat.Prime 208877 := by norm_num
theorem hc1208877 : (K28Cubic.c1 : ZMod 208877) ≠ 0 := by decide
theorem hpExp208877 : ¬ 208877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208889 : Nat.Prime 208889 := by norm_num
theorem hc1208889 : (K28Cubic.c1 : ZMod 208889) ≠ 0 := by decide
theorem hpExp208889 : ¬ 208889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208891 : Nat.Prime 208891 := by norm_num
theorem hc1208891 : (K28Cubic.c1 : ZMod 208891) ≠ 0 := by decide
theorem hpExp208891 : ¬ 208891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208907 : Nat.Prime 208907 := by norm_num
theorem hc1208907 : (K28Cubic.c1 : ZMod 208907) ≠ 0 := by decide
theorem hpExp208907 : ¬ 208907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208927 : Nat.Prime 208927 := by norm_num
theorem hc1208927 : (K28Cubic.c1 : ZMod 208927) ≠ 0 := by decide
theorem hpExp208927 : ¬ 208927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208931 : Nat.Prime 208931 := by norm_num
theorem hc1208931 : (K28Cubic.c1 : ZMod 208931) ≠ 0 := by decide
theorem hpExp208931 : ¬ 208931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208963 : Nat.Prime 208963 := by norm_num
theorem hc1208963 : (K28Cubic.c1 : ZMod 208963) ≠ 0 := by decide
theorem hpExp208963 : ¬ 208963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208991 : Nat.Prime 208991 := by norm_num
theorem hc1208991 : (K28Cubic.c1 : ZMod 208991) ≠ 0 := by decide
theorem hpExp208991 : ¬ 208991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208993 : Nat.Prime 208993 := by norm_num
theorem hc1208993 : (K28Cubic.c1 : ZMod 208993) ≠ 0 := by decide
theorem hpExp208993 : ¬ 208993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp208997 : Nat.Prime 208997 := by norm_num
theorem hc1208997 : (K28Cubic.c1 : ZMod 208997) ≠ 0 := by decide
theorem hpExp208997 : ¬ 208997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 208997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209021 : Nat.Prime 209021 := by norm_num
theorem hc1209021 : (K28Cubic.c1 : ZMod 209021) ≠ 0 := by decide
theorem hpExp209021 : ¬ 209021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209029 : Nat.Prime 209029 := by norm_num
theorem hc1209029 : (K28Cubic.c1 : ZMod 209029) ≠ 0 := by decide
theorem hpExp209029 : ¬ 209029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209063 : Nat.Prime 209063 := by norm_num
theorem hc1209063 : (K28Cubic.c1 : ZMod 209063) ≠ 0 := by decide
theorem hpExp209063 : ¬ 209063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209123 : Nat.Prime 209123 := by norm_num
theorem hc1209123 : (K28Cubic.c1 : ZMod 209123) ≠ 0 := by decide
theorem hpExp209123 : ¬ 209123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209201 : Nat.Prime 209201 := by norm_num
theorem hc1209201 : (K28Cubic.c1 : ZMod 209201) ≠ 0 := by decide
theorem hpExp209201 : ¬ 209201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209203 : Nat.Prime 209203 := by norm_num
theorem hc1209203 : (K28Cubic.c1 : ZMod 209203) ≠ 0 := by decide
theorem hpExp209203 : ¬ 209203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209213 : Nat.Prime 209213 := by norm_num
theorem hc1209213 : (K28Cubic.c1 : ZMod 209213) ≠ 0 := by decide
theorem hpExp209213 : ¬ 209213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209221 : Nat.Prime 209221 := by norm_num
theorem hc1209221 : (K28Cubic.c1 : ZMod 209221) ≠ 0 := by decide
theorem hpExp209221 : ¬ 209221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209227 : Nat.Prime 209227 := by norm_num
theorem hc1209227 : (K28Cubic.c1 : ZMod 209227) ≠ 0 := by decide
theorem hpExp209227 : ¬ 209227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209233 : Nat.Prime 209233 := by norm_num
theorem hc1209233 : (K28Cubic.c1 : ZMod 209233) ≠ 0 := by decide
theorem hpExp209233 : ¬ 209233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209257 : Nat.Prime 209257 := by norm_num
theorem hc1209257 : (K28Cubic.c1 : ZMod 209257) ≠ 0 := by decide
theorem hpExp209257 : ¬ 209257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209267 : Nat.Prime 209267 := by norm_num
theorem hc1209267 : (K28Cubic.c1 : ZMod 209267) ≠ 0 := by decide
theorem hpExp209267 : ¬ 209267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209333 : Nat.Prime 209333 := by norm_num
theorem hc1209333 : (K28Cubic.c1 : ZMod 209333) ≠ 0 := by decide
theorem hpExp209333 : ¬ 209333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209353 : Nat.Prime 209353 := by norm_num
theorem hc1209353 : (K28Cubic.c1 : ZMod 209353) ≠ 0 := by decide
theorem hpExp209353 : ¬ 209353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209359 : Nat.Prime 209359 := by norm_num
theorem hc1209359 : (K28Cubic.c1 : ZMod 209359) ≠ 0 := by decide
theorem hpExp209359 : ¬ 209359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209371 : Nat.Prime 209371 := by norm_num
theorem hc1209371 : (K28Cubic.c1 : ZMod 209371) ≠ 0 := by decide
theorem hpExp209371 : ¬ 209371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209381 : Nat.Prime 209381 := by norm_num
theorem hc1209381 : (K28Cubic.c1 : ZMod 209381) ≠ 0 := by decide
theorem hpExp209381 : ¬ 209381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209393 : Nat.Prime 209393 := by norm_num
theorem hc1209393 : (K28Cubic.c1 : ZMod 209393) ≠ 0 := by decide
theorem hpExp209393 : ¬ 209393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209401 : Nat.Prime 209401 := by norm_num
theorem hc1209401 : (K28Cubic.c1 : ZMod 209401) ≠ 0 := by decide
theorem hpExp209401 : ¬ 209401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209431 : Nat.Prime 209431 := by norm_num
theorem hc1209431 : (K28Cubic.c1 : ZMod 209431) ≠ 0 := by decide
theorem hpExp209431 : ¬ 209431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209441 : Nat.Prime 209441 := by norm_num
theorem hc1209441 : (K28Cubic.c1 : ZMod 209441) ≠ 0 := by decide
theorem hpExp209441 : ¬ 209441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209471 : Nat.Prime 209471 := by norm_num
theorem hc1209471 : (K28Cubic.c1 : ZMod 209471) ≠ 0 := by decide
theorem hpExp209471 : ¬ 209471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209477 : Nat.Prime 209477 := by norm_num
theorem hc1209477 : (K28Cubic.c1 : ZMod 209477) ≠ 0 := by decide
theorem hpExp209477 : ¬ 209477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209497 : Nat.Prime 209497 := by norm_num
theorem hc1209497 : (K28Cubic.c1 : ZMod 209497) ≠ 0 := by decide
theorem hpExp209497 : ¬ 209497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209533 : Nat.Prime 209533 := by norm_num
theorem hc1209533 : (K28Cubic.c1 : ZMod 209533) ≠ 0 := by decide
theorem hpExp209533 : ¬ 209533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209543 : Nat.Prime 209543 := by norm_num
theorem hc1209543 : (K28Cubic.c1 : ZMod 209543) ≠ 0 := by decide
theorem hpExp209543 : ¬ 209543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209549 : Nat.Prime 209549 := by norm_num
theorem hc1209549 : (K28Cubic.c1 : ZMod 209549) ≠ 0 := by decide
theorem hpExp209549 : ¬ 209549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209567 : Nat.Prime 209567 := by norm_num
theorem hc1209567 : (K28Cubic.c1 : ZMod 209567) ≠ 0 := by decide
theorem hpExp209567 : ¬ 209567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209579 : Nat.Prime 209579 := by norm_num
theorem hc1209579 : (K28Cubic.c1 : ZMod 209579) ≠ 0 := by decide
theorem hpExp209579 : ¬ 209579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209581 : Nat.Prime 209581 := by norm_num
theorem hc1209581 : (K28Cubic.c1 : ZMod 209581) ≠ 0 := by decide
theorem hpExp209581 : ¬ 209581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209639 : Nat.Prime 209639 := by norm_num
theorem hc1209639 : (K28Cubic.c1 : ZMod 209639) ≠ 0 := by decide
theorem hpExp209639 : ¬ 209639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209669 : Nat.Prime 209669 := by norm_num
theorem hc1209669 : (K28Cubic.c1 : ZMod 209669) ≠ 0 := by decide
theorem hpExp209669 : ¬ 209669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209687 : Nat.Prime 209687 := by norm_num
theorem hc1209687 : (K28Cubic.c1 : ZMod 209687) ≠ 0 := by decide
theorem hpExp209687 : ¬ 209687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209701 : Nat.Prime 209701 := by norm_num
theorem hc1209701 : (K28Cubic.c1 : ZMod 209701) ≠ 0 := by decide
theorem hpExp209701 : ¬ 209701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209707 : Nat.Prime 209707 := by norm_num
theorem hc1209707 : (K28Cubic.c1 : ZMod 209707) ≠ 0 := by decide
theorem hpExp209707 : ¬ 209707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209743 : Nat.Prime 209743 := by norm_num
theorem hc1209743 : (K28Cubic.c1 : ZMod 209743) ≠ 0 := by decide
theorem hpExp209743 : ¬ 209743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209771 : Nat.Prime 209771 := by norm_num
theorem hc1209771 : (K28Cubic.c1 : ZMod 209771) ≠ 0 := by decide
theorem hpExp209771 : ¬ 209771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209801 : Nat.Prime 209801 := by norm_num
theorem hc1209801 : (K28Cubic.c1 : ZMod 209801) ≠ 0 := by decide
theorem hpExp209801 : ¬ 209801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209809 : Nat.Prime 209809 := by norm_num
theorem hc1209809 : (K28Cubic.c1 : ZMod 209809) ≠ 0 := by decide
theorem hpExp209809 : ¬ 209809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209813 : Nat.Prime 209813 := by norm_num
theorem hc1209813 : (K28Cubic.c1 : ZMod 209813) ≠ 0 := by decide
theorem hpExp209813 : ¬ 209813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209819 : Nat.Prime 209819 := by norm_num
theorem hc1209819 : (K28Cubic.c1 : ZMod 209819) ≠ 0 := by decide
theorem hpExp209819 : ¬ 209819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209821 : Nat.Prime 209821 := by norm_num
theorem hc1209821 : (K28Cubic.c1 : ZMod 209821) ≠ 0 := by decide
theorem hpExp209821 : ¬ 209821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209861 : Nat.Prime 209861 := by norm_num
theorem hc1209861 : (K28Cubic.c1 : ZMod 209861) ≠ 0 := by decide
theorem hpExp209861 : ¬ 209861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209917 : Nat.Prime 209917 := by norm_num
theorem hc1209917 : (K28Cubic.c1 : ZMod 209917) ≠ 0 := by decide
theorem hpExp209917 : ¬ 209917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209939 : Nat.Prime 209939 := by norm_num
theorem hc1209939 : (K28Cubic.c1 : ZMod 209939) ≠ 0 := by decide
theorem hpExp209939 : ¬ 209939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209953 : Nat.Prime 209953 := by norm_num
theorem hc1209953 : (K28Cubic.c1 : ZMod 209953) ≠ 0 := by decide
theorem hpExp209953 : ¬ 209953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209977 : Nat.Prime 209977 := by norm_num
theorem hc1209977 : (K28Cubic.c1 : ZMod 209977) ≠ 0 := by decide
theorem hpExp209977 : ¬ 209977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209983 : Nat.Prime 209983 := by norm_num
theorem hc1209983 : (K28Cubic.c1 : ZMod 209983) ≠ 0 := by decide
theorem hpExp209983 : ¬ 209983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp209987 : Nat.Prime 209987 := by norm_num
theorem hc1209987 : (K28Cubic.c1 : ZMod 209987) ≠ 0 := by decide
theorem hpExp209987 : ¬ 209987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 209987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210019 : Nat.Prime 210019 := by norm_num
theorem hc1210019 : (K28Cubic.c1 : ZMod 210019) ≠ 0 := by decide
theorem hpExp210019 : ¬ 210019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210031 : Nat.Prime 210031 := by norm_num
theorem hc1210031 : (K28Cubic.c1 : ZMod 210031) ≠ 0 := by decide
theorem hpExp210031 : ¬ 210031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210037 : Nat.Prime 210037 := by norm_num
theorem hc1210037 : (K28Cubic.c1 : ZMod 210037) ≠ 0 := by decide
theorem hpExp210037 : ¬ 210037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210053 : Nat.Prime 210053 := by norm_num
theorem hc1210053 : (K28Cubic.c1 : ZMod 210053) ≠ 0 := by decide
theorem hpExp210053 : ¬ 210053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210071 : Nat.Prime 210071 := by norm_num
theorem hc1210071 : (K28Cubic.c1 : ZMod 210071) ≠ 0 := by decide
theorem hpExp210071 : ¬ 210071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210097 : Nat.Prime 210097 := by norm_num
theorem hc1210097 : (K28Cubic.c1 : ZMod 210097) ≠ 0 := by decide
theorem hpExp210097 : ¬ 210097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210101 : Nat.Prime 210101 := by norm_num
theorem hc1210101 : (K28Cubic.c1 : ZMod 210101) ≠ 0 := by decide
theorem hpExp210101 : ¬ 210101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210109 : Nat.Prime 210109 := by norm_num
theorem hc1210109 : (K28Cubic.c1 : ZMod 210109) ≠ 0 := by decide
theorem hpExp210109 : ¬ 210109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210113 : Nat.Prime 210113 := by norm_num
theorem hc1210113 : (K28Cubic.c1 : ZMod 210113) ≠ 0 := by decide
theorem hpExp210113 : ¬ 210113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210127 : Nat.Prime 210127 := by norm_num
theorem hc1210127 : (K28Cubic.c1 : ZMod 210127) ≠ 0 := by decide
theorem hpExp210127 : ¬ 210127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210143 : Nat.Prime 210143 := by norm_num
theorem hc1210143 : (K28Cubic.c1 : ZMod 210143) ≠ 0 := by decide
theorem hpExp210143 : ¬ 210143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210157 : Nat.Prime 210157 := by norm_num
theorem hc1210157 : (K28Cubic.c1 : ZMod 210157) ≠ 0 := by decide
theorem hpExp210157 : ¬ 210157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210169 : Nat.Prime 210169 := by norm_num
theorem hc1210169 : (K28Cubic.c1 : ZMod 210169) ≠ 0 := by decide
theorem hpExp210169 : ¬ 210169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210187 : Nat.Prime 210187 := by norm_num
theorem hc1210187 : (K28Cubic.c1 : ZMod 210187) ≠ 0 := by decide
theorem hpExp210187 : ¬ 210187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210209 : Nat.Prime 210209 := by norm_num
theorem hc1210209 : (K28Cubic.c1 : ZMod 210209) ≠ 0 := by decide
theorem hpExp210209 : ¬ 210209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210229 : Nat.Prime 210229 := by norm_num
theorem hc1210229 : (K28Cubic.c1 : ZMod 210229) ≠ 0 := by decide
theorem hpExp210229 : ¬ 210229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210233 : Nat.Prime 210233 := by norm_num
theorem hc1210233 : (K28Cubic.c1 : ZMod 210233) ≠ 0 := by decide
theorem hpExp210233 : ¬ 210233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210257 : Nat.Prime 210257 := by norm_num
theorem hc1210257 : (K28Cubic.c1 : ZMod 210257) ≠ 0 := by decide
theorem hpExp210257 : ¬ 210257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210263 : Nat.Prime 210263 := by norm_num
theorem hc1210263 : (K28Cubic.c1 : ZMod 210263) ≠ 0 := by decide
theorem hpExp210263 : ¬ 210263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210277 : Nat.Prime 210277 := by norm_num
theorem hc1210277 : (K28Cubic.c1 : ZMod 210277) ≠ 0 := by decide
theorem hpExp210277 : ¬ 210277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210319 : Nat.Prime 210319 := by norm_num
theorem hc1210319 : (K28Cubic.c1 : ZMod 210319) ≠ 0 := by decide
theorem hpExp210319 : ¬ 210319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210323 : Nat.Prime 210323 := by norm_num
theorem hc1210323 : (K28Cubic.c1 : ZMod 210323) ≠ 0 := by decide
theorem hpExp210323 : ¬ 210323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210347 : Nat.Prime 210347 := by norm_num
theorem hc1210347 : (K28Cubic.c1 : ZMod 210347) ≠ 0 := by decide
theorem hpExp210347 : ¬ 210347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210391 : Nat.Prime 210391 := by norm_num
theorem hc1210391 : (K28Cubic.c1 : ZMod 210391) ≠ 0 := by decide
theorem hpExp210391 : ¬ 210391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210401 : Nat.Prime 210401 := by norm_num
theorem hc1210401 : (K28Cubic.c1 : ZMod 210401) ≠ 0 := by decide
theorem hpExp210401 : ¬ 210401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210403 : Nat.Prime 210403 := by norm_num
theorem hc1210403 : (K28Cubic.c1 : ZMod 210403) ≠ 0 := by decide
theorem hpExp210403 : ¬ 210403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210407 : Nat.Prime 210407 := by norm_num
theorem hc1210407 : (K28Cubic.c1 : ZMod 210407) ≠ 0 := by decide
theorem hpExp210407 : ¬ 210407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210421 : Nat.Prime 210421 := by norm_num
theorem hc1210421 : (K28Cubic.c1 : ZMod 210421) ≠ 0 := by decide
theorem hpExp210421 : ¬ 210421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210437 : Nat.Prime 210437 := by norm_num
theorem hc1210437 : (K28Cubic.c1 : ZMod 210437) ≠ 0 := by decide
theorem hpExp210437 : ¬ 210437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210461 : Nat.Prime 210461 := by norm_num
theorem hc1210461 : (K28Cubic.c1 : ZMod 210461) ≠ 0 := by decide
theorem hpExp210461 : ¬ 210461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210467 : Nat.Prime 210467 := by norm_num
theorem hc1210467 : (K28Cubic.c1 : ZMod 210467) ≠ 0 := by decide
theorem hpExp210467 : ¬ 210467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210499 : Nat.Prime 210499 := by norm_num
theorem hc1210499 : (K28Cubic.c1 : ZMod 210499) ≠ 0 := by decide
theorem hpExp210499 : ¬ 210499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210523 : Nat.Prime 210523 := by norm_num
theorem hc1210523 : (K28Cubic.c1 : ZMod 210523) ≠ 0 := by decide
theorem hpExp210523 : ¬ 210523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210527 : Nat.Prime 210527 := by norm_num
theorem hc1210527 : (K28Cubic.c1 : ZMod 210527) ≠ 0 := by decide
theorem hpExp210527 : ¬ 210527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210533 : Nat.Prime 210533 := by norm_num
theorem hc1210533 : (K28Cubic.c1 : ZMod 210533) ≠ 0 := by decide
theorem hpExp210533 : ¬ 210533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210557 : Nat.Prime 210557 := by norm_num
theorem hc1210557 : (K28Cubic.c1 : ZMod 210557) ≠ 0 := by decide
theorem hpExp210557 : ¬ 210557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210599 : Nat.Prime 210599 := by norm_num
theorem hc1210599 : (K28Cubic.c1 : ZMod 210599) ≠ 0 := by decide
theorem hpExp210599 : ¬ 210599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210601 : Nat.Prime 210601 := by norm_num
theorem hc1210601 : (K28Cubic.c1 : ZMod 210601) ≠ 0 := by decide
theorem hpExp210601 : ¬ 210601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210619 : Nat.Prime 210619 := by norm_num
theorem hc1210619 : (K28Cubic.c1 : ZMod 210619) ≠ 0 := by decide
theorem hpExp210619 : ¬ 210619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210643 : Nat.Prime 210643 := by norm_num
theorem hc1210643 : (K28Cubic.c1 : ZMod 210643) ≠ 0 := by decide
theorem hpExp210643 : ¬ 210643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210709 : Nat.Prime 210709 := by norm_num
theorem hc1210709 : (K28Cubic.c1 : ZMod 210709) ≠ 0 := by decide
theorem hpExp210709 : ¬ 210709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210719 : Nat.Prime 210719 := by norm_num
theorem hc1210719 : (K28Cubic.c1 : ZMod 210719) ≠ 0 := by decide
theorem hpExp210719 : ¬ 210719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210739 : Nat.Prime 210739 := by norm_num
theorem hc1210739 : (K28Cubic.c1 : ZMod 210739) ≠ 0 := by decide
theorem hpExp210739 : ¬ 210739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210761 : Nat.Prime 210761 := by norm_num
theorem hc1210761 : (K28Cubic.c1 : ZMod 210761) ≠ 0 := by decide
theorem hpExp210761 : ¬ 210761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210773 : Nat.Prime 210773 := by norm_num
theorem hc1210773 : (K28Cubic.c1 : ZMod 210773) ≠ 0 := by decide
theorem hpExp210773 : ¬ 210773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210809 : Nat.Prime 210809 := by norm_num
theorem hc1210809 : (K28Cubic.c1 : ZMod 210809) ≠ 0 := by decide
theorem hpExp210809 : ¬ 210809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210839 : Nat.Prime 210839 := by norm_num
theorem hc1210839 : (K28Cubic.c1 : ZMod 210839) ≠ 0 := by decide
theorem hpExp210839 : ¬ 210839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210857 : Nat.Prime 210857 := by norm_num
theorem hc1210857 : (K28Cubic.c1 : ZMod 210857) ≠ 0 := by decide
theorem hpExp210857 : ¬ 210857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210869 : Nat.Prime 210869 := by norm_num
theorem hc1210869 : (K28Cubic.c1 : ZMod 210869) ≠ 0 := by decide
theorem hpExp210869 : ¬ 210869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210901 : Nat.Prime 210901 := by norm_num
theorem hc1210901 : (K28Cubic.c1 : ZMod 210901) ≠ 0 := by decide
theorem hpExp210901 : ¬ 210901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210907 : Nat.Prime 210907 := by norm_num
theorem hc1210907 : (K28Cubic.c1 : ZMod 210907) ≠ 0 := by decide
theorem hpExp210907 : ¬ 210907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210913 : Nat.Prime 210913 := by norm_num
theorem hc1210913 : (K28Cubic.c1 : ZMod 210913) ≠ 0 := by decide
theorem hpExp210913 : ¬ 210913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210923 : Nat.Prime 210923 := by norm_num
theorem hc1210923 : (K28Cubic.c1 : ZMod 210923) ≠ 0 := by decide
theorem hpExp210923 : ¬ 210923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp210943 : Nat.Prime 210943 := by norm_num
theorem hc1210943 : (K28Cubic.c1 : ZMod 210943) ≠ 0 := by decide
theorem hpExp210943 : ¬ 210943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 210943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211007 : Nat.Prime 211007 := by norm_num
theorem hc1211007 : (K28Cubic.c1 : ZMod 211007) ≠ 0 := by decide
theorem hpExp211007 : ¬ 211007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211049 : Nat.Prime 211049 := by norm_num
theorem hc1211049 : (K28Cubic.c1 : ZMod 211049) ≠ 0 := by decide
theorem hpExp211049 : ¬ 211049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211051 : Nat.Prime 211051 := by norm_num
theorem hc1211051 : (K28Cubic.c1 : ZMod 211051) ≠ 0 := by decide
theorem hpExp211051 : ¬ 211051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211067 : Nat.Prime 211067 := by norm_num
theorem hc1211067 : (K28Cubic.c1 : ZMod 211067) ≠ 0 := by decide
theorem hpExp211067 : ¬ 211067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211073 : Nat.Prime 211073 := by norm_num
theorem hc1211073 : (K28Cubic.c1 : ZMod 211073) ≠ 0 := by decide
theorem hpExp211073 : ¬ 211073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211097 : Nat.Prime 211097 := by norm_num
theorem hc1211097 : (K28Cubic.c1 : ZMod 211097) ≠ 0 := by decide
theorem hpExp211097 : ¬ 211097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211151 : Nat.Prime 211151 := by norm_num
theorem hc1211151 : (K28Cubic.c1 : ZMod 211151) ≠ 0 := by decide
theorem hpExp211151 : ¬ 211151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211153 : Nat.Prime 211153 := by norm_num
theorem hc1211153 : (K28Cubic.c1 : ZMod 211153) ≠ 0 := by decide
theorem hpExp211153 : ¬ 211153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211177 : Nat.Prime 211177 := by norm_num
theorem hc1211177 : (K28Cubic.c1 : ZMod 211177) ≠ 0 := by decide
theorem hpExp211177 : ¬ 211177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211187 : Nat.Prime 211187 := by norm_num
theorem hc1211187 : (K28Cubic.c1 : ZMod 211187) ≠ 0 := by decide
theorem hpExp211187 : ¬ 211187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211193 : Nat.Prime 211193 := by norm_num
theorem hc1211193 : (K28Cubic.c1 : ZMod 211193) ≠ 0 := by decide
theorem hpExp211193 : ¬ 211193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211199 : Nat.Prime 211199 := by norm_num
theorem hc1211199 : (K28Cubic.c1 : ZMod 211199) ≠ 0 := by decide
theorem hpExp211199 : ¬ 211199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211217 : Nat.Prime 211217 := by norm_num
theorem hc1211217 : (K28Cubic.c1 : ZMod 211217) ≠ 0 := by decide
theorem hpExp211217 : ¬ 211217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211231 : Nat.Prime 211231 := by norm_num
theorem hc1211231 : (K28Cubic.c1 : ZMod 211231) ≠ 0 := by decide
theorem hpExp211231 : ¬ 211231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211241 : Nat.Prime 211241 := by norm_num
theorem hc1211241 : (K28Cubic.c1 : ZMod 211241) ≠ 0 := by decide
theorem hpExp211241 : ¬ 211241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211247 : Nat.Prime 211247 := by norm_num
theorem hc1211247 : (K28Cubic.c1 : ZMod 211247) ≠ 0 := by decide
theorem hpExp211247 : ¬ 211247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211271 : Nat.Prime 211271 := by norm_num
theorem hc1211271 : (K28Cubic.c1 : ZMod 211271) ≠ 0 := by decide
theorem hpExp211271 : ¬ 211271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211283 : Nat.Prime 211283 := by norm_num
theorem hc1211283 : (K28Cubic.c1 : ZMod 211283) ≠ 0 := by decide
theorem hpExp211283 : ¬ 211283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211291 : Nat.Prime 211291 := by norm_num
theorem hc1211291 : (K28Cubic.c1 : ZMod 211291) ≠ 0 := by decide
theorem hpExp211291 : ¬ 211291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211297 : Nat.Prime 211297 := by norm_num
theorem hc1211297 : (K28Cubic.c1 : ZMod 211297) ≠ 0 := by decide
theorem hpExp211297 : ¬ 211297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211313 : Nat.Prime 211313 := by norm_num
theorem hc1211313 : (K28Cubic.c1 : ZMod 211313) ≠ 0 := by decide
theorem hpExp211313 : ¬ 211313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211333 : Nat.Prime 211333 := by norm_num
theorem hc1211333 : (K28Cubic.c1 : ZMod 211333) ≠ 0 := by decide
theorem hpExp211333 : ¬ 211333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211369 : Nat.Prime 211369 := by norm_num
theorem hc1211369 : (K28Cubic.c1 : ZMod 211369) ≠ 0 := by decide
theorem hpExp211369 : ¬ 211369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211373 : Nat.Prime 211373 := by norm_num
theorem hc1211373 : (K28Cubic.c1 : ZMod 211373) ≠ 0 := by decide
theorem hpExp211373 : ¬ 211373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211403 : Nat.Prime 211403 := by norm_num
theorem hc1211403 : (K28Cubic.c1 : ZMod 211403) ≠ 0 := by decide
theorem hpExp211403 : ¬ 211403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211433 : Nat.Prime 211433 := by norm_num
theorem hc1211433 : (K28Cubic.c1 : ZMod 211433) ≠ 0 := by decide
theorem hpExp211433 : ¬ 211433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211469 : Nat.Prime 211469 := by norm_num
theorem hc1211469 : (K28Cubic.c1 : ZMod 211469) ≠ 0 := by decide
theorem hpExp211469 : ¬ 211469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211499 : Nat.Prime 211499 := by norm_num
theorem hc1211499 : (K28Cubic.c1 : ZMod 211499) ≠ 0 := by decide
theorem hpExp211499 : ¬ 211499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211501 : Nat.Prime 211501 := by norm_num
theorem hc1211501 : (K28Cubic.c1 : ZMod 211501) ≠ 0 := by decide
theorem hpExp211501 : ¬ 211501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211543 : Nat.Prime 211543 := by norm_num
theorem hc1211543 : (K28Cubic.c1 : ZMod 211543) ≠ 0 := by decide
theorem hpExp211543 : ¬ 211543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211559 : Nat.Prime 211559 := by norm_num
theorem hc1211559 : (K28Cubic.c1 : ZMod 211559) ≠ 0 := by decide
theorem hpExp211559 : ¬ 211559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211597 : Nat.Prime 211597 := by norm_num
theorem hc1211597 : (K28Cubic.c1 : ZMod 211597) ≠ 0 := by decide
theorem hpExp211597 : ¬ 211597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211639 : Nat.Prime 211639 := by norm_num
theorem hc1211639 : (K28Cubic.c1 : ZMod 211639) ≠ 0 := by decide
theorem hpExp211639 : ¬ 211639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211643 : Nat.Prime 211643 := by norm_num
theorem hc1211643 : (K28Cubic.c1 : ZMod 211643) ≠ 0 := by decide
theorem hpExp211643 : ¬ 211643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211657 : Nat.Prime 211657 := by norm_num
theorem hc1211657 : (K28Cubic.c1 : ZMod 211657) ≠ 0 := by decide
theorem hpExp211657 : ¬ 211657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211661 : Nat.Prime 211661 := by norm_num
theorem hc1211661 : (K28Cubic.c1 : ZMod 211661) ≠ 0 := by decide
theorem hpExp211661 : ¬ 211661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211663 : Nat.Prime 211663 := by norm_num
theorem hc1211663 : (K28Cubic.c1 : ZMod 211663) ≠ 0 := by decide
theorem hpExp211663 : ¬ 211663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211681 : Nat.Prime 211681 := by norm_num
theorem hc1211681 : (K28Cubic.c1 : ZMod 211681) ≠ 0 := by decide
theorem hpExp211681 : ¬ 211681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211693 : Nat.Prime 211693 := by norm_num
theorem hc1211693 : (K28Cubic.c1 : ZMod 211693) ≠ 0 := by decide
theorem hpExp211693 : ¬ 211693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211711 : Nat.Prime 211711 := by norm_num
theorem hc1211711 : (K28Cubic.c1 : ZMod 211711) ≠ 0 := by decide
theorem hpExp211711 : ¬ 211711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211723 : Nat.Prime 211723 := by norm_num
theorem hc1211723 : (K28Cubic.c1 : ZMod 211723) ≠ 0 := by decide
theorem hpExp211723 : ¬ 211723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211741 : Nat.Prime 211741 := by norm_num
theorem hc1211741 : (K28Cubic.c1 : ZMod 211741) ≠ 0 := by decide
theorem hpExp211741 : ¬ 211741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211747 : Nat.Prime 211747 := by norm_num
theorem hc1211747 : (K28Cubic.c1 : ZMod 211747) ≠ 0 := by decide
theorem hpExp211747 : ¬ 211747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211777 : Nat.Prime 211777 := by norm_num
theorem hc1211777 : (K28Cubic.c1 : ZMod 211777) ≠ 0 := by decide
theorem hpExp211777 : ¬ 211777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211781 : Nat.Prime 211781 := by norm_num
theorem hc1211781 : (K28Cubic.c1 : ZMod 211781) ≠ 0 := by decide
theorem hpExp211781 : ¬ 211781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211789 : Nat.Prime 211789 := by norm_num
theorem hc1211789 : (K28Cubic.c1 : ZMod 211789) ≠ 0 := by decide
theorem hpExp211789 : ¬ 211789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211801 : Nat.Prime 211801 := by norm_num
theorem hc1211801 : (K28Cubic.c1 : ZMod 211801) ≠ 0 := by decide
theorem hpExp211801 : ¬ 211801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211811 : Nat.Prime 211811 := by norm_num
theorem hc1211811 : (K28Cubic.c1 : ZMod 211811) ≠ 0 := by decide
theorem hpExp211811 : ¬ 211811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211867 : Nat.Prime 211867 := by norm_num
theorem hc1211867 : (K28Cubic.c1 : ZMod 211867) ≠ 0 := by decide
theorem hpExp211867 : ¬ 211867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211877 : Nat.Prime 211877 := by norm_num
theorem hc1211877 : (K28Cubic.c1 : ZMod 211877) ≠ 0 := by decide
theorem hpExp211877 : ¬ 211877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211891 : Nat.Prime 211891 := by norm_num
theorem hc1211891 : (K28Cubic.c1 : ZMod 211891) ≠ 0 := by decide
theorem hpExp211891 : ¬ 211891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211931 : Nat.Prime 211931 := by norm_num
theorem hc1211931 : (K28Cubic.c1 : ZMod 211931) ≠ 0 := by decide
theorem hpExp211931 : ¬ 211931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211933 : Nat.Prime 211933 := by norm_num
theorem hc1211933 : (K28Cubic.c1 : ZMod 211933) ≠ 0 := by decide
theorem hpExp211933 : ¬ 211933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211943 : Nat.Prime 211943 := by norm_num
theorem hc1211943 : (K28Cubic.c1 : ZMod 211943) ≠ 0 := by decide
theorem hpExp211943 : ¬ 211943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211949 : Nat.Prime 211949 := by norm_num
theorem hc1211949 : (K28Cubic.c1 : ZMod 211949) ≠ 0 := by decide
theorem hpExp211949 : ¬ 211949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp211979 : Nat.Prime 211979 := by norm_num
theorem hc1211979 : (K28Cubic.c1 : ZMod 211979) ≠ 0 := by decide
theorem hpExp211979 : ¬ 211979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 211979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block18688

/-- Raw-root certificates 18688 through 18943; original columns are stored explicitly. -/
def cert18688 : Fin 256 → RootCert := ![
  { original := ⟨18705, by norm_num⟩, p := 208843, hp := Block18688.hp208843, r := 56765, t := 114568, hrt := by decide, hc1 := Block18688.hc1208843, hpExp := Block18688.hpExp208843, ht := by decide },
  { original := ⟨18706, by norm_num⟩, p := 208843, hp := Block18688.hp208843, r := 108186, t := 87421, hrt := by decide, hc1 := Block18688.hc1208843, hpExp := Block18688.hpExp208843, ht := by decide },
  { original := ⟨18707, by norm_num⟩, p := 208843, hp := Block18688.hp208843, r := 140282, t := 6854, hrt := by decide, hc1 := Block18688.hc1208843, hpExp := Block18688.hpExp208843, ht := by decide },
  { original := ⟨18708, by norm_num⟩, p := 208877, hp := Block18688.hp208877, r := 130891, t := 163304, hrt := by decide, hc1 := Block18688.hc1208877, hpExp := Block18688.hpExp208877, ht := by decide },
  { original := ⟨18709, by norm_num⟩, p := 208889, hp := Block18688.hp208889, r := 80755, t := 85712, hrt := by decide, hc1 := Block18688.hc1208889, hpExp := Block18688.hpExp208889, ht := by decide },
  { original := ⟨18710, by norm_num⟩, p := 208889, hp := Block18688.hp208889, r := 94093, t := 185559, hrt := by decide, hc1 := Block18688.hc1208889, hpExp := Block18688.hpExp208889, ht := by decide },
  { original := ⟨18711, by norm_num⟩, p := 208889, hp := Block18688.hp208889, r := 201868, t := 146507, hrt := by decide, hc1 := Block18688.hc1208889, hpExp := Block18688.hpExp208889, ht := by decide },
  { original := ⟨18712, by norm_num⟩, p := 208891, hp := Block18688.hp208891, r := 190651, t := 56099, hrt := by decide, hc1 := Block18688.hc1208891, hpExp := Block18688.hpExp208891, ht := by decide },
  { original := ⟨18713, by norm_num⟩, p := 208907, hp := Block18688.hp208907, r := 160528, t := 151250, hrt := by decide, hc1 := Block18688.hc1208907, hpExp := Block18688.hpExp208907, ht := by decide },
  { original := ⟨18714, by norm_num⟩, p := 208927, hp := Block18688.hp208927, r := 190082, t := 3840, hrt := by decide, hc1 := Block18688.hc1208927, hpExp := Block18688.hpExp208927, ht := by decide },
  { original := ⟨18715, by norm_num⟩, p := 208931, hp := Block18688.hp208931, r := 129097, t := 23890, hrt := by decide, hc1 := Block18688.hc1208931, hpExp := Block18688.hpExp208931, ht := by decide },
  { original := ⟨18716, by norm_num⟩, p := 208963, hp := Block18688.hp208963, r := 95299, t := 118706, hrt := by decide, hc1 := Block18688.hc1208963, hpExp := Block18688.hpExp208963, ht := by decide },
  { original := ⟨18717, by norm_num⟩, p := 208991, hp := Block18688.hp208991, r := 146474, t := 47105, hrt := by decide, hc1 := Block18688.hc1208991, hpExp := Block18688.hpExp208991, ht := by decide },
  { original := ⟨18718, by norm_num⟩, p := 208993, hp := Block18688.hp208993, r := 16971, t := 163604, hrt := by decide, hc1 := Block18688.hc1208993, hpExp := Block18688.hpExp208993, ht := by decide },
  { original := ⟨18719, by norm_num⟩, p := 208997, hp := Block18688.hp208997, r := 53894, t := 68256, hrt := by decide, hc1 := Block18688.hc1208997, hpExp := Block18688.hpExp208997, ht := by decide },
  { original := ⟨18720, by norm_num⟩, p := 208997, hp := Block18688.hp208997, r := 74149, t := 149836, hrt := by decide, hc1 := Block18688.hc1208997, hpExp := Block18688.hpExp208997, ht := by decide },
  { original := ⟨18721, by norm_num⟩, p := 208997, hp := Block18688.hp208997, r := 93471, t := 199902, hrt := by decide, hc1 := Block18688.hc1208997, hpExp := Block18688.hpExp208997, ht := by decide },
  { original := ⟨18722, by norm_num⟩, p := 209021, hp := Block18688.hp209021, r := 179117, t := 195987, hrt := by decide, hc1 := Block18688.hc1209021, hpExp := Block18688.hpExp209021, ht := by decide },
  { original := ⟨18723, by norm_num⟩, p := 209029, hp := Block18688.hp209029, r := 117042, t := 38888, hrt := by decide, hc1 := Block18688.hc1209029, hpExp := Block18688.hpExp209029, ht := by decide },
  { original := ⟨18724, by norm_num⟩, p := 209063, hp := Block18688.hp209063, r := 48462, t := 69647, hrt := by decide, hc1 := Block18688.hc1209063, hpExp := Block18688.hpExp209063, ht := by decide },
  { original := ⟨18725, by norm_num⟩, p := 209063, hp := Block18688.hp209063, r := 157593, t := 14961, hrt := by decide, hc1 := Block18688.hc1209063, hpExp := Block18688.hpExp209063, ht := by decide },
  { original := ⟨18726, by norm_num⟩, p := 209063, hp := Block18688.hp209063, r := 170362, t := 124455, hrt := by decide, hc1 := Block18688.hc1209063, hpExp := Block18688.hpExp209063, ht := by decide },
  { original := ⟨18727, by norm_num⟩, p := 209123, hp := Block18688.hp209123, r := 19035, t := 168081, hrt := by decide, hc1 := Block18688.hc1209123, hpExp := Block18688.hpExp209123, ht := by decide },
  { original := ⟨18728, by norm_num⟩, p := 209123, hp := Block18688.hp209123, r := 112535, t := 31769, hrt := by decide, hc1 := Block18688.hc1209123, hpExp := Block18688.hpExp209123, ht := by decide },
  { original := ⟨18729, by norm_num⟩, p := 209123, hp := Block18688.hp209123, r := 164552, t := 9273, hrt := by decide, hc1 := Block18688.hc1209123, hpExp := Block18688.hpExp209123, ht := by decide },
  { original := ⟨18730, by norm_num⟩, p := 209201, hp := Block18688.hp209201, r := 141690, t := 197486, hrt := by decide, hc1 := Block18688.hc1209201, hpExp := Block18688.hpExp209201, ht := by decide },
  { original := ⟨18731, by norm_num⟩, p := 209203, hp := Block18688.hp209203, r := 72075, t := 181436, hrt := by decide, hc1 := Block18688.hc1209203, hpExp := Block18688.hpExp209203, ht := by decide },
  { original := ⟨18732, by norm_num⟩, p := 209213, hp := Block18688.hp209213, r := 82960, t := 158258, hrt := by decide, hc1 := Block18688.hc1209213, hpExp := Block18688.hpExp209213, ht := by decide },
  { original := ⟨18733, by norm_num⟩, p := 209221, hp := Block18688.hp209221, r := 61810, t := 187632, hrt := by decide, hc1 := Block18688.hc1209221, hpExp := Block18688.hpExp209221, ht := by decide },
  { original := ⟨18734, by norm_num⟩, p := 209227, hp := Block18688.hp209227, r := 73923, t := 12047, hrt := by decide, hc1 := Block18688.hc1209227, hpExp := Block18688.hpExp209227, ht := by decide },
  { original := ⟨18735, by norm_num⟩, p := 209233, hp := Block18688.hp209233, r := 174107, t := 54900, hrt := by decide, hc1 := Block18688.hc1209233, hpExp := Block18688.hpExp209233, ht := by decide },
  { original := ⟨18736, by norm_num⟩, p := 209257, hp := Block18688.hp209257, r := 69937, t := 188856, hrt := by decide, hc1 := Block18688.hc1209257, hpExp := Block18688.hpExp209257, ht := by decide },
  { original := ⟨18737, by norm_num⟩, p := 209257, hp := Block18688.hp209257, r := 76385, t := 3253, hrt := by decide, hc1 := Block18688.hc1209257, hpExp := Block18688.hpExp209257, ht := by decide },
  { original := ⟨18738, by norm_num⟩, p := 209257, hp := Block18688.hp209257, r := 164056, t := 17148, hrt := by decide, hc1 := Block18688.hc1209257, hpExp := Block18688.hpExp209257, ht := by decide },
  { original := ⟨18739, by norm_num⟩, p := 209267, hp := Block18688.hp209267, r := 5124, t := 99530, hrt := by decide, hc1 := Block18688.hc1209267, hpExp := Block18688.hpExp209267, ht := by decide },
  { original := ⟨18740, by norm_num⟩, p := 209333, hp := Block18688.hp209333, r := 205544, t := 13559, hrt := by decide, hc1 := Block18688.hc1209333, hpExp := Block18688.hpExp209333, ht := by decide },
  { original := ⟨18741, by norm_num⟩, p := 209353, hp := Block18688.hp209353, r := 42485, t := 206820, hrt := by decide, hc1 := Block18688.hc1209353, hpExp := Block18688.hpExp209353, ht := by decide },
  { original := ⟨18742, by norm_num⟩, p := 209353, hp := Block18688.hp209353, r := 103864, t := 69409, hrt := by decide, hc1 := Block18688.hc1209353, hpExp := Block18688.hpExp209353, ht := by decide },
  { original := ⟨18743, by norm_num⟩, p := 209353, hp := Block18688.hp209353, r := 157590, t := 142477, hrt := by decide, hc1 := Block18688.hc1209353, hpExp := Block18688.hpExp209353, ht := by decide },
  { original := ⟨18744, by norm_num⟩, p := 209359, hp := Block18688.hp209359, r := 203919, t := 124605, hrt := by decide, hc1 := Block18688.hc1209359, hpExp := Block18688.hpExp209359, ht := by decide },
  { original := ⟨18745, by norm_num⟩, p := 209371, hp := Block18688.hp209371, r := 31563, t := 58101, hrt := by decide, hc1 := Block18688.hc1209371, hpExp := Block18688.hpExp209371, ht := by decide },
  { original := ⟨18746, by norm_num⟩, p := 209371, hp := Block18688.hp209371, r := 57893, t := 35013, hrt := by decide, hc1 := Block18688.hc1209371, hpExp := Block18688.hpExp209371, ht := by decide },
  { original := ⟨18747, by norm_num⟩, p := 209371, hp := Block18688.hp209371, r := 180343, t := 116257, hrt := by decide, hc1 := Block18688.hc1209371, hpExp := Block18688.hpExp209371, ht := by decide },
  { original := ⟨18748, by norm_num⟩, p := 209381, hp := Block18688.hp209381, r := 142619, t := 37440, hrt := by decide, hc1 := Block18688.hc1209381, hpExp := Block18688.hpExp209381, ht := by decide },
  { original := ⟨18749, by norm_num⟩, p := 209393, hp := Block18688.hp209393, r := 27133, t := 49156, hrt := by decide, hc1 := Block18688.hc1209393, hpExp := Block18688.hpExp209393, ht := by decide },
  { original := ⟨18750, by norm_num⟩, p := 209401, hp := Block18688.hp209401, r := 2964, t := 27168, hrt := by decide, hc1 := Block18688.hc1209401, hpExp := Block18688.hpExp209401, ht := by decide },
  { original := ⟨18751, by norm_num⟩, p := 209401, hp := Block18688.hp209401, r := 53452, t := 40723, hrt := by decide, hc1 := Block18688.hc1209401, hpExp := Block18688.hpExp209401, ht := by decide },
  { original := ⟨18752, by norm_num⟩, p := 209401, hp := Block18688.hp209401, r := 187225, t := 141510, hrt := by decide, hc1 := Block18688.hc1209401, hpExp := Block18688.hpExp209401, ht := by decide },
  { original := ⟨18753, by norm_num⟩, p := 209431, hp := Block18688.hp209431, r := 206950, t := 171939, hrt := by decide, hc1 := Block18688.hc1209431, hpExp := Block18688.hpExp209431, ht := by decide },
  { original := ⟨18754, by norm_num⟩, p := 209441, hp := Block18688.hp209441, r := 113956, t := 40648, hrt := by decide, hc1 := Block18688.hc1209441, hpExp := Block18688.hpExp209441, ht := by decide },
  { original := ⟨18755, by norm_num⟩, p := 209471, hp := Block18688.hp209471, r := 62990, t := 124280, hrt := by decide, hc1 := Block18688.hc1209471, hpExp := Block18688.hpExp209471, ht := by decide },
  { original := ⟨18756, by norm_num⟩, p := 209471, hp := Block18688.hp209471, r := 130248, t := 196648, hrt := by decide, hc1 := Block18688.hc1209471, hpExp := Block18688.hpExp209471, ht := by decide },
  { original := ⟨18757, by norm_num⟩, p := 209471, hp := Block18688.hp209471, r := 145734, t := 98014, hrt := by decide, hc1 := Block18688.hc1209471, hpExp := Block18688.hpExp209471, ht := by decide },
  { original := ⟨18758, by norm_num⟩, p := 209477, hp := Block18688.hp209477, r := 204202, t := 209412, hrt := by decide, hc1 := Block18688.hc1209477, hpExp := Block18688.hpExp209477, ht := by decide },
  { original := ⟨18759, by norm_num⟩, p := 209497, hp := Block18688.hp209497, r := 4179, t := 69468, hrt := by decide, hc1 := Block18688.hc1209497, hpExp := Block18688.hpExp209497, ht := by decide },
  { original := ⟨18760, by norm_num⟩, p := 209497, hp := Block18688.hp209497, r := 8430, t := 83939, hrt := by decide, hc1 := Block18688.hc1209497, hpExp := Block18688.hpExp209497, ht := by decide },
  { original := ⟨18761, by norm_num⟩, p := 209497, hp := Block18688.hp209497, r := 131353, t := 56090, hrt := by decide, hc1 := Block18688.hc1209497, hpExp := Block18688.hpExp209497, ht := by decide },
  { original := ⟨18762, by norm_num⟩, p := 209533, hp := Block18688.hp209533, r := 135589, t := 99421, hrt := by decide, hc1 := Block18688.hc1209533, hpExp := Block18688.hpExp209533, ht := by decide },
  { original := ⟨18763, by norm_num⟩, p := 209543, hp := Block18688.hp209543, r := 40961, t := 5137, hrt := by decide, hc1 := Block18688.hc1209543, hpExp := Block18688.hpExp209543, ht := by decide },
  { original := ⟨18764, by norm_num⟩, p := 209549, hp := Block18688.hp209549, r := 172453, t := 156516, hrt := by decide, hc1 := Block18688.hc1209549, hpExp := Block18688.hpExp209549, ht := by decide },
  { original := ⟨18765, by norm_num⟩, p := 209567, hp := Block18688.hp209567, r := 19294, t := 137010, hrt := by decide, hc1 := Block18688.hc1209567, hpExp := Block18688.hpExp209567, ht := by decide },
  { original := ⟨18766, by norm_num⟩, p := 209567, hp := Block18688.hp209567, r := 156095, t := 173814, hrt := by decide, hc1 := Block18688.hc1209567, hpExp := Block18688.hpExp209567, ht := by decide },
  { original := ⟨18767, by norm_num⟩, p := 209567, hp := Block18688.hp209567, r := 192380, t := 108310, hrt := by decide, hc1 := Block18688.hc1209567, hpExp := Block18688.hpExp209567, ht := by decide },
  { original := ⟨18768, by norm_num⟩, p := 209579, hp := Block18688.hp209579, r := 8759, t := 161428, hrt := by decide, hc1 := Block18688.hc1209579, hpExp := Block18688.hpExp209579, ht := by decide },
  { original := ⟨18769, by norm_num⟩, p := 209579, hp := Block18688.hp209579, r := 63522, t := 173693, hrt := by decide, hc1 := Block18688.hc1209579, hpExp := Block18688.hpExp209579, ht := by decide },
  { original := ⟨18770, by norm_num⟩, p := 209579, hp := Block18688.hp209579, r := 171428, t := 84037, hrt := by decide, hc1 := Block18688.hc1209579, hpExp := Block18688.hpExp209579, ht := by decide },
  { original := ⟨18771, by norm_num⟩, p := 209581, hp := Block18688.hp209581, r := 185498, t := 81311, hrt := by decide, hc1 := Block18688.hc1209581, hpExp := Block18688.hpExp209581, ht := by decide },
  { original := ⟨18772, by norm_num⟩, p := 209639, hp := Block18688.hp209639, r := 134079, t := 87804, hrt := by decide, hc1 := Block18688.hc1209639, hpExp := Block18688.hpExp209639, ht := by decide },
  { original := ⟨18773, by norm_num⟩, p := 209669, hp := Block18688.hp209669, r := 27886, t := 198640, hrt := by decide, hc1 := Block18688.hc1209669, hpExp := Block18688.hpExp209669, ht := by decide },
  { original := ⟨18774, by norm_num⟩, p := 209669, hp := Block18688.hp209669, r := 140352, t := 39459, hrt := by decide, hc1 := Block18688.hc1209669, hpExp := Block18688.hpExp209669, ht := by decide },
  { original := ⟨18775, by norm_num⟩, p := 209669, hp := Block18688.hp209669, r := 140761, t := 181239, hrt := by decide, hc1 := Block18688.hc1209669, hpExp := Block18688.hpExp209669, ht := by decide },
  { original := ⟨18776, by norm_num⟩, p := 209687, hp := Block18688.hp209687, r := 52378, t := 73694, hrt := by decide, hc1 := Block18688.hc1209687, hpExp := Block18688.hpExp209687, ht := by decide },
  { original := ⟨18777, by norm_num⟩, p := 209701, hp := Block18688.hp209701, r := 120079, t := 17293, hrt := by decide, hc1 := Block18688.hc1209701, hpExp := Block18688.hpExp209701, ht := by decide },
  { original := ⟨18778, by norm_num⟩, p := 209707, hp := Block18688.hp209707, r := 104290, t := 96004, hrt := by decide, hc1 := Block18688.hc1209707, hpExp := Block18688.hpExp209707, ht := by decide },
  { original := ⟨18779, by norm_num⟩, p := 209743, hp := Block18688.hp209743, r := 55786, t := 145420, hrt := by decide, hc1 := Block18688.hc1209743, hpExp := Block18688.hpExp209743, ht := by decide },
  { original := ⟨18780, by norm_num⟩, p := 209771, hp := Block18688.hp209771, r := 100030, t := 25837, hrt := by decide, hc1 := Block18688.hc1209771, hpExp := Block18688.hpExp209771, ht := by decide },
  { original := ⟨18781, by norm_num⟩, p := 209801, hp := Block18688.hp209801, r := 197588, t := 104194, hrt := by decide, hc1 := Block18688.hc1209801, hpExp := Block18688.hpExp209801, ht := by decide },
  { original := ⟨18782, by norm_num⟩, p := 209809, hp := Block18688.hp209809, r := 110514, t := 30437, hrt := by decide, hc1 := Block18688.hc1209809, hpExp := Block18688.hpExp209809, ht := by decide },
  { original := ⟨18783, by norm_num⟩, p := 209813, hp := Block18688.hp209813, r := 207881, t := 59911, hrt := by decide, hc1 := Block18688.hc1209813, hpExp := Block18688.hpExp209813, ht := by decide },
  { original := ⟨18784, by norm_num⟩, p := 209819, hp := Block18688.hp209819, r := 101779, t := 164742, hrt := by decide, hc1 := Block18688.hc1209819, hpExp := Block18688.hpExp209819, ht := by decide },
  { original := ⟨18785, by norm_num⟩, p := 209819, hp := Block18688.hp209819, r := 117777, t := 5206, hrt := by decide, hc1 := Block18688.hc1209819, hpExp := Block18688.hpExp209819, ht := by decide },
  { original := ⟨18786, by norm_num⟩, p := 209819, hp := Block18688.hp209819, r := 144216, t := 39871, hrt := by decide, hc1 := Block18688.hc1209819, hpExp := Block18688.hpExp209819, ht := by decide },
  { original := ⟨18787, by norm_num⟩, p := 209821, hp := Block18688.hp209821, r := 199269, t := 39962, hrt := by decide, hc1 := Block18688.hc1209821, hpExp := Block18688.hpExp209821, ht := by decide },
  { original := ⟨18788, by norm_num⟩, p := 209861, hp := Block18688.hp209861, r := 13490, t := 16778, hrt := by decide, hc1 := Block18688.hc1209861, hpExp := Block18688.hpExp209861, ht := by decide },
  { original := ⟨18789, by norm_num⟩, p := 209917, hp := Block18688.hp209917, r := 193458, t := 95807, hrt := by decide, hc1 := Block18688.hc1209917, hpExp := Block18688.hpExp209917, ht := by decide },
  { original := ⟨18790, by norm_num⟩, p := 209939, hp := Block18688.hp209939, r := 85165, t := 9625, hrt := by decide, hc1 := Block18688.hc1209939, hpExp := Block18688.hpExp209939, ht := by decide },
  { original := ⟨18791, by norm_num⟩, p := 209939, hp := Block18688.hp209939, r := 121382, t := 65646, hrt := by decide, hc1 := Block18688.hc1209939, hpExp := Block18688.hpExp209939, ht := by decide },
  { original := ⟨18792, by norm_num⟩, p := 209939, hp := Block18688.hp209939, r := 186679, t := 134668, hrt := by decide, hc1 := Block18688.hc1209939, hpExp := Block18688.hpExp209939, ht := by decide },
  { original := ⟨18793, by norm_num⟩, p := 209953, hp := Block18688.hp209953, r := 1848, t := 17617, hrt := by decide, hc1 := Block18688.hc1209953, hpExp := Block18688.hpExp209953, ht := by decide },
  { original := ⟨18794, by norm_num⟩, p := 209977, hp := Block18688.hp209977, r := 87881, t := 197485, hrt := by decide, hc1 := Block18688.hc1209977, hpExp := Block18688.hpExp209977, ht := by decide },
  { original := ⟨18795, by norm_num⟩, p := 209977, hp := Block18688.hp209977, r := 127575, t := 197113, hrt := by decide, hc1 := Block18688.hc1209977, hpExp := Block18688.hpExp209977, ht := by decide },
  { original := ⟨18796, by norm_num⟩, p := 209977, hp := Block18688.hp209977, r := 194689, t := 25356, hrt := by decide, hc1 := Block18688.hc1209977, hpExp := Block18688.hpExp209977, ht := by decide },
  { original := ⟨18797, by norm_num⟩, p := 209983, hp := Block18688.hp209983, r := 198386, t := 170532, hrt := by decide, hc1 := Block18688.hc1209983, hpExp := Block18688.hpExp209983, ht := by decide },
  { original := ⟨18798, by norm_num⟩, p := 209987, hp := Block18688.hp209987, r := 21091, t := 165983, hrt := by decide, hc1 := Block18688.hc1209987, hpExp := Block18688.hpExp209987, ht := by decide },
  { original := ⟨18799, by norm_num⟩, p := 210019, hp := Block18688.hp210019, r := 54990, t := 73440, hrt := by decide, hc1 := Block18688.hc1210019, hpExp := Block18688.hpExp210019, ht := by decide },
  { original := ⟨18800, by norm_num⟩, p := 210031, hp := Block18688.hp210031, r := 159462, t := 130093, hrt := by decide, hc1 := Block18688.hc1210031, hpExp := Block18688.hpExp210031, ht := by decide },
  { original := ⟨18801, by norm_num⟩, p := 210037, hp := Block18688.hp210037, r := 44748, t := 36634, hrt := by decide, hc1 := Block18688.hc1210037, hpExp := Block18688.hpExp210037, ht := by decide },
  { original := ⟨18802, by norm_num⟩, p := 210053, hp := Block18688.hp210053, r := 58128, t := 189335, hrt := by decide, hc1 := Block18688.hc1210053, hpExp := Block18688.hpExp210053, ht := by decide },
  { original := ⟨18803, by norm_num⟩, p := 210053, hp := Block18688.hp210053, r := 91114, t := 183554, hrt := by decide, hc1 := Block18688.hc1210053, hpExp := Block18688.hpExp210053, ht := by decide },
  { original := ⟨18804, by norm_num⟩, p := 210053, hp := Block18688.hp210053, r := 144668, t := 47217, hrt := by decide, hc1 := Block18688.hc1210053, hpExp := Block18688.hpExp210053, ht := by decide },
  { original := ⟨18805, by norm_num⟩, p := 210071, hp := Block18688.hp210071, r := 155951, t := 86547, hrt := by decide, hc1 := Block18688.hc1210071, hpExp := Block18688.hpExp210071, ht := by decide },
  { original := ⟨18806, by norm_num⟩, p := 210097, hp := Block18688.hp210097, r := 109380, t := 173235, hrt := by decide, hc1 := Block18688.hc1210097, hpExp := Block18688.hpExp210097, ht := by decide },
  { original := ⟨18807, by norm_num⟩, p := 210101, hp := Block18688.hp210101, r := 165126, t := 165024, hrt := by decide, hc1 := Block18688.hc1210101, hpExp := Block18688.hpExp210101, ht := by decide },
  { original := ⟨18808, by norm_num⟩, p := 210109, hp := Block18688.hp210109, r := 167920, t := 187656, hrt := by decide, hc1 := Block18688.hc1210109, hpExp := Block18688.hpExp210109, ht := by decide },
  { original := ⟨18809, by norm_num⟩, p := 210113, hp := Block18688.hp210113, r := 123139, t := 67749, hrt := by decide, hc1 := Block18688.hc1210113, hpExp := Block18688.hpExp210113, ht := by decide },
  { original := ⟨18810, by norm_num⟩, p := 210127, hp := Block18688.hp210127, r := 79059, t := 197699, hrt := by decide, hc1 := Block18688.hc1210127, hpExp := Block18688.hpExp210127, ht := by decide },
  { original := ⟨18811, by norm_num⟩, p := 210127, hp := Block18688.hp210127, r := 182121, t := 102829, hrt := by decide, hc1 := Block18688.hc1210127, hpExp := Block18688.hpExp210127, ht := by decide },
  { original := ⟨18812, by norm_num⟩, p := 210127, hp := Block18688.hp210127, r := 187358, t := 119726, hrt := by decide, hc1 := Block18688.hc1210127, hpExp := Block18688.hpExp210127, ht := by decide },
  { original := ⟨18813, by norm_num⟩, p := 210143, hp := Block18688.hp210143, r := 23099, t := 178167, hrt := by decide, hc1 := Block18688.hc1210143, hpExp := Block18688.hpExp210143, ht := by decide },
  { original := ⟨18814, by norm_num⟩, p := 210143, hp := Block18688.hp210143, r := 53687, t := 71796, hrt := by decide, hc1 := Block18688.hc1210143, hpExp := Block18688.hpExp210143, ht := by decide },
  { original := ⟨18815, by norm_num⟩, p := 210143, hp := Block18688.hp210143, r := 195605, t := 170323, hrt := by decide, hc1 := Block18688.hc1210143, hpExp := Block18688.hpExp210143, ht := by decide },
  { original := ⟨18816, by norm_num⟩, p := 210157, hp := Block18688.hp210157, r := 95491, t := 9357, hrt := by decide, hc1 := Block18688.hc1210157, hpExp := Block18688.hpExp210157, ht := by decide },
  { original := ⟨18817, by norm_num⟩, p := 210169, hp := Block18688.hp210169, r := 29619, t := 202591, hrt := by decide, hc1 := Block18688.hc1210169, hpExp := Block18688.hpExp210169, ht := by decide },
  { original := ⟨18818, by norm_num⟩, p := 210187, hp := Block18688.hp210187, r := 16180, t := 103627, hrt := by decide, hc1 := Block18688.hc1210187, hpExp := Block18688.hpExp210187, ht := by decide },
  { original := ⟨18819, by norm_num⟩, p := 210187, hp := Block18688.hp210187, r := 56123, t := 102325, hrt := by decide, hc1 := Block18688.hc1210187, hpExp := Block18688.hpExp210187, ht := by decide },
  { original := ⟨18820, by norm_num⟩, p := 210187, hp := Block18688.hp210187, r := 192145, t := 4235, hrt := by decide, hc1 := Block18688.hc1210187, hpExp := Block18688.hpExp210187, ht := by decide },
  { original := ⟨18821, by norm_num⟩, p := 210209, hp := Block18688.hp210209, r := 104571, t := 125308, hrt := by decide, hc1 := Block18688.hc1210209, hpExp := Block18688.hpExp210209, ht := by decide },
  { original := ⟨18822, by norm_num⟩, p := 210229, hp := Block18688.hp210229, r := 108945, t := 202790, hrt := by decide, hc1 := Block18688.hc1210229, hpExp := Block18688.hpExp210229, ht := by decide },
  { original := ⟨18823, by norm_num⟩, p := 210229, hp := Block18688.hp210229, r := 109950, t := 207368, hrt := by decide, hc1 := Block18688.hc1210229, hpExp := Block18688.hpExp210229, ht := by decide },
  { original := ⟨18824, by norm_num⟩, p := 210229, hp := Block18688.hp210229, r := 201973, t := 10300, hrt := by decide, hc1 := Block18688.hc1210229, hpExp := Block18688.hpExp210229, ht := by decide },
  { original := ⟨18825, by norm_num⟩, p := 210233, hp := Block18688.hp210233, r := 67477, t := 71135, hrt := by decide, hc1 := Block18688.hc1210233, hpExp := Block18688.hpExp210233, ht := by decide },
  { original := ⟨18826, by norm_num⟩, p := 210257, hp := Block18688.hp210257, r := 59465, t := 24716, hrt := by decide, hc1 := Block18688.hc1210257, hpExp := Block18688.hpExp210257, ht := by decide },
  { original := ⟨18827, by norm_num⟩, p := 210263, hp := Block18688.hp210263, r := 157031, t := 100531, hrt := by decide, hc1 := Block18688.hc1210263, hpExp := Block18688.hpExp210263, ht := by decide },
  { original := ⟨18828, by norm_num⟩, p := 210277, hp := Block18688.hp210277, r := 6172, t := 33271, hrt := by decide, hc1 := Block18688.hc1210277, hpExp := Block18688.hpExp210277, ht := by decide },
  { original := ⟨18829, by norm_num⟩, p := 210319, hp := Block18688.hp210319, r := 72912, t := 72026, hrt := by decide, hc1 := Block18688.hc1210319, hpExp := Block18688.hpExp210319, ht := by decide },
  { original := ⟨18830, by norm_num⟩, p := 210323, hp := Block18688.hp210323, r := 132037, t := 72928, hrt := by decide, hc1 := Block18688.hc1210323, hpExp := Block18688.hpExp210323, ht := by decide },
  { original := ⟨18831, by norm_num⟩, p := 210347, hp := Block18688.hp210347, r := 209280, t := 77251, hrt := by decide, hc1 := Block18688.hc1210347, hpExp := Block18688.hpExp210347, ht := by decide },
  { original := ⟨18832, by norm_num⟩, p := 210391, hp := Block18688.hp210391, r := 93249, t := 175099, hrt := by decide, hc1 := Block18688.hc1210391, hpExp := Block18688.hpExp210391, ht := by decide },
  { original := ⟨18833, by norm_num⟩, p := 210401, hp := Block18688.hp210401, r := 188331, t := 193459, hrt := by decide, hc1 := Block18688.hc1210401, hpExp := Block18688.hpExp210401, ht := by decide },
  { original := ⟨18834, by norm_num⟩, p := 210403, hp := Block18688.hp210403, r := 202759, t := 180723, hrt := by decide, hc1 := Block18688.hc1210403, hpExp := Block18688.hpExp210403, ht := by decide },
  { original := ⟨18835, by norm_num⟩, p := 210407, hp := Block18688.hp210407, r := 155888, t := 196826, hrt := by decide, hc1 := Block18688.hc1210407, hpExp := Block18688.hpExp210407, ht := by decide },
  { original := ⟨18836, by norm_num⟩, p := 210421, hp := Block18688.hp210421, r := 122699, t := 22543, hrt := by decide, hc1 := Block18688.hc1210421, hpExp := Block18688.hpExp210421, ht := by decide },
  { original := ⟨18837, by norm_num⟩, p := 210437, hp := Block18688.hp210437, r := 161621, t := 95793, hrt := by decide, hc1 := Block18688.hc1210437, hpExp := Block18688.hpExp210437, ht := by decide },
  { original := ⟨18838, by norm_num⟩, p := 210461, hp := Block18688.hp210461, r := 128935, t := 14181, hrt := by decide, hc1 := Block18688.hc1210461, hpExp := Block18688.hpExp210461, ht := by decide },
  { original := ⟨18839, by norm_num⟩, p := 210467, hp := Block18688.hp210467, r := 68879, t := 71531, hrt := by decide, hc1 := Block18688.hc1210467, hpExp := Block18688.hpExp210467, ht := by decide },
  { original := ⟨18840, by norm_num⟩, p := 210467, hp := Block18688.hp210467, r := 153004, t := 51838, hrt := by decide, hc1 := Block18688.hc1210467, hpExp := Block18688.hpExp210467, ht := by decide },
  { original := ⟨18841, by norm_num⟩, p := 210467, hp := Block18688.hp210467, r := 169616, t := 87098, hrt := by decide, hc1 := Block18688.hc1210467, hpExp := Block18688.hpExp210467, ht := by decide },
  { original := ⟨18842, by norm_num⟩, p := 210499, hp := Block18688.hp210499, r := 75543, t := 78576, hrt := by decide, hc1 := Block18688.hc1210499, hpExp := Block18688.hpExp210499, ht := by decide },
  { original := ⟨18843, by norm_num⟩, p := 210523, hp := Block18688.hp210523, r := 56258, t := 95273, hrt := by decide, hc1 := Block18688.hc1210523, hpExp := Block18688.hpExp210523, ht := by decide },
  { original := ⟨18844, by norm_num⟩, p := 210527, hp := Block18688.hp210527, r := 132559, t := 58454, hrt := by decide, hc1 := Block18688.hc1210527, hpExp := Block18688.hpExp210527, ht := by decide },
  { original := ⟨18845, by norm_num⟩, p := 210533, hp := Block18688.hp210533, r := 25348, t := 168767, hrt := by decide, hc1 := Block18688.hc1210533, hpExp := Block18688.hpExp210533, ht := by decide },
  { original := ⟨18846, by norm_num⟩, p := 210533, hp := Block18688.hp210533, r := 26076, t := 179842, hrt := by decide, hc1 := Block18688.hc1210533, hpExp := Block18688.hpExp210533, ht := by decide },
  { original := ⟨18847, by norm_num⟩, p := 210533, hp := Block18688.hp210533, r := 118058, t := 72457, hrt := by decide, hc1 := Block18688.hc1210533, hpExp := Block18688.hpExp210533, ht := by decide },
  { original := ⟨18848, by norm_num⟩, p := 210557, hp := Block18688.hp210557, r := 56074, t := 136780, hrt := by decide, hc1 := Block18688.hc1210557, hpExp := Block18688.hpExp210557, ht := by decide },
  { original := ⟨18849, by norm_num⟩, p := 210599, hp := Block18688.hp210599, r := 116164, t := 122313, hrt := by decide, hc1 := Block18688.hc1210599, hpExp := Block18688.hpExp210599, ht := by decide },
  { original := ⟨18850, by norm_num⟩, p := 210601, hp := Block18688.hp210601, r := 138844, t := 141772, hrt := by decide, hc1 := Block18688.hc1210601, hpExp := Block18688.hpExp210601, ht := by decide },
  { original := ⟨18851, by norm_num⟩, p := 210619, hp := Block18688.hp210619, r := 175118, t := 124921, hrt := by decide, hc1 := Block18688.hc1210619, hpExp := Block18688.hpExp210619, ht := by decide },
  { original := ⟨18852, by norm_num⟩, p := 210643, hp := Block18688.hp210643, r := 199716, t := 70821, hrt := by decide, hc1 := Block18688.hc1210643, hpExp := Block18688.hpExp210643, ht := by decide },
  { original := ⟨18853, by norm_num⟩, p := 210709, hp := Block18688.hp210709, r := 79806, t := 15915, hrt := by decide, hc1 := Block18688.hc1210709, hpExp := Block18688.hpExp210709, ht := by decide },
  { original := ⟨18854, by norm_num⟩, p := 210709, hp := Block18688.hp210709, r := 103439, t := 146053, hrt := by decide, hc1 := Block18688.hc1210709, hpExp := Block18688.hpExp210709, ht := by decide },
  { original := ⟨18855, by norm_num⟩, p := 210709, hp := Block18688.hp210709, r := 124367, t := 48741, hrt := by decide, hc1 := Block18688.hc1210709, hpExp := Block18688.hpExp210709, ht := by decide },
  { original := ⟨18856, by norm_num⟩, p := 210719, hp := Block18688.hp210719, r := 44008, t := 27441, hrt := by decide, hc1 := Block18688.hc1210719, hpExp := Block18688.hpExp210719, ht := by decide },
  { original := ⟨18857, by norm_num⟩, p := 210719, hp := Block18688.hp210719, r := 106805, t := 72305, hrt := by decide, hc1 := Block18688.hc1210719, hpExp := Block18688.hpExp210719, ht := by decide },
  { original := ⟨18858, by norm_num⟩, p := 210719, hp := Block18688.hp210719, r := 141522, t := 110973, hrt := by decide, hc1 := Block18688.hc1210719, hpExp := Block18688.hpExp210719, ht := by decide },
  { original := ⟨18859, by norm_num⟩, p := 210739, hp := Block18688.hp210739, r := 207938, t := 179111, hrt := by decide, hc1 := Block18688.hc1210739, hpExp := Block18688.hpExp210739, ht := by decide },
  { original := ⟨18860, by norm_num⟩, p := 210761, hp := Block18688.hp210761, r := 161105, t := 167719, hrt := by decide, hc1 := Block18688.hc1210761, hpExp := Block18688.hpExp210761, ht := by decide },
  { original := ⟨18861, by norm_num⟩, p := 210761, hp := Block18688.hp210761, r := 189107, t := 191225, hrt := by decide, hc1 := Block18688.hc1210761, hpExp := Block18688.hpExp210761, ht := by decide },
  { original := ⟨18862, by norm_num⟩, p := 210761, hp := Block18688.hp210761, r := 206123, t := 62578, hrt := by decide, hc1 := Block18688.hc1210761, hpExp := Block18688.hpExp210761, ht := by decide },
  { original := ⟨18863, by norm_num⟩, p := 210773, hp := Block18688.hp210773, r := 55990, t := 82288, hrt := by decide, hc1 := Block18688.hc1210773, hpExp := Block18688.hpExp210773, ht := by decide },
  { original := ⟨18864, by norm_num⟩, p := 210773, hp := Block18688.hp210773, r := 117426, t := 204651, hrt := by decide, hc1 := Block18688.hc1210773, hpExp := Block18688.hpExp210773, ht := by decide },
  { original := ⟨18865, by norm_num⟩, p := 210773, hp := Block18688.hp210773, r := 179288, t := 134607, hrt := by decide, hc1 := Block18688.hc1210773, hpExp := Block18688.hpExp210773, ht := by decide },
  { original := ⟨18866, by norm_num⟩, p := 210809, hp := Block18688.hp210809, r := 115402, t := 33587, hrt := by decide, hc1 := Block18688.hc1210809, hpExp := Block18688.hpExp210809, ht := by decide },
  { original := ⟨18867, by norm_num⟩, p := 210839, hp := Block18688.hp210839, r := 99857, t := 36452, hrt := by decide, hc1 := Block18688.hc1210839, hpExp := Block18688.hpExp210839, ht := by decide },
  { original := ⟨18868, by norm_num⟩, p := 210857, hp := Block18688.hp210857, r := 90883, t := 131808, hrt := by decide, hc1 := Block18688.hc1210857, hpExp := Block18688.hpExp210857, ht := by decide },
  { original := ⟨18869, by norm_num⟩, p := 210857, hp := Block18688.hp210857, r := 124112, t := 169775, hrt := by decide, hc1 := Block18688.hc1210857, hpExp := Block18688.hpExp210857, ht := by decide },
  { original := ⟨18870, by norm_num⟩, p := 210857, hp := Block18688.hp210857, r := 187855, t := 120131, hrt := by decide, hc1 := Block18688.hc1210857, hpExp := Block18688.hpExp210857, ht := by decide },
  { original := ⟨18871, by norm_num⟩, p := 210869, hp := Block18688.hp210869, r := 8953, t := 34153, hrt := by decide, hc1 := Block18688.hc1210869, hpExp := Block18688.hpExp210869, ht := by decide },
  { original := ⟨18872, by norm_num⟩, p := 210901, hp := Block18688.hp210901, r := 47305, t := 63344, hrt := by decide, hc1 := Block18688.hc1210901, hpExp := Block18688.hpExp210901, ht := by decide },
  { original := ⟨18873, by norm_num⟩, p := 210907, hp := Block18688.hp210907, r := 10241, t := 207999, hrt := by decide, hc1 := Block18688.hc1210907, hpExp := Block18688.hpExp210907, ht := by decide },
  { original := ⟨18874, by norm_num⟩, p := 210907, hp := Block18688.hp210907, r := 22123, t := 2646, hrt := by decide, hc1 := Block18688.hc1210907, hpExp := Block18688.hpExp210907, ht := by decide },
  { original := ⟨18875, by norm_num⟩, p := 210907, hp := Block18688.hp210907, r := 135957, t := 262, hrt := by decide, hc1 := Block18688.hc1210907, hpExp := Block18688.hpExp210907, ht := by decide },
  { original := ⟨18876, by norm_num⟩, p := 210913, hp := Block18688.hp210913, r := 33503, t := 168967, hrt := by decide, hc1 := Block18688.hc1210913, hpExp := Block18688.hpExp210913, ht := by decide },
  { original := ⟨18877, by norm_num⟩, p := 210913, hp := Block18688.hp210913, r := 121918, t := 21951, hrt := by decide, hc1 := Block18688.hc1210913, hpExp := Block18688.hpExp210913, ht := by decide },
  { original := ⟨18878, by norm_num⟩, p := 210913, hp := Block18688.hp210913, r := 195520, t := 19995, hrt := by decide, hc1 := Block18688.hc1210913, hpExp := Block18688.hpExp210913, ht := by decide },
  { original := ⟨18879, by norm_num⟩, p := 210923, hp := Block18688.hp210923, r := 148669, t := 180701, hrt := by decide, hc1 := Block18688.hc1210923, hpExp := Block18688.hpExp210923, ht := by decide },
  { original := ⟨18880, by norm_num⟩, p := 210943, hp := Block18688.hp210943, r := 17130, t := 209959, hrt := by decide, hc1 := Block18688.hc1210943, hpExp := Block18688.hpExp210943, ht := by decide },
  { original := ⟨18881, by norm_num⟩, p := 210943, hp := Block18688.hp210943, r := 95345, t := 30953, hrt := by decide, hc1 := Block18688.hc1210943, hpExp := Block18688.hpExp210943, ht := by decide },
  { original := ⟨18882, by norm_num⟩, p := 210943, hp := Block18688.hp210943, r := 207609, t := 180974, hrt := by decide, hc1 := Block18688.hc1210943, hpExp := Block18688.hpExp210943, ht := by decide },
  { original := ⟨18883, by norm_num⟩, p := 211007, hp := Block18688.hp211007, r := 32099, t := 79028, hrt := by decide, hc1 := Block18688.hc1211007, hpExp := Block18688.hpExp211007, ht := by decide },
  { original := ⟨18884, by norm_num⟩, p := 211007, hp := Block18688.hp211007, r := 68114, t := 1856, hrt := by decide, hc1 := Block18688.hc1211007, hpExp := Block18688.hpExp211007, ht := by decide },
  { original := ⟨18885, by norm_num⟩, p := 211007, hp := Block18688.hp211007, r := 110632, t := 130123, hrt := by decide, hc1 := Block18688.hc1211007, hpExp := Block18688.hpExp211007, ht := by decide },
  { original := ⟨18886, by norm_num⟩, p := 211049, hp := Block18688.hp211049, r := 87009, t := 182573, hrt := by decide, hc1 := Block18688.hc1211049, hpExp := Block18688.hpExp211049, ht := by decide },
  { original := ⟨18887, by norm_num⟩, p := 211051, hp := Block18688.hp211051, r := 131633, t := 169422, hrt := by decide, hc1 := Block18688.hc1211051, hpExp := Block18688.hpExp211051, ht := by decide },
  { original := ⟨18888, by norm_num⟩, p := 211067, hp := Block18688.hp211067, r := 182485, t := 189649, hrt := by decide, hc1 := Block18688.hc1211067, hpExp := Block18688.hpExp211067, ht := by decide },
  { original := ⟨18889, by norm_num⟩, p := 211073, hp := Block18688.hp211073, r := 6323, t := 169973, hrt := by decide, hc1 := Block18688.hc1211073, hpExp := Block18688.hpExp211073, ht := by decide },
  { original := ⟨18890, by norm_num⟩, p := 211097, hp := Block18688.hp211097, r := 209106, t := 144535, hrt := by decide, hc1 := Block18688.hc1211097, hpExp := Block18688.hpExp211097, ht := by decide },
  { original := ⟨18891, by norm_num⟩, p := 211151, hp := Block18688.hp211151, r := 106433, t := 20758, hrt := by decide, hc1 := Block18688.hc1211151, hpExp := Block18688.hpExp211151, ht := by decide },
  { original := ⟨18892, by norm_num⟩, p := 211151, hp := Block18688.hp211151, r := 160831, t := 99835, hrt := by decide, hc1 := Block18688.hc1211151, hpExp := Block18688.hpExp211151, ht := by decide },
  { original := ⟨18893, by norm_num⟩, p := 211151, hp := Block18688.hp211151, r := 195386, t := 90558, hrt := by decide, hc1 := Block18688.hc1211151, hpExp := Block18688.hpExp211151, ht := by decide },
  { original := ⟨18894, by norm_num⟩, p := 211153, hp := Block18688.hp211153, r := 118515, t := 35734, hrt := by decide, hc1 := Block18688.hc1211153, hpExp := Block18688.hpExp211153, ht := by decide },
  { original := ⟨18895, by norm_num⟩, p := 211177, hp := Block18688.hp211177, r := 85234, t := 40846, hrt := by decide, hc1 := Block18688.hc1211177, hpExp := Block18688.hpExp211177, ht := by decide },
  { original := ⟨18896, by norm_num⟩, p := 211187, hp := Block18688.hp211187, r := 132189, t := 100117, hrt := by decide, hc1 := Block18688.hc1211187, hpExp := Block18688.hpExp211187, ht := by decide },
  { original := ⟨18897, by norm_num⟩, p := 211193, hp := Block18688.hp211193, r := 40036, t := 202807, hrt := by decide, hc1 := Block18688.hc1211193, hpExp := Block18688.hpExp211193, ht := by decide },
  { original := ⟨18898, by norm_num⟩, p := 211199, hp := Block18688.hp211199, r := 133185, t := 48183, hrt := by decide, hc1 := Block18688.hc1211199, hpExp := Block18688.hpExp211199, ht := by decide },
  { original := ⟨18899, by norm_num⟩, p := 211217, hp := Block18688.hp211217, r := 141609, t := 6452, hrt := by decide, hc1 := Block18688.hc1211217, hpExp := Block18688.hpExp211217, ht := by decide },
  { original := ⟨18900, by norm_num⟩, p := 211231, hp := Block18688.hp211231, r := 191733, t := 78953, hrt := by decide, hc1 := Block18688.hc1211231, hpExp := Block18688.hpExp211231, ht := by decide },
  { original := ⟨18901, by norm_num⟩, p := 211241, hp := Block18688.hp211241, r := 1810, t := 159132, hrt := by decide, hc1 := Block18688.hc1211241, hpExp := Block18688.hpExp211241, ht := by decide },
  { original := ⟨18902, by norm_num⟩, p := 211241, hp := Block18688.hp211241, r := 31470, t := 209758, hrt := by decide, hc1 := Block18688.hc1211241, hpExp := Block18688.hpExp211241, ht := by decide },
  { original := ⟨18903, by norm_num⟩, p := 211241, hp := Block18688.hp211241, r := 115126, t := 53592, hrt := by decide, hc1 := Block18688.hc1211241, hpExp := Block18688.hpExp211241, ht := by decide },
  { original := ⟨18904, by norm_num⟩, p := 211247, hp := Block18688.hp211247, r := 147725, t := 9626, hrt := by decide, hc1 := Block18688.hc1211247, hpExp := Block18688.hpExp211247, ht := by decide },
  { original := ⟨18905, by norm_num⟩, p := 211271, hp := Block18688.hp211271, r := 190961, t := 4422, hrt := by decide, hc1 := Block18688.hc1211271, hpExp := Block18688.hpExp211271, ht := by decide },
  { original := ⟨18906, by norm_num⟩, p := 211283, hp := Block18688.hp211283, r := 46446, t := 41367, hrt := by decide, hc1 := Block18688.hc1211283, hpExp := Block18688.hpExp211283, ht := by decide },
  { original := ⟨18907, by norm_num⟩, p := 211283, hp := Block18688.hp211283, r := 81999, t := 81578, hrt := by decide, hc1 := Block18688.hc1211283, hpExp := Block18688.hpExp211283, ht := by decide },
  { original := ⟨18908, by norm_num⟩, p := 211283, hp := Block18688.hp211283, r := 129354, t := 88338, hrt := by decide, hc1 := Block18688.hc1211283, hpExp := Block18688.hpExp211283, ht := by decide },
  { original := ⟨18909, by norm_num⟩, p := 211291, hp := Block18688.hp211291, r := 137534, t := 19948, hrt := by decide, hc1 := Block18688.hc1211291, hpExp := Block18688.hpExp211291, ht := by decide },
  { original := ⟨18910, by norm_num⟩, p := 211297, hp := Block18688.hp211297, r := 201231, t := 101659, hrt := by decide, hc1 := Block18688.hc1211297, hpExp := Block18688.hpExp211297, ht := by decide },
  { original := ⟨18911, by norm_num⟩, p := 211313, hp := Block18688.hp211313, r := 66263, t := 13398, hrt := by decide, hc1 := Block18688.hc1211313, hpExp := Block18688.hpExp211313, ht := by decide },
  { original := ⟨18912, by norm_num⟩, p := 211333, hp := Block18688.hp211333, r := 26692, t := 134950, hrt := by decide, hc1 := Block18688.hc1211333, hpExp := Block18688.hpExp211333, ht := by decide },
  { original := ⟨18913, by norm_num⟩, p := 211333, hp := Block18688.hp211333, r := 101812, t := 135476, hrt := by decide, hc1 := Block18688.hc1211333, hpExp := Block18688.hpExp211333, ht := by decide },
  { original := ⟨18914, by norm_num⟩, p := 211333, hp := Block18688.hp211333, r := 193777, t := 152240, hrt := by decide, hc1 := Block18688.hc1211333, hpExp := Block18688.hpExp211333, ht := by decide },
  { original := ⟨18915, by norm_num⟩, p := 211369, hp := Block18688.hp211369, r := 97550, t := 143041, hrt := by decide, hc1 := Block18688.hc1211369, hpExp := Block18688.hpExp211369, ht := by decide },
  { original := ⟨18916, by norm_num⟩, p := 211373, hp := Block18688.hp211373, r := 129651, t := 23433, hrt := by decide, hc1 := Block18688.hc1211373, hpExp := Block18688.hpExp211373, ht := by decide },
  { original := ⟨18917, by norm_num⟩, p := 211403, hp := Block18688.hp211403, r := 197481, t := 207905, hrt := by decide, hc1 := Block18688.hc1211403, hpExp := Block18688.hpExp211403, ht := by decide },
  { original := ⟨18918, by norm_num⟩, p := 211433, hp := Block18688.hp211433, r := 22211, t := 72132, hrt := by decide, hc1 := Block18688.hc1211433, hpExp := Block18688.hpExp211433, ht := by decide },
  { original := ⟨18919, by norm_num⟩, p := 211433, hp := Block18688.hp211433, r := 72407, t := 19166, hrt := by decide, hc1 := Block18688.hc1211433, hpExp := Block18688.hpExp211433, ht := by decide },
  { original := ⟨18920, by norm_num⟩, p := 211433, hp := Block18688.hp211433, r := 192295, t := 120135, hrt := by decide, hc1 := Block18688.hc1211433, hpExp := Block18688.hpExp211433, ht := by decide },
  { original := ⟨18921, by norm_num⟩, p := 211469, hp := Block18688.hp211469, r := 106333, t := 115485, hrt := by decide, hc1 := Block18688.hc1211469, hpExp := Block18688.hpExp211469, ht := by decide },
  { original := ⟨18922, by norm_num⟩, p := 211499, hp := Block18688.hp211499, r := 79228, t := 45212, hrt := by decide, hc1 := Block18688.hc1211499, hpExp := Block18688.hpExp211499, ht := by decide },
  { original := ⟨18923, by norm_num⟩, p := 211501, hp := Block18688.hp211501, r := 98171, t := 134137, hrt := by decide, hc1 := Block18688.hc1211501, hpExp := Block18688.hpExp211501, ht := by decide },
  { original := ⟨18924, by norm_num⟩, p := 211501, hp := Block18688.hp211501, r := 103087, t := 165787, hrt := by decide, hc1 := Block18688.hc1211501, hpExp := Block18688.hpExp211501, ht := by decide },
  { original := ⟨18925, by norm_num⟩, p := 211501, hp := Block18688.hp211501, r := 186961, t := 123078, hrt := by decide, hc1 := Block18688.hc1211501, hpExp := Block18688.hpExp211501, ht := by decide },
  { original := ⟨18926, by norm_num⟩, p := 211543, hp := Block18688.hp211543, r := 142832, t := 174068, hrt := by decide, hc1 := Block18688.hc1211543, hpExp := Block18688.hpExp211543, ht := by decide },
  { original := ⟨18927, by norm_num⟩, p := 211559, hp := Block18688.hp211559, r := 31939, t := 189093, hrt := by decide, hc1 := Block18688.hc1211559, hpExp := Block18688.hpExp211559, ht := by decide },
  { original := ⟨18928, by norm_num⟩, p := 211559, hp := Block18688.hp211559, r := 46666, t := 139021, hrt := by decide, hc1 := Block18688.hc1211559, hpExp := Block18688.hpExp211559, ht := by decide },
  { original := ⟨18929, by norm_num⟩, p := 211559, hp := Block18688.hp211559, r := 99290, t := 95004, hrt := by decide, hc1 := Block18688.hc1211559, hpExp := Block18688.hpExp211559, ht := by decide },
  { original := ⟨18930, by norm_num⟩, p := 211597, hp := Block18688.hp211597, r := 72775, t := 39329, hrt := by decide, hc1 := Block18688.hc1211597, hpExp := Block18688.hpExp211597, ht := by decide },
  { original := ⟨18931, by norm_num⟩, p := 211639, hp := Block18688.hp211639, r := 7974, t := 22148, hrt := by decide, hc1 := Block18688.hc1211639, hpExp := Block18688.hpExp211639, ht := by decide },
  { original := ⟨18932, by norm_num⟩, p := 211639, hp := Block18688.hp211639, r := 24569, t := 26511, hrt := by decide, hc1 := Block18688.hc1211639, hpExp := Block18688.hpExp211639, ht := by decide },
  { original := ⟨18933, by norm_num⟩, p := 211639, hp := Block18688.hp211639, r := 46775, t := 162980, hrt := by decide, hc1 := Block18688.hc1211639, hpExp := Block18688.hpExp211639, ht := by decide },
  { original := ⟨18934, by norm_num⟩, p := 211643, hp := Block18688.hp211643, r := 153119, t := 39989, hrt := by decide, hc1 := Block18688.hc1211643, hpExp := Block18688.hpExp211643, ht := by decide },
  { original := ⟨18935, by norm_num⟩, p := 211657, hp := Block18688.hp211657, r := 154448, t := 150988, hrt := by decide, hc1 := Block18688.hc1211657, hpExp := Block18688.hpExp211657, ht := by decide },
  { original := ⟨18936, by norm_num⟩, p := 211661, hp := Block18688.hp211661, r := 106078, t := 185437, hrt := by decide, hc1 := Block18688.hc1211661, hpExp := Block18688.hpExp211661, ht := by decide },
  { original := ⟨18937, by norm_num⟩, p := 211663, hp := Block18688.hp211663, r := 12676, t := 49214, hrt := by decide, hc1 := Block18688.hc1211663, hpExp := Block18688.hpExp211663, ht := by decide },
  { original := ⟨18938, by norm_num⟩, p := 211681, hp := Block18688.hp211681, r := 5511, t := 70760, hrt := by decide, hc1 := Block18688.hc1211681, hpExp := Block18688.hpExp211681, ht := by decide },
  { original := ⟨18939, by norm_num⟩, p := 211693, hp := Block18688.hp211693, r := 144807, t := 149373, hrt := by decide, hc1 := Block18688.hc1211693, hpExp := Block18688.hpExp211693, ht := by decide },
  { original := ⟨18940, by norm_num⟩, p := 211711, hp := Block18688.hp211711, r := 58278, t := 171352, hrt := by decide, hc1 := Block18688.hc1211711, hpExp := Block18688.hpExp211711, ht := by decide },
  { original := ⟨18941, by norm_num⟩, p := 211723, hp := Block18688.hp211723, r := 207351, t := 106945, hrt := by decide, hc1 := Block18688.hc1211723, hpExp := Block18688.hpExp211723, ht := by decide },
  { original := ⟨18942, by norm_num⟩, p := 211741, hp := Block18688.hp211741, r := 975, t := 2504, hrt := by decide, hc1 := Block18688.hc1211741, hpExp := Block18688.hpExp211741, ht := by decide },
  { original := ⟨18943, by norm_num⟩, p := 211747, hp := Block18688.hp211747, r := 93157, t := 12727, hrt := by decide, hc1 := Block18688.hc1211747, hpExp := Block18688.hpExp211747, ht := by decide },
  { original := ⟨18944, by norm_num⟩, p := 211777, hp := Block18688.hp211777, r := 43738, t := 148863, hrt := by decide, hc1 := Block18688.hc1211777, hpExp := Block18688.hpExp211777, ht := by decide },
  { original := ⟨18945, by norm_num⟩, p := 211777, hp := Block18688.hp211777, r := 90164, t := 154434, hrt := by decide, hc1 := Block18688.hc1211777, hpExp := Block18688.hpExp211777, ht := by decide },
  { original := ⟨18946, by norm_num⟩, p := 211777, hp := Block18688.hp211777, r := 157779, t := 120257, hrt := by decide, hc1 := Block18688.hc1211777, hpExp := Block18688.hpExp211777, ht := by decide },
  { original := ⟨18947, by norm_num⟩, p := 211781, hp := Block18688.hp211781, r := 210019, t := 46779, hrt := by decide, hc1 := Block18688.hc1211781, hpExp := Block18688.hpExp211781, ht := by decide },
  { original := ⟨18948, by norm_num⟩, p := 211789, hp := Block18688.hp211789, r := 59379, t := 8703, hrt := by decide, hc1 := Block18688.hc1211789, hpExp := Block18688.hpExp211789, ht := by decide },
  { original := ⟨18949, by norm_num⟩, p := 211801, hp := Block18688.hp211801, r := 70933, t := 57496, hrt := by decide, hc1 := Block18688.hc1211801, hpExp := Block18688.hpExp211801, ht := by decide },
  { original := ⟨18950, by norm_num⟩, p := 211811, hp := Block18688.hp211811, r := 186688, t := 52216, hrt := by decide, hc1 := Block18688.hc1211811, hpExp := Block18688.hpExp211811, ht := by decide },
  { original := ⟨18951, by norm_num⟩, p := 211867, hp := Block18688.hp211867, r := 139713, t := 194551, hrt := by decide, hc1 := Block18688.hc1211867, hpExp := Block18688.hpExp211867, ht := by decide },
  { original := ⟨18952, by norm_num⟩, p := 211867, hp := Block18688.hp211867, r := 166185, t := 60676, hrt := by decide, hc1 := Block18688.hc1211867, hpExp := Block18688.hpExp211867, ht := by decide },
  { original := ⟨18953, by norm_num⟩, p := 211867, hp := Block18688.hp211867, r := 209109, t := 168507, hrt := by decide, hc1 := Block18688.hc1211867, hpExp := Block18688.hpExp211867, ht := by decide },
  { original := ⟨18954, by norm_num⟩, p := 211877, hp := Block18688.hp211877, r := 181390, t := 158354, hrt := by decide, hc1 := Block18688.hc1211877, hpExp := Block18688.hpExp211877, ht := by decide },
  { original := ⟨18955, by norm_num⟩, p := 211891, hp := Block18688.hp211891, r := 176324, t := 202649, hrt := by decide, hc1 := Block18688.hc1211891, hpExp := Block18688.hpExp211891, ht := by decide },
  { original := ⟨18956, by norm_num⟩, p := 211931, hp := Block18688.hp211931, r := 122784, t := 43314, hrt := by decide, hc1 := Block18688.hc1211931, hpExp := Block18688.hpExp211931, ht := by decide },
  { original := ⟨18957, by norm_num⟩, p := 211933, hp := Block18688.hp211933, r := 152140, t := 59087, hrt := by decide, hc1 := Block18688.hc1211933, hpExp := Block18688.hpExp211933, ht := by decide },
  { original := ⟨18958, by norm_num⟩, p := 211943, hp := Block18688.hp211943, r := 28647, t := 196657, hrt := by decide, hc1 := Block18688.hc1211943, hpExp := Block18688.hpExp211943, ht := by decide },
  { original := ⟨18959, by norm_num⟩, p := 211949, hp := Block18688.hp211949, r := 178829, t := 44161, hrt := by decide, hc1 := Block18688.hc1211949, hpExp := Block18688.hpExp211949, ht := by decide },
  { original := ⟨18960, by norm_num⟩, p := 211979, hp := Block18688.hp211979, r := 63557, t := 36401, hrt := by decide, hc1 := Block18688.hc1211979, hpExp := Block18688.hpExp211979, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime18688 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert18688 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert18688_original : CertSeq 18688 cert18688 := by intro i; fin_cases i <;> rfl

theorem cert18688_rawRoot (i : Fin 256) : rawEval (cert18688 i).p (cert18688 i).r = 0 := by
  exact cert_rawRoot (cert18688 i)

@[simp] theorem prime18688_absNorm (i : Fin 256) :
    (prime18688 i).asIdeal.absNorm = (cert18688 i).p := by
  simp [prime18688]

@[simp] theorem prime18688_inertiaDeg (i : Fin 256) :
    (prime18688 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime18688]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert18688_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert18688_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime18688_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime18688_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
