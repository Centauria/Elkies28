import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block57344
theorem hp713351 : Nat.Prime 713351 := by norm_num
theorem hc1713351 : (K28Cubic.c1 : ZMod 713351) ≠ 0 := by decide
theorem hpExp713351 : ¬ 713351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713353 : Nat.Prime 713353 := by norm_num
theorem hc1713353 : (K28Cubic.c1 : ZMod 713353) ≠ 0 := by decide
theorem hpExp713353 : ¬ 713353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713357 : Nat.Prime 713357 := by norm_num
theorem hc1713357 : (K28Cubic.c1 : ZMod 713357) ≠ 0 := by decide
theorem hpExp713357 : ¬ 713357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713381 : Nat.Prime 713381 := by norm_num
theorem hc1713381 : (K28Cubic.c1 : ZMod 713381) ≠ 0 := by decide
theorem hpExp713381 : ¬ 713381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713407 : Nat.Prime 713407 := by norm_num
theorem hc1713407 : (K28Cubic.c1 : ZMod 713407) ≠ 0 := by decide
theorem hpExp713407 : ¬ 713407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713467 : Nat.Prime 713467 := by norm_num
theorem hc1713467 : (K28Cubic.c1 : ZMod 713467) ≠ 0 := by decide
theorem hpExp713467 : ¬ 713467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713477 : Nat.Prime 713477 := by norm_num
theorem hc1713477 : (K28Cubic.c1 : ZMod 713477) ≠ 0 := by decide
theorem hpExp713477 : ¬ 713477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713491 : Nat.Prime 713491 := by norm_num
theorem hc1713491 : (K28Cubic.c1 : ZMod 713491) ≠ 0 := by decide
theorem hpExp713491 : ¬ 713491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713497 : Nat.Prime 713497 := by norm_num
theorem hc1713497 : (K28Cubic.c1 : ZMod 713497) ≠ 0 := by decide
theorem hpExp713497 : ¬ 713497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713501 : Nat.Prime 713501 := by norm_num
theorem hc1713501 : (K28Cubic.c1 : ZMod 713501) ≠ 0 := by decide
theorem hpExp713501 : ¬ 713501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713509 : Nat.Prime 713509 := by norm_num
theorem hc1713509 : (K28Cubic.c1 : ZMod 713509) ≠ 0 := by decide
theorem hpExp713509 : ¬ 713509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713533 : Nat.Prime 713533 := by norm_num
theorem hc1713533 : (K28Cubic.c1 : ZMod 713533) ≠ 0 := by decide
theorem hpExp713533 : ¬ 713533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713563 : Nat.Prime 713563 := by norm_num
theorem hc1713563 : (K28Cubic.c1 : ZMod 713563) ≠ 0 := by decide
theorem hpExp713563 : ¬ 713563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713569 : Nat.Prime 713569 := by norm_num
theorem hc1713569 : (K28Cubic.c1 : ZMod 713569) ≠ 0 := by decide
theorem hpExp713569 : ¬ 713569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713597 : Nat.Prime 713597 := by norm_num
theorem hc1713597 : (K28Cubic.c1 : ZMod 713597) ≠ 0 := by decide
theorem hpExp713597 : ¬ 713597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713599 : Nat.Prime 713599 := by norm_num
theorem hc1713599 : (K28Cubic.c1 : ZMod 713599) ≠ 0 := by decide
theorem hpExp713599 : ¬ 713599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713627 : Nat.Prime 713627 := by norm_num
theorem hc1713627 : (K28Cubic.c1 : ZMod 713627) ≠ 0 := by decide
theorem hpExp713627 : ¬ 713627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713653 : Nat.Prime 713653 := by norm_num
theorem hc1713653 : (K28Cubic.c1 : ZMod 713653) ≠ 0 := by decide
theorem hpExp713653 : ¬ 713653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713663 : Nat.Prime 713663 := by norm_num
theorem hc1713663 : (K28Cubic.c1 : ZMod 713663) ≠ 0 := by decide
theorem hpExp713663 : ¬ 713663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713737 : Nat.Prime 713737 := by norm_num
theorem hc1713737 : (K28Cubic.c1 : ZMod 713737) ≠ 0 := by decide
theorem hpExp713737 : ¬ 713737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713743 : Nat.Prime 713743 := by norm_num
theorem hc1713743 : (K28Cubic.c1 : ZMod 713743) ≠ 0 := by decide
theorem hpExp713743 : ¬ 713743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713747 : Nat.Prime 713747 := by norm_num
theorem hc1713747 : (K28Cubic.c1 : ZMod 713747) ≠ 0 := by decide
theorem hpExp713747 : ¬ 713747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713753 : Nat.Prime 713753 := by norm_num
theorem hc1713753 : (K28Cubic.c1 : ZMod 713753) ≠ 0 := by decide
theorem hpExp713753 : ¬ 713753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713771 : Nat.Prime 713771 := by norm_num
theorem hc1713771 : (K28Cubic.c1 : ZMod 713771) ≠ 0 := by decide
theorem hpExp713771 : ¬ 713771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713807 : Nat.Prime 713807 := by norm_num
theorem hc1713807 : (K28Cubic.c1 : ZMod 713807) ≠ 0 := by decide
theorem hpExp713807 : ¬ 713807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713827 : Nat.Prime 713827 := by norm_num
theorem hc1713827 : (K28Cubic.c1 : ZMod 713827) ≠ 0 := by decide
theorem hpExp713827 : ¬ 713827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713861 : Nat.Prime 713861 := by norm_num
theorem hc1713861 : (K28Cubic.c1 : ZMod 713861) ≠ 0 := by decide
theorem hpExp713861 : ¬ 713861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713863 : Nat.Prime 713863 := by norm_num
theorem hc1713863 : (K28Cubic.c1 : ZMod 713863) ≠ 0 := by decide
theorem hpExp713863 : ¬ 713863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713873 : Nat.Prime 713873 := by norm_num
theorem hc1713873 : (K28Cubic.c1 : ZMod 713873) ≠ 0 := by decide
theorem hpExp713873 : ¬ 713873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713891 : Nat.Prime 713891 := by norm_num
theorem hc1713891 : (K28Cubic.c1 : ZMod 713891) ≠ 0 := by decide
theorem hpExp713891 : ¬ 713891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713903 : Nat.Prime 713903 := by norm_num
theorem hc1713903 : (K28Cubic.c1 : ZMod 713903) ≠ 0 := by decide
theorem hpExp713903 : ¬ 713903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713927 : Nat.Prime 713927 := by norm_num
theorem hc1713927 : (K28Cubic.c1 : ZMod 713927) ≠ 0 := by decide
theorem hpExp713927 : ¬ 713927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713941 : Nat.Prime 713941 := by norm_num
theorem hc1713941 : (K28Cubic.c1 : ZMod 713941) ≠ 0 := by decide
theorem hpExp713941 : ¬ 713941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713957 : Nat.Prime 713957 := by norm_num
theorem hc1713957 : (K28Cubic.c1 : ZMod 713957) ≠ 0 := by decide
theorem hpExp713957 : ¬ 713957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713981 : Nat.Prime 713981 := by norm_num
theorem hc1713981 : (K28Cubic.c1 : ZMod 713981) ≠ 0 := by decide
theorem hpExp713981 : ¬ 713981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp713987 : Nat.Prime 713987 := by norm_num
theorem hc1713987 : (K28Cubic.c1 : ZMod 713987) ≠ 0 := by decide
theorem hpExp713987 : ¬ 713987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 713987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714029 : Nat.Prime 714029 := by norm_num
theorem hc1714029 : (K28Cubic.c1 : ZMod 714029) ≠ 0 := by decide
theorem hpExp714029 : ¬ 714029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714037 : Nat.Prime 714037 := by norm_num
theorem hc1714037 : (K28Cubic.c1 : ZMod 714037) ≠ 0 := by decide
theorem hpExp714037 : ¬ 714037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714061 : Nat.Prime 714061 := by norm_num
theorem hc1714061 : (K28Cubic.c1 : ZMod 714061) ≠ 0 := by decide
theorem hpExp714061 : ¬ 714061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714113 : Nat.Prime 714113 := by norm_num
theorem hc1714113 : (K28Cubic.c1 : ZMod 714113) ≠ 0 := by decide
theorem hpExp714113 : ¬ 714113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714139 : Nat.Prime 714139 := by norm_num
theorem hc1714139 : (K28Cubic.c1 : ZMod 714139) ≠ 0 := by decide
theorem hpExp714139 : ¬ 714139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714143 : Nat.Prime 714143 := by norm_num
theorem hc1714143 : (K28Cubic.c1 : ZMod 714143) ≠ 0 := by decide
theorem hpExp714143 : ¬ 714143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714169 : Nat.Prime 714169 := by norm_num
theorem hc1714169 : (K28Cubic.c1 : ZMod 714169) ≠ 0 := by decide
theorem hpExp714169 : ¬ 714169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714199 : Nat.Prime 714199 := by norm_num
theorem hc1714199 : (K28Cubic.c1 : ZMod 714199) ≠ 0 := by decide
theorem hpExp714199 : ¬ 714199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714223 : Nat.Prime 714223 := by norm_num
theorem hc1714223 : (K28Cubic.c1 : ZMod 714223) ≠ 0 := by decide
theorem hpExp714223 : ¬ 714223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714247 : Nat.Prime 714247 := by norm_num
theorem hc1714247 : (K28Cubic.c1 : ZMod 714247) ≠ 0 := by decide
theorem hpExp714247 : ¬ 714247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714257 : Nat.Prime 714257 := by norm_num
theorem hc1714257 : (K28Cubic.c1 : ZMod 714257) ≠ 0 := by decide
theorem hpExp714257 : ¬ 714257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714283 : Nat.Prime 714283 := by norm_num
theorem hc1714283 : (K28Cubic.c1 : ZMod 714283) ≠ 0 := by decide
theorem hpExp714283 : ¬ 714283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714341 : Nat.Prime 714341 := by norm_num
theorem hc1714341 : (K28Cubic.c1 : ZMod 714341) ≠ 0 := by decide
theorem hpExp714341 : ¬ 714341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714361 : Nat.Prime 714361 := by norm_num
theorem hc1714361 : (K28Cubic.c1 : ZMod 714361) ≠ 0 := by decide
theorem hpExp714361 : ¬ 714361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714377 : Nat.Prime 714377 := by norm_num
theorem hc1714377 : (K28Cubic.c1 : ZMod 714377) ≠ 0 := by decide
theorem hpExp714377 : ¬ 714377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714481 : Nat.Prime 714481 := by norm_num
theorem hc1714481 : (K28Cubic.c1 : ZMod 714481) ≠ 0 := by decide
theorem hpExp714481 : ¬ 714481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714487 : Nat.Prime 714487 := by norm_num
theorem hc1714487 : (K28Cubic.c1 : ZMod 714487) ≠ 0 := by decide
theorem hpExp714487 : ¬ 714487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714509 : Nat.Prime 714509 := by norm_num
theorem hc1714509 : (K28Cubic.c1 : ZMod 714509) ≠ 0 := by decide
theorem hpExp714509 : ¬ 714509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714517 : Nat.Prime 714517 := by norm_num
theorem hc1714517 : (K28Cubic.c1 : ZMod 714517) ≠ 0 := by decide
theorem hpExp714517 : ¬ 714517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714521 : Nat.Prime 714521 := by norm_num
theorem hc1714521 : (K28Cubic.c1 : ZMod 714521) ≠ 0 := by decide
theorem hpExp714521 : ¬ 714521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714529 : Nat.Prime 714529 := by norm_num
theorem hc1714529 : (K28Cubic.c1 : ZMod 714529) ≠ 0 := by decide
theorem hpExp714529 : ¬ 714529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714557 : Nat.Prime 714557 := by norm_num
theorem hc1714557 : (K28Cubic.c1 : ZMod 714557) ≠ 0 := by decide
theorem hpExp714557 : ¬ 714557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714577 : Nat.Prime 714577 := by norm_num
theorem hc1714577 : (K28Cubic.c1 : ZMod 714577) ≠ 0 := by decide
theorem hpExp714577 : ¬ 714577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714601 : Nat.Prime 714601 := by norm_num
theorem hc1714601 : (K28Cubic.c1 : ZMod 714601) ≠ 0 := by decide
theorem hpExp714601 : ¬ 714601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714619 : Nat.Prime 714619 := by norm_num
theorem hc1714619 : (K28Cubic.c1 : ZMod 714619) ≠ 0 := by decide
theorem hpExp714619 : ¬ 714619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714751 : Nat.Prime 714751 := by norm_num
theorem hc1714751 : (K28Cubic.c1 : ZMod 714751) ≠ 0 := by decide
theorem hpExp714751 : ¬ 714751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714773 : Nat.Prime 714773 := by norm_num
theorem hc1714773 : (K28Cubic.c1 : ZMod 714773) ≠ 0 := by decide
theorem hpExp714773 : ¬ 714773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714787 : Nat.Prime 714787 := by norm_num
theorem hc1714787 : (K28Cubic.c1 : ZMod 714787) ≠ 0 := by decide
theorem hpExp714787 : ¬ 714787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714797 : Nat.Prime 714797 := by norm_num
theorem hc1714797 : (K28Cubic.c1 : ZMod 714797) ≠ 0 := by decide
theorem hpExp714797 : ¬ 714797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714809 : Nat.Prime 714809 := by norm_num
theorem hc1714809 : (K28Cubic.c1 : ZMod 714809) ≠ 0 := by decide
theorem hpExp714809 : ¬ 714809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714827 : Nat.Prime 714827 := by norm_num
theorem hc1714827 : (K28Cubic.c1 : ZMod 714827) ≠ 0 := by decide
theorem hpExp714827 : ¬ 714827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714841 : Nat.Prime 714841 := by norm_num
theorem hc1714841 : (K28Cubic.c1 : ZMod 714841) ≠ 0 := by decide
theorem hpExp714841 : ¬ 714841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714851 : Nat.Prime 714851 := by norm_num
theorem hc1714851 : (K28Cubic.c1 : ZMod 714851) ≠ 0 := by decide
theorem hpExp714851 : ¬ 714851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714853 : Nat.Prime 714853 := by norm_num
theorem hc1714853 : (K28Cubic.c1 : ZMod 714853) ≠ 0 := by decide
theorem hpExp714853 : ¬ 714853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714869 : Nat.Prime 714869 := by norm_num
theorem hc1714869 : (K28Cubic.c1 : ZMod 714869) ≠ 0 := by decide
theorem hpExp714869 : ¬ 714869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714881 : Nat.Prime 714881 := by norm_num
theorem hc1714881 : (K28Cubic.c1 : ZMod 714881) ≠ 0 := by decide
theorem hpExp714881 : ¬ 714881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714893 : Nat.Prime 714893 := by norm_num
theorem hc1714893 : (K28Cubic.c1 : ZMod 714893) ≠ 0 := by decide
theorem hpExp714893 : ¬ 714893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714907 : Nat.Prime 714907 := by norm_num
theorem hc1714907 : (K28Cubic.c1 : ZMod 714907) ≠ 0 := by decide
theorem hpExp714907 : ¬ 714907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714911 : Nat.Prime 714911 := by norm_num
theorem hc1714911 : (K28Cubic.c1 : ZMod 714911) ≠ 0 := by decide
theorem hpExp714911 : ¬ 714911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714919 : Nat.Prime 714919 := by norm_num
theorem hc1714919 : (K28Cubic.c1 : ZMod 714919) ≠ 0 := by decide
theorem hpExp714919 : ¬ 714919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714947 : Nat.Prime 714947 := by norm_num
theorem hc1714947 : (K28Cubic.c1 : ZMod 714947) ≠ 0 := by decide
theorem hpExp714947 : ¬ 714947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714949 : Nat.Prime 714949 := by norm_num
theorem hc1714949 : (K28Cubic.c1 : ZMod 714949) ≠ 0 := by decide
theorem hpExp714949 : ¬ 714949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp714991 : Nat.Prime 714991 := by norm_num
theorem hc1714991 : (K28Cubic.c1 : ZMod 714991) ≠ 0 := by decide
theorem hpExp714991 : ¬ 714991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 714991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715019 : Nat.Prime 715019 := by norm_num
theorem hc1715019 : (K28Cubic.c1 : ZMod 715019) ≠ 0 := by decide
theorem hpExp715019 : ¬ 715019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715031 : Nat.Prime 715031 := by norm_num
theorem hc1715031 : (K28Cubic.c1 : ZMod 715031) ≠ 0 := by decide
theorem hpExp715031 : ¬ 715031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715049 : Nat.Prime 715049 := by norm_num
theorem hc1715049 : (K28Cubic.c1 : ZMod 715049) ≠ 0 := by decide
theorem hpExp715049 : ¬ 715049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715063 : Nat.Prime 715063 := by norm_num
theorem hc1715063 : (K28Cubic.c1 : ZMod 715063) ≠ 0 := by decide
theorem hpExp715063 : ¬ 715063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715069 : Nat.Prime 715069 := by norm_num
theorem hc1715069 : (K28Cubic.c1 : ZMod 715069) ≠ 0 := by decide
theorem hpExp715069 : ¬ 715069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715073 : Nat.Prime 715073 := by norm_num
theorem hc1715073 : (K28Cubic.c1 : ZMod 715073) ≠ 0 := by decide
theorem hpExp715073 : ¬ 715073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715087 : Nat.Prime 715087 := by norm_num
theorem hc1715087 : (K28Cubic.c1 : ZMod 715087) ≠ 0 := by decide
theorem hpExp715087 : ¬ 715087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715109 : Nat.Prime 715109 := by norm_num
theorem hc1715109 : (K28Cubic.c1 : ZMod 715109) ≠ 0 := by decide
theorem hpExp715109 : ¬ 715109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715123 : Nat.Prime 715123 := by norm_num
theorem hc1715123 : (K28Cubic.c1 : ZMod 715123) ≠ 0 := by decide
theorem hpExp715123 : ¬ 715123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715153 : Nat.Prime 715153 := by norm_num
theorem hc1715153 : (K28Cubic.c1 : ZMod 715153) ≠ 0 := by decide
theorem hpExp715153 : ¬ 715153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715159 : Nat.Prime 715159 := by norm_num
theorem hc1715159 : (K28Cubic.c1 : ZMod 715159) ≠ 0 := by decide
theorem hpExp715159 : ¬ 715159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715171 : Nat.Prime 715171 := by norm_num
theorem hc1715171 : (K28Cubic.c1 : ZMod 715171) ≠ 0 := by decide
theorem hpExp715171 : ¬ 715171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715189 : Nat.Prime 715189 := by norm_num
theorem hc1715189 : (K28Cubic.c1 : ZMod 715189) ≠ 0 := by decide
theorem hpExp715189 : ¬ 715189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715193 : Nat.Prime 715193 := by norm_num
theorem hc1715193 : (K28Cubic.c1 : ZMod 715193) ≠ 0 := by decide
theorem hpExp715193 : ¬ 715193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715229 : Nat.Prime 715229 := by norm_num
theorem hc1715229 : (K28Cubic.c1 : ZMod 715229) ≠ 0 := by decide
theorem hpExp715229 : ¬ 715229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715249 : Nat.Prime 715249 := by norm_num
theorem hc1715249 : (K28Cubic.c1 : ZMod 715249) ≠ 0 := by decide
theorem hpExp715249 : ¬ 715249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715301 : Nat.Prime 715301 := by norm_num
theorem hc1715301 : (K28Cubic.c1 : ZMod 715301) ≠ 0 := by decide
theorem hpExp715301 : ¬ 715301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715303 : Nat.Prime 715303 := by norm_num
theorem hc1715303 : (K28Cubic.c1 : ZMod 715303) ≠ 0 := by decide
theorem hpExp715303 : ¬ 715303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715357 : Nat.Prime 715357 := by norm_num
theorem hc1715357 : (K28Cubic.c1 : ZMod 715357) ≠ 0 := by decide
theorem hpExp715357 : ¬ 715357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715361 : Nat.Prime 715361 := by norm_num
theorem hc1715361 : (K28Cubic.c1 : ZMod 715361) ≠ 0 := by decide
theorem hpExp715361 : ¬ 715361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715373 : Nat.Prime 715373 := by norm_num
theorem hc1715373 : (K28Cubic.c1 : ZMod 715373) ≠ 0 := by decide
theorem hpExp715373 : ¬ 715373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715397 : Nat.Prime 715397 := by norm_num
theorem hc1715397 : (K28Cubic.c1 : ZMod 715397) ≠ 0 := by decide
theorem hpExp715397 : ¬ 715397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715417 : Nat.Prime 715417 := by norm_num
theorem hc1715417 : (K28Cubic.c1 : ZMod 715417) ≠ 0 := by decide
theorem hpExp715417 : ¬ 715417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715439 : Nat.Prime 715439 := by norm_num
theorem hc1715439 : (K28Cubic.c1 : ZMod 715439) ≠ 0 := by decide
theorem hpExp715439 : ¬ 715439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715441 : Nat.Prime 715441 := by norm_num
theorem hc1715441 : (K28Cubic.c1 : ZMod 715441) ≠ 0 := by decide
theorem hpExp715441 : ¬ 715441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715453 : Nat.Prime 715453 := by norm_num
theorem hc1715453 : (K28Cubic.c1 : ZMod 715453) ≠ 0 := by decide
theorem hpExp715453 : ¬ 715453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715457 : Nat.Prime 715457 := by norm_num
theorem hc1715457 : (K28Cubic.c1 : ZMod 715457) ≠ 0 := by decide
theorem hpExp715457 : ¬ 715457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715499 : Nat.Prime 715499 := by norm_num
theorem hc1715499 : (K28Cubic.c1 : ZMod 715499) ≠ 0 := by decide
theorem hpExp715499 : ¬ 715499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715523 : Nat.Prime 715523 := by norm_num
theorem hc1715523 : (K28Cubic.c1 : ZMod 715523) ≠ 0 := by decide
theorem hpExp715523 : ¬ 715523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715537 : Nat.Prime 715537 := by norm_num
theorem hc1715537 : (K28Cubic.c1 : ZMod 715537) ≠ 0 := by decide
theorem hpExp715537 : ¬ 715537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715549 : Nat.Prime 715549 := by norm_num
theorem hc1715549 : (K28Cubic.c1 : ZMod 715549) ≠ 0 := by decide
theorem hpExp715549 : ¬ 715549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715567 : Nat.Prime 715567 := by norm_num
theorem hc1715567 : (K28Cubic.c1 : ZMod 715567) ≠ 0 := by decide
theorem hpExp715567 : ¬ 715567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715571 : Nat.Prime 715571 := by norm_num
theorem hc1715571 : (K28Cubic.c1 : ZMod 715571) ≠ 0 := by decide
theorem hpExp715571 : ¬ 715571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715579 : Nat.Prime 715579 := by norm_num
theorem hc1715579 : (K28Cubic.c1 : ZMod 715579) ≠ 0 := by decide
theorem hpExp715579 : ¬ 715579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715621 : Nat.Prime 715621 := by norm_num
theorem hc1715621 : (K28Cubic.c1 : ZMod 715621) ≠ 0 := by decide
theorem hpExp715621 : ¬ 715621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715643 : Nat.Prime 715643 := by norm_num
theorem hc1715643 : (K28Cubic.c1 : ZMod 715643) ≠ 0 := by decide
theorem hpExp715643 : ¬ 715643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715679 : Nat.Prime 715679 := by norm_num
theorem hc1715679 : (K28Cubic.c1 : ZMod 715679) ≠ 0 := by decide
theorem hpExp715679 : ¬ 715679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715681 : Nat.Prime 715681 := by norm_num
theorem hc1715681 : (K28Cubic.c1 : ZMod 715681) ≠ 0 := by decide
theorem hpExp715681 : ¬ 715681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715739 : Nat.Prime 715739 := by norm_num
theorem hc1715739 : (K28Cubic.c1 : ZMod 715739) ≠ 0 := by decide
theorem hpExp715739 : ¬ 715739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715777 : Nat.Prime 715777 := by norm_num
theorem hc1715777 : (K28Cubic.c1 : ZMod 715777) ≠ 0 := by decide
theorem hpExp715777 : ¬ 715777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715811 : Nat.Prime 715811 := by norm_num
theorem hc1715811 : (K28Cubic.c1 : ZMod 715811) ≠ 0 := by decide
theorem hpExp715811 : ¬ 715811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715817 : Nat.Prime 715817 := by norm_num
theorem hc1715817 : (K28Cubic.c1 : ZMod 715817) ≠ 0 := by decide
theorem hpExp715817 : ¬ 715817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715843 : Nat.Prime 715843 := by norm_num
theorem hc1715843 : (K28Cubic.c1 : ZMod 715843) ≠ 0 := by decide
theorem hpExp715843 : ¬ 715843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715849 : Nat.Prime 715849 := by norm_num
theorem hc1715849 : (K28Cubic.c1 : ZMod 715849) ≠ 0 := by decide
theorem hpExp715849 : ¬ 715849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715859 : Nat.Prime 715859 := by norm_num
theorem hc1715859 : (K28Cubic.c1 : ZMod 715859) ≠ 0 := by decide
theorem hpExp715859 : ¬ 715859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715867 : Nat.Prime 715867 := by norm_num
theorem hc1715867 : (K28Cubic.c1 : ZMod 715867) ≠ 0 := by decide
theorem hpExp715867 : ¬ 715867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715879 : Nat.Prime 715879 := by norm_num
theorem hc1715879 : (K28Cubic.c1 : ZMod 715879) ≠ 0 := by decide
theorem hpExp715879 : ¬ 715879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715889 : Nat.Prime 715889 := by norm_num
theorem hc1715889 : (K28Cubic.c1 : ZMod 715889) ≠ 0 := by decide
theorem hpExp715889 : ¬ 715889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715903 : Nat.Prime 715903 := by norm_num
theorem hc1715903 : (K28Cubic.c1 : ZMod 715903) ≠ 0 := by decide
theorem hpExp715903 : ¬ 715903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715909 : Nat.Prime 715909 := by norm_num
theorem hc1715909 : (K28Cubic.c1 : ZMod 715909) ≠ 0 := by decide
theorem hpExp715909 : ¬ 715909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715919 : Nat.Prime 715919 := by norm_num
theorem hc1715919 : (K28Cubic.c1 : ZMod 715919) ≠ 0 := by decide
theorem hpExp715919 : ¬ 715919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715927 : Nat.Prime 715927 := by norm_num
theorem hc1715927 : (K28Cubic.c1 : ZMod 715927) ≠ 0 := by decide
theorem hpExp715927 : ¬ 715927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715943 : Nat.Prime 715943 := by norm_num
theorem hc1715943 : (K28Cubic.c1 : ZMod 715943) ≠ 0 := by decide
theorem hpExp715943 : ¬ 715943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715961 : Nat.Prime 715961 := by norm_num
theorem hc1715961 : (K28Cubic.c1 : ZMod 715961) ≠ 0 := by decide
theorem hpExp715961 : ¬ 715961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715963 : Nat.Prime 715963 := by norm_num
theorem hc1715963 : (K28Cubic.c1 : ZMod 715963) ≠ 0 := by decide
theorem hpExp715963 : ¬ 715963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715969 : Nat.Prime 715969 := by norm_num
theorem hc1715969 : (K28Cubic.c1 : ZMod 715969) ≠ 0 := by decide
theorem hpExp715969 : ¬ 715969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp715991 : Nat.Prime 715991 := by norm_num
theorem hc1715991 : (K28Cubic.c1 : ZMod 715991) ≠ 0 := by decide
theorem hpExp715991 : ¬ 715991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 715991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716033 : Nat.Prime 716033 := by norm_num
theorem hc1716033 : (K28Cubic.c1 : ZMod 716033) ≠ 0 := by decide
theorem hpExp716033 : ¬ 716033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716063 : Nat.Prime 716063 := by norm_num
theorem hc1716063 : (K28Cubic.c1 : ZMod 716063) ≠ 0 := by decide
theorem hpExp716063 : ¬ 716063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716087 : Nat.Prime 716087 := by norm_num
theorem hc1716087 : (K28Cubic.c1 : ZMod 716087) ≠ 0 := by decide
theorem hpExp716087 : ¬ 716087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716117 : Nat.Prime 716117 := by norm_num
theorem hc1716117 : (K28Cubic.c1 : ZMod 716117) ≠ 0 := by decide
theorem hpExp716117 : ¬ 716117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716123 : Nat.Prime 716123 := by norm_num
theorem hc1716123 : (K28Cubic.c1 : ZMod 716123) ≠ 0 := by decide
theorem hpExp716123 : ¬ 716123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716137 : Nat.Prime 716137 := by norm_num
theorem hc1716137 : (K28Cubic.c1 : ZMod 716137) ≠ 0 := by decide
theorem hpExp716137 : ¬ 716137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716171 : Nat.Prime 716171 := by norm_num
theorem hc1716171 : (K28Cubic.c1 : ZMod 716171) ≠ 0 := by decide
theorem hpExp716171 : ¬ 716171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716173 : Nat.Prime 716173 := by norm_num
theorem hc1716173 : (K28Cubic.c1 : ZMod 716173) ≠ 0 := by decide
theorem hpExp716173 : ¬ 716173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716257 : Nat.Prime 716257 := by norm_num
theorem hc1716257 : (K28Cubic.c1 : ZMod 716257) ≠ 0 := by decide
theorem hpExp716257 : ¬ 716257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716291 : Nat.Prime 716291 := by norm_num
theorem hc1716291 : (K28Cubic.c1 : ZMod 716291) ≠ 0 := by decide
theorem hpExp716291 : ¬ 716291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716299 : Nat.Prime 716299 := by norm_num
theorem hc1716299 : (K28Cubic.c1 : ZMod 716299) ≠ 0 := by decide
theorem hpExp716299 : ¬ 716299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716321 : Nat.Prime 716321 := by norm_num
theorem hc1716321 : (K28Cubic.c1 : ZMod 716321) ≠ 0 := by decide
theorem hpExp716321 : ¬ 716321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716383 : Nat.Prime 716383 := by norm_num
theorem hc1716383 : (K28Cubic.c1 : ZMod 716383) ≠ 0 := by decide
theorem hpExp716383 : ¬ 716383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716399 : Nat.Prime 716399 := by norm_num
theorem hc1716399 : (K28Cubic.c1 : ZMod 716399) ≠ 0 := by decide
theorem hpExp716399 : ¬ 716399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716413 : Nat.Prime 716413 := by norm_num
theorem hc1716413 : (K28Cubic.c1 : ZMod 716413) ≠ 0 := by decide
theorem hpExp716413 : ¬ 716413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716447 : Nat.Prime 716447 := by norm_num
theorem hc1716447 : (K28Cubic.c1 : ZMod 716447) ≠ 0 := by decide
theorem hpExp716447 : ¬ 716447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716449 : Nat.Prime 716449 := by norm_num
theorem hc1716449 : (K28Cubic.c1 : ZMod 716449) ≠ 0 := by decide
theorem hpExp716449 : ¬ 716449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716479 : Nat.Prime 716479 := by norm_num
theorem hc1716479 : (K28Cubic.c1 : ZMod 716479) ≠ 0 := by decide
theorem hpExp716479 : ¬ 716479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716483 : Nat.Prime 716483 := by norm_num
theorem hc1716483 : (K28Cubic.c1 : ZMod 716483) ≠ 0 := by decide
theorem hpExp716483 : ¬ 716483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716491 : Nat.Prime 716491 := by norm_num
theorem hc1716491 : (K28Cubic.c1 : ZMod 716491) ≠ 0 := by decide
theorem hpExp716491 : ¬ 716491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716531 : Nat.Prime 716531 := by norm_num
theorem hc1716531 : (K28Cubic.c1 : ZMod 716531) ≠ 0 := by decide
theorem hpExp716531 : ¬ 716531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716543 : Nat.Prime 716543 := by norm_num
theorem hc1716543 : (K28Cubic.c1 : ZMod 716543) ≠ 0 := by decide
theorem hpExp716543 : ¬ 716543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716591 : Nat.Prime 716591 := by norm_num
theorem hc1716591 : (K28Cubic.c1 : ZMod 716591) ≠ 0 := by decide
theorem hpExp716591 : ¬ 716591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716621 : Nat.Prime 716621 := by norm_num
theorem hc1716621 : (K28Cubic.c1 : ZMod 716621) ≠ 0 := by decide
theorem hpExp716621 : ¬ 716621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716629 : Nat.Prime 716629 := by norm_num
theorem hc1716629 : (K28Cubic.c1 : ZMod 716629) ≠ 0 := by decide
theorem hpExp716629 : ¬ 716629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716633 : Nat.Prime 716633 := by norm_num
theorem hc1716633 : (K28Cubic.c1 : ZMod 716633) ≠ 0 := by decide
theorem hpExp716633 : ¬ 716633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716659 : Nat.Prime 716659 := by norm_num
theorem hc1716659 : (K28Cubic.c1 : ZMod 716659) ≠ 0 := by decide
theorem hpExp716659 : ¬ 716659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716663 : Nat.Prime 716663 := by norm_num
theorem hc1716663 : (K28Cubic.c1 : ZMod 716663) ≠ 0 := by decide
theorem hpExp716663 : ¬ 716663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716687 : Nat.Prime 716687 := by norm_num
theorem hc1716687 : (K28Cubic.c1 : ZMod 716687) ≠ 0 := by decide
theorem hpExp716687 : ¬ 716687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716693 : Nat.Prime 716693 := by norm_num
theorem hc1716693 : (K28Cubic.c1 : ZMod 716693) ≠ 0 := by decide
theorem hpExp716693 : ¬ 716693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block57344

/-- Raw-root certificates 57344 through 57599; original columns are stored explicitly. -/
def cert57344 : Fin 256 → RootCert := ![
  { original := ⟨57361, by norm_num⟩, p := 713351, hp := Block57344.hp713351, r := 31598, t := 167903, hrt := by decide, hc1 := Block57344.hc1713351, hpExp := Block57344.hpExp713351, ht := by decide },
  { original := ⟨57362, by norm_num⟩, p := 713351, hp := Block57344.hp713351, r := 149169, t := 497854, hrt := by decide, hc1 := Block57344.hc1713351, hpExp := Block57344.hpExp713351, ht := by decide },
  { original := ⟨57363, by norm_num⟩, p := 713351, hp := Block57344.hp713351, r := 405837, t := 47594, hrt := by decide, hc1 := Block57344.hc1713351, hpExp := Block57344.hpExp713351, ht := by decide },
  { original := ⟨57364, by norm_num⟩, p := 713353, hp := Block57344.hp713353, r := 703752, t := 448930, hrt := by decide, hc1 := Block57344.hc1713353, hpExp := Block57344.hpExp713353, ht := by decide },
  { original := ⟨57365, by norm_num⟩, p := 713357, hp := Block57344.hp713357, r := 32850, t := 711928, hrt := by decide, hc1 := Block57344.hc1713357, hpExp := Block57344.hpExp713357, ht := by decide },
  { original := ⟨57366, by norm_num⟩, p := 713381, hp := Block57344.hp713381, r := 14103, t := 584100, hrt := by decide, hc1 := Block57344.hc1713381, hpExp := Block57344.hpExp713381, ht := by decide },
  { original := ⟨57367, by norm_num⟩, p := 713381, hp := Block57344.hp713381, r := 52458, t := 453025, hrt := by decide, hc1 := Block57344.hc1713381, hpExp := Block57344.hpExp713381, ht := by decide },
  { original := ⟨57368, by norm_num⟩, p := 713381, hp := Block57344.hp713381, r := 548916, t := 389637, hrt := by decide, hc1 := Block57344.hc1713381, hpExp := Block57344.hpExp713381, ht := by decide },
  { original := ⟨57369, by norm_num⟩, p := 713407, hp := Block57344.hp713407, r := 249861, t := 497197, hrt := by decide, hc1 := Block57344.hc1713407, hpExp := Block57344.hpExp713407, ht := by decide },
  { original := ⟨57370, by norm_num⟩, p := 713467, hp := Block57344.hp713467, r := 560476, t := 39512, hrt := by decide, hc1 := Block57344.hc1713467, hpExp := Block57344.hpExp713467, ht := by decide },
  { original := ⟨57371, by norm_num⟩, p := 713477, hp := Block57344.hp713477, r := 54877, t := 327161, hrt := by decide, hc1 := Block57344.hc1713477, hpExp := Block57344.hpExp713477, ht := by decide },
  { original := ⟨57372, by norm_num⟩, p := 713477, hp := Block57344.hp713477, r := 212332, t := 446228, hrt := by decide, hc1 := Block57344.hc1713477, hpExp := Block57344.hpExp713477, ht := by decide },
  { original := ⟨57373, by norm_num⟩, p := 713477, hp := Block57344.hp713477, r := 238797, t := 653565, hrt := by decide, hc1 := Block57344.hc1713477, hpExp := Block57344.hpExp713477, ht := by decide },
  { original := ⟨57374, by norm_num⟩, p := 713491, hp := Block57344.hp713491, r := 532539, t := 571301, hrt := by decide, hc1 := Block57344.hc1713491, hpExp := Block57344.hpExp713491, ht := by decide },
  { original := ⟨57375, by norm_num⟩, p := 713491, hp := Block57344.hp713491, r := 573034, t := 589723, hrt := by decide, hc1 := Block57344.hc1713491, hpExp := Block57344.hpExp713491, ht := by decide },
  { original := ⟨57376, by norm_num⟩, p := 713491, hp := Block57344.hp713491, r := 616774, t := 265958, hrt := by decide, hc1 := Block57344.hc1713491, hpExp := Block57344.hpExp713491, ht := by decide },
  { original := ⟨57377, by norm_num⟩, p := 713497, hp := Block57344.hp713497, r := 176744, t := 209307, hrt := by decide, hc1 := Block57344.hc1713497, hpExp := Block57344.hpExp713497, ht := by decide },
  { original := ⟨57378, by norm_num⟩, p := 713501, hp := Block57344.hp713501, r := 312274, t := 680778, hrt := by decide, hc1 := Block57344.hc1713501, hpExp := Block57344.hpExp713501, ht := by decide },
  { original := ⟨57379, by norm_num⟩, p := 713501, hp := Block57344.hp713501, r := 657204, t := 233395, hrt := by decide, hc1 := Block57344.hc1713501, hpExp := Block57344.hpExp713501, ht := by decide },
  { original := ⟨57380, by norm_num⟩, p := 713501, hp := Block57344.hp713501, r := 709909, t := 512829, hrt := by decide, hc1 := Block57344.hc1713501, hpExp := Block57344.hpExp713501, ht := by decide },
  { original := ⟨57381, by norm_num⟩, p := 713509, hp := Block57344.hp713509, r := 178482, t := 90109, hrt := by decide, hc1 := Block57344.hc1713509, hpExp := Block57344.hpExp713509, ht := by decide },
  { original := ⟨57382, by norm_num⟩, p := 713533, hp := Block57344.hp713533, r := 617541, t := 544247, hrt := by decide, hc1 := Block57344.hc1713533, hpExp := Block57344.hpExp713533, ht := by decide },
  { original := ⟨57383, by norm_num⟩, p := 713563, hp := Block57344.hp713563, r := 131373, t := 377404, hrt := by decide, hc1 := Block57344.hc1713563, hpExp := Block57344.hpExp713563, ht := by decide },
  { original := ⟨57384, by norm_num⟩, p := 713569, hp := Block57344.hp713569, r := 193181, t := 693960, hrt := by decide, hc1 := Block57344.hc1713569, hpExp := Block57344.hpExp713569, ht := by decide },
  { original := ⟨57385, by norm_num⟩, p := 713569, hp := Block57344.hp713569, r := 242809, t := 22822, hrt := by decide, hc1 := Block57344.hc1713569, hpExp := Block57344.hpExp713569, ht := by decide },
  { original := ⟨57386, by norm_num⟩, p := 713569, hp := Block57344.hp713569, r := 379302, t := 710356, hrt := by decide, hc1 := Block57344.hc1713569, hpExp := Block57344.hpExp713569, ht := by decide },
  { original := ⟨57387, by norm_num⟩, p := 713597, hp := Block57344.hp713597, r := 133315, t := 103117, hrt := by decide, hc1 := Block57344.hc1713597, hpExp := Block57344.hpExp713597, ht := by decide },
  { original := ⟨57388, by norm_num⟩, p := 713599, hp := Block57344.hp713599, r := 676724, t := 387867, hrt := by decide, hc1 := Block57344.hc1713599, hpExp := Block57344.hpExp713599, ht := by decide },
  { original := ⟨57389, by norm_num⟩, p := 713627, hp := Block57344.hp713627, r := 392828, t := 297933, hrt := by decide, hc1 := Block57344.hc1713627, hpExp := Block57344.hpExp713627, ht := by decide },
  { original := ⟨57390, by norm_num⟩, p := 713653, hp := Block57344.hp713653, r := 701413, t := 191287, hrt := by decide, hc1 := Block57344.hc1713653, hpExp := Block57344.hpExp713653, ht := by decide },
  { original := ⟨57391, by norm_num⟩, p := 713663, hp := Block57344.hp713663, r := 464080, t := 126073, hrt := by decide, hc1 := Block57344.hc1713663, hpExp := Block57344.hpExp713663, ht := by decide },
  { original := ⟨57392, by norm_num⟩, p := 713737, hp := Block57344.hp713737, r := 15076, t := 603472, hrt := by decide, hc1 := Block57344.hc1713737, hpExp := Block57344.hpExp713737, ht := by decide },
  { original := ⟨57393, by norm_num⟩, p := 713737, hp := Block57344.hp713737, r := 73705, t := 121093, hrt := by decide, hc1 := Block57344.hc1713737, hpExp := Block57344.hpExp713737, ht := by decide },
  { original := ⟨57394, by norm_num⟩, p := 713737, hp := Block57344.hp713737, r := 436742, t := 702909, hrt := by decide, hc1 := Block57344.hc1713737, hpExp := Block57344.hpExp713737, ht := by decide },
  { original := ⟨57395, by norm_num⟩, p := 713743, hp := Block57344.hp713743, r := 520642, t := 685822, hrt := by decide, hc1 := Block57344.hc1713743, hpExp := Block57344.hpExp713743, ht := by decide },
  { original := ⟨57396, by norm_num⟩, p := 713747, hp := Block57344.hp713747, r := 369103, t := 599499, hrt := by decide, hc1 := Block57344.hc1713747, hpExp := Block57344.hpExp713747, ht := by decide },
  { original := ⟨57397, by norm_num⟩, p := 713747, hp := Block57344.hp713747, r := 394543, t := 20343, hrt := by decide, hc1 := Block57344.hc1713747, hpExp := Block57344.hpExp713747, ht := by decide },
  { original := ⟨57398, by norm_num⟩, p := 713747, hp := Block57344.hp713747, r := 668378, t := 93905, hrt := by decide, hc1 := Block57344.hc1713747, hpExp := Block57344.hpExp713747, ht := by decide },
  { original := ⟨57399, by norm_num⟩, p := 713753, hp := Block57344.hp713753, r := 286288, t := 418033, hrt := by decide, hc1 := Block57344.hc1713753, hpExp := Block57344.hpExp713753, ht := by decide },
  { original := ⟨57400, by norm_num⟩, p := 713771, hp := Block57344.hp713771, r := 103164, t := 556518, hrt := by decide, hc1 := Block57344.hc1713771, hpExp := Block57344.hpExp713771, ht := by decide },
  { original := ⟨57401, by norm_num⟩, p := 713771, hp := Block57344.hp713771, r := 344875, t := 412390, hrt := by decide, hc1 := Block57344.hc1713771, hpExp := Block57344.hpExp713771, ht := by decide },
  { original := ⟨57402, by norm_num⟩, p := 713771, hp := Block57344.hp713771, r := 502280, t := 458634, hrt := by decide, hc1 := Block57344.hc1713771, hpExp := Block57344.hpExp713771, ht := by decide },
  { original := ⟨57403, by norm_num⟩, p := 713807, hp := Block57344.hp713807, r := 445115, t := 263171, hrt := by decide, hc1 := Block57344.hc1713807, hpExp := Block57344.hpExp713807, ht := by decide },
  { original := ⟨57404, by norm_num⟩, p := 713827, hp := Block57344.hp713827, r := 170849, t := 559225, hrt := by decide, hc1 := Block57344.hc1713827, hpExp := Block57344.hpExp713827, ht := by decide },
  { original := ⟨57405, by norm_num⟩, p := 713827, hp := Block57344.hp713827, r := 402143, t := 603301, hrt := by decide, hc1 := Block57344.hc1713827, hpExp := Block57344.hpExp713827, ht := by decide },
  { original := ⟨57406, by norm_num⟩, p := 713827, hp := Block57344.hp713827, r := 554951, t := 265128, hrt := by decide, hc1 := Block57344.hc1713827, hpExp := Block57344.hpExp713827, ht := by decide },
  { original := ⟨57407, by norm_num⟩, p := 713861, hp := Block57344.hp713861, r := 8567, t := 704405, hrt := by decide, hc1 := Block57344.hc1713861, hpExp := Block57344.hpExp713861, ht := by decide },
  { original := ⟨57408, by norm_num⟩, p := 713863, hp := Block57344.hp713863, r := 457384, t := 673396, hrt := by decide, hc1 := Block57344.hc1713863, hpExp := Block57344.hpExp713863, ht := by decide },
  { original := ⟨57409, by norm_num⟩, p := 713873, hp := Block57344.hp713873, r := 154332, t := 685010, hrt := by decide, hc1 := Block57344.hc1713873, hpExp := Block57344.hpExp713873, ht := by decide },
  { original := ⟨57410, by norm_num⟩, p := 713891, hp := Block57344.hp713891, r := 595823, t := 65182, hrt := by decide, hc1 := Block57344.hc1713891, hpExp := Block57344.hpExp713891, ht := by decide },
  { original := ⟨57411, by norm_num⟩, p := 713903, hp := Block57344.hp713903, r := 27634, t := 234281, hrt := by decide, hc1 := Block57344.hc1713903, hpExp := Block57344.hpExp713903, ht := by decide },
  { original := ⟨57412, by norm_num⟩, p := 713927, hp := Block57344.hp713927, r := 149329, t := 13681, hrt := by decide, hc1 := Block57344.hc1713927, hpExp := Block57344.hpExp713927, ht := by decide },
  { original := ⟨57413, by norm_num⟩, p := 713927, hp := Block57344.hp713927, r := 545840, t := 465685, hrt := by decide, hc1 := Block57344.hc1713927, hpExp := Block57344.hpExp713927, ht := by decide },
  { original := ⟨57414, by norm_num⟩, p := 713927, hp := Block57344.hp713927, r := 550400, t := 234561, hrt := by decide, hc1 := Block57344.hc1713927, hpExp := Block57344.hpExp713927, ht := by decide },
  { original := ⟨57415, by norm_num⟩, p := 713941, hp := Block57344.hp713941, r := 61097, t := 107269, hrt := by decide, hc1 := Block57344.hc1713941, hpExp := Block57344.hpExp713941, ht := by decide },
  { original := ⟨57416, by norm_num⟩, p := 713941, hp := Block57344.hp713941, r := 324936, t := 124941, hrt := by decide, hc1 := Block57344.hc1713941, hpExp := Block57344.hpExp713941, ht := by decide },
  { original := ⟨57417, by norm_num⟩, p := 713941, hp := Block57344.hp713941, r := 338300, t := 481731, hrt := by decide, hc1 := Block57344.hc1713941, hpExp := Block57344.hpExp713941, ht := by decide },
  { original := ⟨57418, by norm_num⟩, p := 713957, hp := Block57344.hp713957, r := 388952, t := 83179, hrt := by decide, hc1 := Block57344.hc1713957, hpExp := Block57344.hpExp713957, ht := by decide },
  { original := ⟨57419, by norm_num⟩, p := 713957, hp := Block57344.hp713957, r := 509133, t := 392916, hrt := by decide, hc1 := Block57344.hc1713957, hpExp := Block57344.hpExp713957, ht := by decide },
  { original := ⟨57420, by norm_num⟩, p := 713957, hp := Block57344.hp713957, r := 685650, t := 237862, hrt := by decide, hc1 := Block57344.hc1713957, hpExp := Block57344.hpExp713957, ht := by decide },
  { original := ⟨57421, by norm_num⟩, p := 713981, hp := Block57344.hp713981, r := 266908, t := 252940, hrt := by decide, hc1 := Block57344.hc1713981, hpExp := Block57344.hpExp713981, ht := by decide },
  { original := ⟨57422, by norm_num⟩, p := 713981, hp := Block57344.hp713981, r := 270628, t := 262639, hrt := by decide, hc1 := Block57344.hc1713981, hpExp := Block57344.hpExp713981, ht := by decide },
  { original := ⟨57423, by norm_num⟩, p := 713981, hp := Block57344.hp713981, r := 505700, t := 198402, hrt := by decide, hc1 := Block57344.hc1713981, hpExp := Block57344.hpExp713981, ht := by decide },
  { original := ⟨57424, by norm_num⟩, p := 713987, hp := Block57344.hp713987, r := 652312, t := 592079, hrt := by decide, hc1 := Block57344.hc1713987, hpExp := Block57344.hpExp713987, ht := by decide },
  { original := ⟨57425, by norm_num⟩, p := 714029, hp := Block57344.hp714029, r := 103370, t := 330104, hrt := by decide, hc1 := Block57344.hc1714029, hpExp := Block57344.hpExp714029, ht := by decide },
  { original := ⟨57426, by norm_num⟩, p := 714037, hp := Block57344.hp714037, r := 151795, t := 450263, hrt := by decide, hc1 := Block57344.hc1714037, hpExp := Block57344.hpExp714037, ht := by decide },
  { original := ⟨57427, by norm_num⟩, p := 714037, hp := Block57344.hp714037, r := 596115, t := 607989, hrt := by decide, hc1 := Block57344.hc1714037, hpExp := Block57344.hpExp714037, ht := by decide },
  { original := ⟨57428, by norm_num⟩, p := 714037, hp := Block57344.hp714037, r := 713688, t := 369822, hrt := by decide, hc1 := Block57344.hc1714037, hpExp := Block57344.hpExp714037, ht := by decide },
  { original := ⟨57429, by norm_num⟩, p := 714061, hp := Block57344.hp714061, r := 70464, t := 399763, hrt := by decide, hc1 := Block57344.hc1714061, hpExp := Block57344.hpExp714061, ht := by decide },
  { original := ⟨57430, by norm_num⟩, p := 714113, hp := Block57344.hp714113, r := 223978, t := 147738, hrt := by decide, hc1 := Block57344.hc1714113, hpExp := Block57344.hpExp714113, ht := by decide },
  { original := ⟨57431, by norm_num⟩, p := 714139, hp := Block57344.hp714139, r := 135755, t := 489987, hrt := by decide, hc1 := Block57344.hc1714139, hpExp := Block57344.hpExp714139, ht := by decide },
  { original := ⟨57432, by norm_num⟩, p := 714143, hp := Block57344.hp714143, r := 691235, t := 578180, hrt := by decide, hc1 := Block57344.hc1714143, hpExp := Block57344.hpExp714143, ht := by decide },
  { original := ⟨57433, by norm_num⟩, p := 714169, hp := Block57344.hp714169, r := 616394, t := 351455, hrt := by decide, hc1 := Block57344.hc1714169, hpExp := Block57344.hpExp714169, ht := by decide },
  { original := ⟨57434, by norm_num⟩, p := 714199, hp := Block57344.hp714199, r := 60108, t := 568404, hrt := by decide, hc1 := Block57344.hc1714199, hpExp := Block57344.hpExp714199, ht := by decide },
  { original := ⟨57435, by norm_num⟩, p := 714199, hp := Block57344.hp714199, r := 131731, t := 93951, hrt := by decide, hc1 := Block57344.hc1714199, hpExp := Block57344.hpExp714199, ht := by decide },
  { original := ⟨57436, by norm_num⟩, p := 714199, hp := Block57344.hp714199, r := 632475, t := 51844, hrt := by decide, hc1 := Block57344.hc1714199, hpExp := Block57344.hpExp714199, ht := by decide },
  { original := ⟨57437, by norm_num⟩, p := 714223, hp := Block57344.hp714223, r := 12786, t := 434318, hrt := by decide, hc1 := Block57344.hc1714223, hpExp := Block57344.hpExp714223, ht := by decide },
  { original := ⟨57438, by norm_num⟩, p := 714247, hp := Block57344.hp714247, r := 621423, t := 709893, hrt := by decide, hc1 := Block57344.hc1714247, hpExp := Block57344.hpExp714247, ht := by decide },
  { original := ⟨57439, by norm_num⟩, p := 714257, hp := Block57344.hp714257, r := 346344, t := 673456, hrt := by decide, hc1 := Block57344.hc1714257, hpExp := Block57344.hpExp714257, ht := by decide },
  { original := ⟨57440, by norm_num⟩, p := 714257, hp := Block57344.hp714257, r := 398930, t := 466115, hrt := by decide, hc1 := Block57344.hc1714257, hpExp := Block57344.hpExp714257, ht := by decide },
  { original := ⟨57441, by norm_num⟩, p := 714257, hp := Block57344.hp714257, r := 404769, t := 288943, hrt := by decide, hc1 := Block57344.hc1714257, hpExp := Block57344.hpExp714257, ht := by decide },
  { original := ⟨57442, by norm_num⟩, p := 714283, hp := Block57344.hp714283, r := 515979, t := 573024, hrt := by decide, hc1 := Block57344.hc1714283, hpExp := Block57344.hpExp714283, ht := by decide },
  { original := ⟨57443, by norm_num⟩, p := 714341, hp := Block57344.hp714341, r := 701456, t := 359824, hrt := by decide, hc1 := Block57344.hc1714341, hpExp := Block57344.hpExp714341, ht := by decide },
  { original := ⟨57444, by norm_num⟩, p := 714361, hp := Block57344.hp714361, r := 34802, t := 35788, hrt := by decide, hc1 := Block57344.hc1714361, hpExp := Block57344.hpExp714361, ht := by decide },
  { original := ⟨57445, by norm_num⟩, p := 714361, hp := Block57344.hp714361, r := 208219, t := 410407, hrt := by decide, hc1 := Block57344.hc1714361, hpExp := Block57344.hpExp714361, ht := by decide },
  { original := ⟨57446, by norm_num⟩, p := 714361, hp := Block57344.hp714361, r := 584185, t := 268166, hrt := by decide, hc1 := Block57344.hc1714361, hpExp := Block57344.hpExp714361, ht := by decide },
  { original := ⟨57447, by norm_num⟩, p := 714377, hp := Block57344.hp714377, r := 64499, t := 180632, hrt := by decide, hc1 := Block57344.hc1714377, hpExp := Block57344.hpExp714377, ht := by decide },
  { original := ⟨57448, by norm_num⟩, p := 714377, hp := Block57344.hp714377, r := 251442, t := 54029, hrt := by decide, hc1 := Block57344.hc1714377, hpExp := Block57344.hpExp714377, ht := by decide },
  { original := ⟨57449, by norm_num⟩, p := 714377, hp := Block57344.hp714377, r := 459641, t := 479716, hrt := by decide, hc1 := Block57344.hc1714377, hpExp := Block57344.hpExp714377, ht := by decide },
  { original := ⟨57450, by norm_num⟩, p := 714481, hp := Block57344.hp714481, r := 80768, t := 131765, hrt := by decide, hc1 := Block57344.hc1714481, hpExp := Block57344.hpExp714481, ht := by decide },
  { original := ⟨57451, by norm_num⟩, p := 714487, hp := Block57344.hp714487, r := 612598, t := 567288, hrt := by decide, hc1 := Block57344.hc1714487, hpExp := Block57344.hpExp714487, ht := by decide },
  { original := ⟨57452, by norm_num⟩, p := 714509, hp := Block57344.hp714509, r := 129831, t := 629434, hrt := by decide, hc1 := Block57344.hc1714509, hpExp := Block57344.hpExp714509, ht := by decide },
  { original := ⟨57453, by norm_num⟩, p := 714509, hp := Block57344.hp714509, r := 230018, t := 534657, hrt := by decide, hc1 := Block57344.hc1714509, hpExp := Block57344.hpExp714509, ht := by decide },
  { original := ⟨57454, by norm_num⟩, p := 714509, hp := Block57344.hp714509, r := 517851, t := 264927, hrt := by decide, hc1 := Block57344.hc1714509, hpExp := Block57344.hpExp714509, ht := by decide },
  { original := ⟨57455, by norm_num⟩, p := 714517, hp := Block57344.hp714517, r := 427584, t := 148194, hrt := by decide, hc1 := Block57344.hc1714517, hpExp := Block57344.hpExp714517, ht := by decide },
  { original := ⟨57456, by norm_num⟩, p := 714521, hp := Block57344.hp714521, r := 313614, t := 479754, hrt := by decide, hc1 := Block57344.hc1714521, hpExp := Block57344.hpExp714521, ht := by decide },
  { original := ⟨57457, by norm_num⟩, p := 714529, hp := Block57344.hp714529, r := 279295, t := 207155, hrt := by decide, hc1 := Block57344.hc1714529, hpExp := Block57344.hpExp714529, ht := by decide },
  { original := ⟨57458, by norm_num⟩, p := 714557, hp := Block57344.hp714557, r := 137059, t := 36027, hrt := by decide, hc1 := Block57344.hc1714557, hpExp := Block57344.hpExp714557, ht := by decide },
  { original := ⟨57459, by norm_num⟩, p := 714557, hp := Block57344.hp714557, r := 397768, t := 670631, hrt := by decide, hc1 := Block57344.hc1714557, hpExp := Block57344.hpExp714557, ht := by decide },
  { original := ⟨57460, by norm_num⟩, p := 714557, hp := Block57344.hp714557, r := 524162, t := 7899, hrt := by decide, hc1 := Block57344.hc1714557, hpExp := Block57344.hpExp714557, ht := by decide },
  { original := ⟨57461, by norm_num⟩, p := 714577, hp := Block57344.hp714577, r := 322224, t := 484617, hrt := by decide, hc1 := Block57344.hc1714577, hpExp := Block57344.hpExp714577, ht := by decide },
  { original := ⟨57462, by norm_num⟩, p := 714601, hp := Block57344.hp714601, r := 123773, t := 322647, hrt := by decide, hc1 := Block57344.hc1714601, hpExp := Block57344.hpExp714601, ht := by decide },
  { original := ⟨57463, by norm_num⟩, p := 714619, hp := Block57344.hp714619, r := 360944, t := 440020, hrt := by decide, hc1 := Block57344.hc1714619, hpExp := Block57344.hpExp714619, ht := by decide },
  { original := ⟨57464, by norm_num⟩, p := 714619, hp := Block57344.hp714619, r := 543903, t := 150603, hrt := by decide, hc1 := Block57344.hc1714619, hpExp := Block57344.hpExp714619, ht := by decide },
  { original := ⟨57465, by norm_num⟩, p := 714619, hp := Block57344.hp714619, r := 594637, t := 123996, hrt := by decide, hc1 := Block57344.hc1714619, hpExp := Block57344.hpExp714619, ht := by decide },
  { original := ⟨57466, by norm_num⟩, p := 714751, hp := Block57344.hp714751, r := 295405, t := 215687, hrt := by decide, hc1 := Block57344.hc1714751, hpExp := Block57344.hpExp714751, ht := by decide },
  { original := ⟨57467, by norm_num⟩, p := 714773, hp := Block57344.hp714773, r := 173597, t := 536505, hrt := by decide, hc1 := Block57344.hc1714773, hpExp := Block57344.hpExp714773, ht := by decide },
  { original := ⟨57468, by norm_num⟩, p := 714773, hp := Block57344.hp714773, r := 232699, t := 9069, hrt := by decide, hc1 := Block57344.hc1714773, hpExp := Block57344.hpExp714773, ht := by decide },
  { original := ⟨57469, by norm_num⟩, p := 714773, hp := Block57344.hp714773, r := 676288, t := 169199, hrt := by decide, hc1 := Block57344.hc1714773, hpExp := Block57344.hpExp714773, ht := by decide },
  { original := ⟨57470, by norm_num⟩, p := 714787, hp := Block57344.hp714787, r := 707304, t := 475531, hrt := by decide, hc1 := Block57344.hc1714787, hpExp := Block57344.hpExp714787, ht := by decide },
  { original := ⟨57471, by norm_num⟩, p := 714797, hp := Block57344.hp714797, r := 60782, t := 200458, hrt := by decide, hc1 := Block57344.hc1714797, hpExp := Block57344.hpExp714797, ht := by decide },
  { original := ⟨57472, by norm_num⟩, p := 714797, hp := Block57344.hp714797, r := 150549, t := 175756, hrt := by decide, hc1 := Block57344.hc1714797, hpExp := Block57344.hpExp714797, ht := by decide },
  { original := ⟨57473, by norm_num⟩, p := 714797, hp := Block57344.hp714797, r := 672990, t := 338583, hrt := by decide, hc1 := Block57344.hc1714797, hpExp := Block57344.hpExp714797, ht := by decide },
  { original := ⟨57474, by norm_num⟩, p := 714809, hp := Block57344.hp714809, r := 459059, t := 553465, hrt := by decide, hc1 := Block57344.hc1714809, hpExp := Block57344.hpExp714809, ht := by decide },
  { original := ⟨57475, by norm_num⟩, p := 714827, hp := Block57344.hp714827, r := 387490, t := 129219, hrt := by decide, hc1 := Block57344.hc1714827, hpExp := Block57344.hpExp714827, ht := by decide },
  { original := ⟨57476, by norm_num⟩, p := 714841, hp := Block57344.hp714841, r := 194127, t := 328814, hrt := by decide, hc1 := Block57344.hc1714841, hpExp := Block57344.hpExp714841, ht := by decide },
  { original := ⟨57477, by norm_num⟩, p := 714851, hp := Block57344.hp714851, r := 635482, t := 484416, hrt := by decide, hc1 := Block57344.hc1714851, hpExp := Block57344.hpExp714851, ht := by decide },
  { original := ⟨57478, by norm_num⟩, p := 714853, hp := Block57344.hp714853, r := 641741, t := 231341, hrt := by decide, hc1 := Block57344.hc1714853, hpExp := Block57344.hpExp714853, ht := by decide },
  { original := ⟨57479, by norm_num⟩, p := 714869, hp := Block57344.hp714869, r := 440671, t := 494036, hrt := by decide, hc1 := Block57344.hc1714869, hpExp := Block57344.hpExp714869, ht := by decide },
  { original := ⟨57480, by norm_num⟩, p := 714881, hp := Block57344.hp714881, r := 468578, t := 599244, hrt := by decide, hc1 := Block57344.hc1714881, hpExp := Block57344.hpExp714881, ht := by decide },
  { original := ⟨57481, by norm_num⟩, p := 714893, hp := Block57344.hp714893, r := 518455, t := 286159, hrt := by decide, hc1 := Block57344.hc1714893, hpExp := Block57344.hpExp714893, ht := by decide },
  { original := ⟨57482, by norm_num⟩, p := 714907, hp := Block57344.hp714907, r := 22295, t := 713238, hrt := by decide, hc1 := Block57344.hc1714907, hpExp := Block57344.hpExp714907, ht := by decide },
  { original := ⟨57483, by norm_num⟩, p := 714911, hp := Block57344.hp714911, r := 348253, t := 547193, hrt := by decide, hc1 := Block57344.hc1714911, hpExp := Block57344.hpExp714911, ht := by decide },
  { original := ⟨57484, by norm_num⟩, p := 714919, hp := Block57344.hp714919, r := 237265, t := 615984, hrt := by decide, hc1 := Block57344.hc1714919, hpExp := Block57344.hpExp714919, ht := by decide },
  { original := ⟨57485, by norm_num⟩, p := 714919, hp := Block57344.hp714919, r := 353718, t := 364594, hrt := by decide, hc1 := Block57344.hc1714919, hpExp := Block57344.hpExp714919, ht := by decide },
  { original := ⟨57486, by norm_num⟩, p := 714919, hp := Block57344.hp714919, r := 661796, t := 449260, hrt := by decide, hc1 := Block57344.hc1714919, hpExp := Block57344.hpExp714919, ht := by decide },
  { original := ⟨57487, by norm_num⟩, p := 714947, hp := Block57344.hp714947, r := 358827, t := 582800, hrt := by decide, hc1 := Block57344.hc1714947, hpExp := Block57344.hpExp714947, ht := by decide },
  { original := ⟨57488, by norm_num⟩, p := 714949, hp := Block57344.hp714949, r := 336301, t := 159358, hrt := by decide, hc1 := Block57344.hc1714949, hpExp := Block57344.hpExp714949, ht := by decide },
  { original := ⟨57489, by norm_num⟩, p := 714991, hp := Block57344.hp714991, r := 101620, t := 328174, hrt := by decide, hc1 := Block57344.hc1714991, hpExp := Block57344.hpExp714991, ht := by decide },
  { original := ⟨57490, by norm_num⟩, p := 715019, hp := Block57344.hp715019, r := 19953, t := 363195, hrt := by decide, hc1 := Block57344.hc1715019, hpExp := Block57344.hpExp715019, ht := by decide },
  { original := ⟨57491, by norm_num⟩, p := 715031, hp := Block57344.hp715031, r := 423427, t := 219236, hrt := by decide, hc1 := Block57344.hc1715031, hpExp := Block57344.hpExp715031, ht := by decide },
  { original := ⟨57492, by norm_num⟩, p := 715049, hp := Block57344.hp715049, r := 159384, t := 693455, hrt := by decide, hc1 := Block57344.hc1715049, hpExp := Block57344.hpExp715049, ht := by decide },
  { original := ⟨57493, by norm_num⟩, p := 715063, hp := Block57344.hp715063, r := 386256, t := 680747, hrt := by decide, hc1 := Block57344.hc1715063, hpExp := Block57344.hpExp715063, ht := by decide },
  { original := ⟨57494, by norm_num⟩, p := 715069, hp := Block57344.hp715069, r := 601657, t := 332568, hrt := by decide, hc1 := Block57344.hc1715069, hpExp := Block57344.hpExp715069, ht := by decide },
  { original := ⟨57495, by norm_num⟩, p := 715073, hp := Block57344.hp715073, r := 55513, t := 103841, hrt := by decide, hc1 := Block57344.hc1715073, hpExp := Block57344.hpExp715073, ht := by decide },
  { original := ⟨57496, by norm_num⟩, p := 715087, hp := Block57344.hp715087, r := 602184, t := 514821, hrt := by decide, hc1 := Block57344.hc1715087, hpExp := Block57344.hpExp715087, ht := by decide },
  { original := ⟨57497, by norm_num⟩, p := 715109, hp := Block57344.hp715109, r := 525374, t := 382817, hrt := by decide, hc1 := Block57344.hc1715109, hpExp := Block57344.hpExp715109, ht := by decide },
  { original := ⟨57498, by norm_num⟩, p := 715123, hp := Block57344.hp715123, r := 710844, t := 494118, hrt := by decide, hc1 := Block57344.hc1715123, hpExp := Block57344.hpExp715123, ht := by decide },
  { original := ⟨57499, by norm_num⟩, p := 715153, hp := Block57344.hp715153, r := 43736, t := 353971, hrt := by decide, hc1 := Block57344.hc1715153, hpExp := Block57344.hpExp715153, ht := by decide },
  { original := ⟨57500, by norm_num⟩, p := 715153, hp := Block57344.hp715153, r := 224612, t := 292815, hrt := by decide, hc1 := Block57344.hc1715153, hpExp := Block57344.hpExp715153, ht := by decide },
  { original := ⟨57501, by norm_num⟩, p := 715153, hp := Block57344.hp715153, r := 624301, t := 68367, hrt := by decide, hc1 := Block57344.hc1715153, hpExp := Block57344.hpExp715153, ht := by decide },
  { original := ⟨57502, by norm_num⟩, p := 715159, hp := Block57344.hp715159, r := 400286, t := 15912, hrt := by decide, hc1 := Block57344.hc1715159, hpExp := Block57344.hpExp715159, ht := by decide },
  { original := ⟨57503, by norm_num⟩, p := 715171, hp := Block57344.hp715171, r := 150288, t := 17531, hrt := by decide, hc1 := Block57344.hc1715171, hpExp := Block57344.hpExp715171, ht := by decide },
  { original := ⟨57504, by norm_num⟩, p := 715171, hp := Block57344.hp715171, r := 537898, t := 120013, hrt := by decide, hc1 := Block57344.hc1715171, hpExp := Block57344.hpExp715171, ht := by decide },
  { original := ⟨57505, by norm_num⟩, p := 715171, hp := Block57344.hp715171, r := 589097, t := 577627, hrt := by decide, hc1 := Block57344.hc1715171, hpExp := Block57344.hpExp715171, ht := by decide },
  { original := ⟨57506, by norm_num⟩, p := 715189, hp := Block57344.hp715189, r := 617682, t := 458397, hrt := by decide, hc1 := Block57344.hc1715189, hpExp := Block57344.hpExp715189, ht := by decide },
  { original := ⟨57507, by norm_num⟩, p := 715193, hp := Block57344.hp715193, r := 385975, t := 154330, hrt := by decide, hc1 := Block57344.hc1715193, hpExp := Block57344.hpExp715193, ht := by decide },
  { original := ⟨57508, by norm_num⟩, p := 715229, hp := Block57344.hp715229, r := 47838, t := 682742, hrt := by decide, hc1 := Block57344.hc1715229, hpExp := Block57344.hpExp715229, ht := by decide },
  { original := ⟨57509, by norm_num⟩, p := 715249, hp := Block57344.hp715249, r := 283113, t := 660491, hrt := by decide, hc1 := Block57344.hc1715249, hpExp := Block57344.hpExp715249, ht := by decide },
  { original := ⟨57510, by norm_num⟩, p := 715301, hp := Block57344.hp715301, r := 255370, t := 45667, hrt := by decide, hc1 := Block57344.hc1715301, hpExp := Block57344.hpExp715301, ht := by decide },
  { original := ⟨57511, by norm_num⟩, p := 715303, hp := Block57344.hp715303, r := 17015, t := 161606, hrt := by decide, hc1 := Block57344.hc1715303, hpExp := Block57344.hpExp715303, ht := by decide },
  { original := ⟨57512, by norm_num⟩, p := 715357, hp := Block57344.hp715357, r := 389155, t := 463748, hrt := by decide, hc1 := Block57344.hc1715357, hpExp := Block57344.hpExp715357, ht := by decide },
  { original := ⟨57513, by norm_num⟩, p := 715361, hp := Block57344.hp715361, r := 408079, t := 141730, hrt := by decide, hc1 := Block57344.hc1715361, hpExp := Block57344.hpExp715361, ht := by decide },
  { original := ⟨57514, by norm_num⟩, p := 715373, hp := Block57344.hp715373, r := 512508, t := 533889, hrt := by decide, hc1 := Block57344.hc1715373, hpExp := Block57344.hpExp715373, ht := by decide },
  { original := ⟨57515, by norm_num⟩, p := 715397, hp := Block57344.hp715397, r := 117996, t := 255081, hrt := by decide, hc1 := Block57344.hc1715397, hpExp := Block57344.hpExp715397, ht := by decide },
  { original := ⟨57516, by norm_num⟩, p := 715397, hp := Block57344.hp715397, r := 268790, t := 567467, hrt := by decide, hc1 := Block57344.hc1715397, hpExp := Block57344.hpExp715397, ht := by decide },
  { original := ⟨57517, by norm_num⟩, p := 715397, hp := Block57344.hp715397, r := 498111, t := 608246, hrt := by decide, hc1 := Block57344.hc1715397, hpExp := Block57344.hpExp715397, ht := by decide },
  { original := ⟨57518, by norm_num⟩, p := 715417, hp := Block57344.hp715417, r := 223608, t := 304428, hrt := by decide, hc1 := Block57344.hc1715417, hpExp := Block57344.hpExp715417, ht := by decide },
  { original := ⟨57519, by norm_num⟩, p := 715439, hp := Block57344.hp715439, r := 585141, t := 696538, hrt := by decide, hc1 := Block57344.hc1715439, hpExp := Block57344.hpExp715439, ht := by decide },
  { original := ⟨57520, by norm_num⟩, p := 715441, hp := Block57344.hp715441, r := 305177, t := 440915, hrt := by decide, hc1 := Block57344.hc1715441, hpExp := Block57344.hpExp715441, ht := by decide },
  { original := ⟨57521, by norm_num⟩, p := 715441, hp := Block57344.hp715441, r := 422562, t := 559030, hrt := by decide, hc1 := Block57344.hc1715441, hpExp := Block57344.hpExp715441, ht := by decide },
  { original := ⟨57522, by norm_num⟩, p := 715441, hp := Block57344.hp715441, r := 706481, t := 430937, hrt := by decide, hc1 := Block57344.hc1715441, hpExp := Block57344.hpExp715441, ht := by decide },
  { original := ⟨57523, by norm_num⟩, p := 715453, hp := Block57344.hp715453, r := 243220, t := 229020, hrt := by decide, hc1 := Block57344.hc1715453, hpExp := Block57344.hpExp715453, ht := by decide },
  { original := ⟨57524, by norm_num⟩, p := 715457, hp := Block57344.hp715457, r := 83384, t := 68564, hrt := by decide, hc1 := Block57344.hc1715457, hpExp := Block57344.hpExp715457, ht := by decide },
  { original := ⟨57525, by norm_num⟩, p := 715499, hp := Block57344.hp715499, r := 221075, t := 89634, hrt := by decide, hc1 := Block57344.hc1715499, hpExp := Block57344.hpExp715499, ht := by decide },
  { original := ⟨57526, by norm_num⟩, p := 715523, hp := Block57344.hp715523, r := 619116, t := 352360, hrt := by decide, hc1 := Block57344.hc1715523, hpExp := Block57344.hpExp715523, ht := by decide },
  { original := ⟨57527, by norm_num⟩, p := 715537, hp := Block57344.hp715537, r := 575400, t := 235639, hrt := by decide, hc1 := Block57344.hc1715537, hpExp := Block57344.hpExp715537, ht := by decide },
  { original := ⟨57528, by norm_num⟩, p := 715549, hp := Block57344.hp715549, r := 144156, t := 10136, hrt := by decide, hc1 := Block57344.hc1715549, hpExp := Block57344.hpExp715549, ht := by decide },
  { original := ⟨57529, by norm_num⟩, p := 715567, hp := Block57344.hp715567, r := 346302, t := 372410, hrt := by decide, hc1 := Block57344.hc1715567, hpExp := Block57344.hpExp715567, ht := by decide },
  { original := ⟨57530, by norm_num⟩, p := 715571, hp := Block57344.hp715571, r := 156230, t := 527258, hrt := by decide, hc1 := Block57344.hc1715571, hpExp := Block57344.hpExp715571, ht := by decide },
  { original := ⟨57531, by norm_num⟩, p := 715579, hp := Block57344.hp715579, r := 439909, t := 261760, hrt := by decide, hc1 := Block57344.hc1715579, hpExp := Block57344.hpExp715579, ht := by decide },
  { original := ⟨57532, by norm_num⟩, p := 715579, hp := Block57344.hp715579, r := 677610, t := 618809, hrt := by decide, hc1 := Block57344.hc1715579, hpExp := Block57344.hpExp715579, ht := by decide },
  { original := ⟨57533, by norm_num⟩, p := 715579, hp := Block57344.hp715579, r := 700625, t := 550589, hrt := by decide, hc1 := Block57344.hc1715579, hpExp := Block57344.hpExp715579, ht := by decide },
  { original := ⟨57534, by norm_num⟩, p := 715621, hp := Block57344.hp715621, r := 437170, t := 583647, hrt := by decide, hc1 := Block57344.hc1715621, hpExp := Block57344.hpExp715621, ht := by decide },
  { original := ⟨57535, by norm_num⟩, p := 715643, hp := Block57344.hp715643, r := 65041, t := 478500, hrt := by decide, hc1 := Block57344.hc1715643, hpExp := Block57344.hpExp715643, ht := by decide },
  { original := ⟨57536, by norm_num⟩, p := 715679, hp := Block57344.hp715679, r := 705846, t := 542572, hrt := by decide, hc1 := Block57344.hc1715679, hpExp := Block57344.hpExp715679, ht := by decide },
  { original := ⟨57537, by norm_num⟩, p := 715681, hp := Block57344.hp715681, r := 548822, t := 510593, hrt := by decide, hc1 := Block57344.hc1715681, hpExp := Block57344.hpExp715681, ht := by decide },
  { original := ⟨57538, by norm_num⟩, p := 715739, hp := Block57344.hp715739, r := 676817, t := 230728, hrt := by decide, hc1 := Block57344.hc1715739, hpExp := Block57344.hpExp715739, ht := by decide },
  { original := ⟨57539, by norm_num⟩, p := 715777, hp := Block57344.hp715777, r := 487447, t := 484195, hrt := by decide, hc1 := Block57344.hc1715777, hpExp := Block57344.hpExp715777, ht := by decide },
  { original := ⟨57540, by norm_num⟩, p := 715777, hp := Block57344.hp715777, r := 513136, t := 597263, hrt := by decide, hc1 := Block57344.hc1715777, hpExp := Block57344.hpExp715777, ht := by decide },
  { original := ⟨57541, by norm_num⟩, p := 715777, hp := Block57344.hp715777, r := 635215, t := 350096, hrt := by decide, hc1 := Block57344.hc1715777, hpExp := Block57344.hpExp715777, ht := by decide },
  { original := ⟨57542, by norm_num⟩, p := 715811, hp := Block57344.hp715811, r := 201380, t := 140205, hrt := by decide, hc1 := Block57344.hc1715811, hpExp := Block57344.hpExp715811, ht := by decide },
  { original := ⟨57543, by norm_num⟩, p := 715817, hp := Block57344.hp715817, r := 588577, t := 492918, hrt := by decide, hc1 := Block57344.hc1715817, hpExp := Block57344.hpExp715817, ht := by decide },
  { original := ⟨57544, by norm_num⟩, p := 715843, hp := Block57344.hp715843, r := 21092, t := 706206, hrt := by decide, hc1 := Block57344.hc1715843, hpExp := Block57344.hpExp715843, ht := by decide },
  { original := ⟨57545, by norm_num⟩, p := 715849, hp := Block57344.hp715849, r := 96753, t := 114145, hrt := by decide, hc1 := Block57344.hc1715849, hpExp := Block57344.hpExp715849, ht := by decide },
  { original := ⟨57546, by norm_num⟩, p := 715859, hp := Block57344.hp715859, r := 20772, t := 434481, hrt := by decide, hc1 := Block57344.hc1715859, hpExp := Block57344.hpExp715859, ht := by decide },
  { original := ⟨57547, by norm_num⟩, p := 715867, hp := Block57344.hp715867, r := 483083, t := 570689, hrt := by decide, hc1 := Block57344.hc1715867, hpExp := Block57344.hpExp715867, ht := by decide },
  { original := ⟨57548, by norm_num⟩, p := 715879, hp := Block57344.hp715879, r := 480695, t := 334131, hrt := by decide, hc1 := Block57344.hc1715879, hpExp := Block57344.hpExp715879, ht := by decide },
  { original := ⟨57549, by norm_num⟩, p := 715889, hp := Block57344.hp715889, r := 26503, t := 712170, hrt := by decide, hc1 := Block57344.hc1715889, hpExp := Block57344.hpExp715889, ht := by decide },
  { original := ⟨57550, by norm_num⟩, p := 715889, hp := Block57344.hp715889, r := 159453, t := 479647, hrt := by decide, hc1 := Block57344.hc1715889, hpExp := Block57344.hpExp715889, ht := by decide },
  { original := ⟨57551, by norm_num⟩, p := 715889, hp := Block57344.hp715889, r := 473689, t := 239961, hrt := by decide, hc1 := Block57344.hc1715889, hpExp := Block57344.hpExp715889, ht := by decide },
  { original := ⟨57552, by norm_num⟩, p := 715903, hp := Block57344.hp715903, r := 166479, t := 475935, hrt := by decide, hc1 := Block57344.hc1715903, hpExp := Block57344.hpExp715903, ht := by decide },
  { original := ⟨57553, by norm_num⟩, p := 715903, hp := Block57344.hp715903, r := 400549, t := 207165, hrt := by decide, hc1 := Block57344.hc1715903, hpExp := Block57344.hpExp715903, ht := by decide },
  { original := ⟨57554, by norm_num⟩, p := 715903, hp := Block57344.hp715903, r := 443191, t := 32803, hrt := by decide, hc1 := Block57344.hc1715903, hpExp := Block57344.hpExp715903, ht := by decide },
  { original := ⟨57555, by norm_num⟩, p := 715909, hp := Block57344.hp715909, r := 116939, t := 12012, hrt := by decide, hc1 := Block57344.hc1715909, hpExp := Block57344.hpExp715909, ht := by decide },
  { original := ⟨57556, by norm_num⟩, p := 715909, hp := Block57344.hp715909, r := 128799, t := 214591, hrt := by decide, hc1 := Block57344.hc1715909, hpExp := Block57344.hpExp715909, ht := by decide },
  { original := ⟨57557, by norm_num⟩, p := 715909, hp := Block57344.hp715909, r := 518236, t := 489306, hrt := by decide, hc1 := Block57344.hc1715909, hpExp := Block57344.hpExp715909, ht := by decide },
  { original := ⟨57558, by norm_num⟩, p := 715919, hp := Block57344.hp715919, r := 60436, t := 585920, hrt := by decide, hc1 := Block57344.hc1715919, hpExp := Block57344.hpExp715919, ht := by decide },
  { original := ⟨57559, by norm_num⟩, p := 715919, hp := Block57344.hp715919, r := 83589, t := 665663, hrt := by decide, hc1 := Block57344.hc1715919, hpExp := Block57344.hpExp715919, ht := by decide },
  { original := ⟨57560, by norm_num⟩, p := 715919, hp := Block57344.hp715919, r := 273118, t := 180255, hrt := by decide, hc1 := Block57344.hc1715919, hpExp := Block57344.hpExp715919, ht := by decide },
  { original := ⟨57561, by norm_num⟩, p := 715927, hp := Block57344.hp715927, r := 41906, t := 466467, hrt := by decide, hc1 := Block57344.hc1715927, hpExp := Block57344.hpExp715927, ht := by decide },
  { original := ⟨57562, by norm_num⟩, p := 715927, hp := Block57344.hp715927, r := 136578, t := 117908, hrt := by decide, hc1 := Block57344.hc1715927, hpExp := Block57344.hpExp715927, ht := by decide },
  { original := ⟨57563, by norm_num⟩, p := 715927, hp := Block57344.hp715927, r := 201037, t := 131552, hrt := by decide, hc1 := Block57344.hc1715927, hpExp := Block57344.hpExp715927, ht := by decide },
  { original := ⟨57564, by norm_num⟩, p := 715943, hp := Block57344.hp715943, r := 365145, t := 595122, hrt := by decide, hc1 := Block57344.hc1715943, hpExp := Block57344.hpExp715943, ht := by decide },
  { original := ⟨57565, by norm_num⟩, p := 715961, hp := Block57344.hp715961, r := 132606, t := 262431, hrt := by decide, hc1 := Block57344.hc1715961, hpExp := Block57344.hpExp715961, ht := by decide },
  { original := ⟨57566, by norm_num⟩, p := 715961, hp := Block57344.hp715961, r := 158220, t := 158596, hrt := by decide, hc1 := Block57344.hc1715961, hpExp := Block57344.hpExp715961, ht := by decide },
  { original := ⟨57567, by norm_num⟩, p := 715961, hp := Block57344.hp715961, r := 395617, t := 294934, hrt := by decide, hc1 := Block57344.hc1715961, hpExp := Block57344.hpExp715961, ht := by decide },
  { original := ⟨57568, by norm_num⟩, p := 715963, hp := Block57344.hp715963, r := 394676, t := 478556, hrt := by decide, hc1 := Block57344.hc1715963, hpExp := Block57344.hpExp715963, ht := by decide },
  { original := ⟨57569, by norm_num⟩, p := 715969, hp := Block57344.hp715969, r := 387840, t := 24320, hrt := by decide, hc1 := Block57344.hc1715969, hpExp := Block57344.hpExp715969, ht := by decide },
  { original := ⟨57570, by norm_num⟩, p := 715991, hp := Block57344.hp715991, r := 291633, t := 504851, hrt := by decide, hc1 := Block57344.hc1715991, hpExp := Block57344.hpExp715991, ht := by decide },
  { original := ⟨57571, by norm_num⟩, p := 715991, hp := Block57344.hp715991, r := 428502, t := 438624, hrt := by decide, hc1 := Block57344.hc1715991, hpExp := Block57344.hpExp715991, ht := by decide },
  { original := ⟨57572, by norm_num⟩, p := 715991, hp := Block57344.hp715991, r := 491416, t := 488507, hrt := by decide, hc1 := Block57344.hc1715991, hpExp := Block57344.hpExp715991, ht := by decide },
  { original := ⟨57573, by norm_num⟩, p := 716033, hp := Block57344.hp716033, r := 429256, t := 456574, hrt := by decide, hc1 := Block57344.hc1716033, hpExp := Block57344.hpExp716033, ht := by decide },
  { original := ⟨57574, by norm_num⟩, p := 716063, hp := Block57344.hp716063, r := 287821, t := 684444, hrt := by decide, hc1 := Block57344.hc1716063, hpExp := Block57344.hpExp716063, ht := by decide },
  { original := ⟨57575, by norm_num⟩, p := 716087, hp := Block57344.hp716087, r := 19207, t := 392492, hrt := by decide, hc1 := Block57344.hc1716087, hpExp := Block57344.hpExp716087, ht := by decide },
  { original := ⟨57576, by norm_num⟩, p := 716087, hp := Block57344.hp716087, r := 420742, t := 574386, hrt := by decide, hc1 := Block57344.hc1716087, hpExp := Block57344.hpExp716087, ht := by decide },
  { original := ⟨57577, by norm_num⟩, p := 716087, hp := Block57344.hp716087, r := 555726, t := 465296, hrt := by decide, hc1 := Block57344.hc1716087, hpExp := Block57344.hpExp716087, ht := by decide },
  { original := ⟨57578, by norm_num⟩, p := 716117, hp := Block57344.hp716117, r := 321014, t := 431113, hrt := by decide, hc1 := Block57344.hc1716117, hpExp := Block57344.hpExp716117, ht := by decide },
  { original := ⟨57579, by norm_num⟩, p := 716123, hp := Block57344.hp716123, r := 237214, t := 307379, hrt := by decide, hc1 := Block57344.hc1716123, hpExp := Block57344.hpExp716123, ht := by decide },
  { original := ⟨57580, by norm_num⟩, p := 716123, hp := Block57344.hp716123, r := 241117, t := 320326, hrt := by decide, hc1 := Block57344.hc1716123, hpExp := Block57344.hpExp716123, ht := by decide },
  { original := ⟨57581, by norm_num⟩, p := 716123, hp := Block57344.hp716123, r := 678582, t := 88418, hrt := by decide, hc1 := Block57344.hc1716123, hpExp := Block57344.hpExp716123, ht := by decide },
  { original := ⟨57582, by norm_num⟩, p := 716137, hp := Block57344.hp716137, r := 185304, t := 11052, hrt := by decide, hc1 := Block57344.hc1716137, hpExp := Block57344.hpExp716137, ht := by decide },
  { original := ⟨57583, by norm_num⟩, p := 716171, hp := Block57344.hp716171, r := 46292, t := 71550, hrt := by decide, hc1 := Block57344.hc1716171, hpExp := Block57344.hpExp716171, ht := by decide },
  { original := ⟨57584, by norm_num⟩, p := 716173, hp := Block57344.hp716173, r := 570177, t := 422014, hrt := by decide, hc1 := Block57344.hc1716173, hpExp := Block57344.hpExp716173, ht := by decide },
  { original := ⟨57585, by norm_num⟩, p := 716257, hp := Block57344.hp716257, r := 476207, t := 664543, hrt := by decide, hc1 := Block57344.hc1716257, hpExp := Block57344.hpExp716257, ht := by decide },
  { original := ⟨57586, by norm_num⟩, p := 716257, hp := Block57344.hp716257, r := 511015, t := 215287, hrt := by decide, hc1 := Block57344.hc1716257, hpExp := Block57344.hpExp716257, ht := by decide },
  { original := ⟨57587, by norm_num⟩, p := 716257, hp := Block57344.hp716257, r := 603440, t := 552684, hrt := by decide, hc1 := Block57344.hc1716257, hpExp := Block57344.hpExp716257, ht := by decide },
  { original := ⟨57588, by norm_num⟩, p := 716291, hp := Block57344.hp716291, r := 15371, t := 198806, hrt := by decide, hc1 := Block57344.hc1716291, hpExp := Block57344.hpExp716291, ht := by decide },
  { original := ⟨57589, by norm_num⟩, p := 716291, hp := Block57344.hp716291, r := 177326, t := 493658, hrt := by decide, hc1 := Block57344.hc1716291, hpExp := Block57344.hpExp716291, ht := by decide },
  { original := ⟨57590, by norm_num⟩, p := 716291, hp := Block57344.hp716291, r := 643312, t := 23827, hrt := by decide, hc1 := Block57344.hc1716291, hpExp := Block57344.hpExp716291, ht := by decide },
  { original := ⟨57591, by norm_num⟩, p := 716299, hp := Block57344.hp716299, r := 64128, t := 264948, hrt := by decide, hc1 := Block57344.hc1716299, hpExp := Block57344.hpExp716299, ht := by decide },
  { original := ⟨57592, by norm_num⟩, p := 716299, hp := Block57344.hp716299, r := 602201, t := 681057, hrt := by decide, hc1 := Block57344.hc1716299, hpExp := Block57344.hpExp716299, ht := by decide },
  { original := ⟨57593, by norm_num⟩, p := 716299, hp := Block57344.hp716299, r := 655103, t := 486593, hrt := by decide, hc1 := Block57344.hc1716299, hpExp := Block57344.hpExp716299, ht := by decide },
  { original := ⟨57594, by norm_num⟩, p := 716321, hp := Block57344.hp716321, r := 712184, t := 70728, hrt := by decide, hc1 := Block57344.hc1716321, hpExp := Block57344.hpExp716321, ht := by decide },
  { original := ⟨57595, by norm_num⟩, p := 716383, hp := Block57344.hp716383, r := 715396, t := 287110, hrt := by decide, hc1 := Block57344.hc1716383, hpExp := Block57344.hpExp716383, ht := by decide },
  { original := ⟨57596, by norm_num⟩, p := 716399, hp := Block57344.hp716399, r := 120367, t := 150705, hrt := by decide, hc1 := Block57344.hc1716399, hpExp := Block57344.hpExp716399, ht := by decide },
  { original := ⟨57597, by norm_num⟩, p := 716399, hp := Block57344.hp716399, r := 162142, t := 197449, hrt := by decide, hc1 := Block57344.hc1716399, hpExp := Block57344.hpExp716399, ht := by decide },
  { original := ⟨57598, by norm_num⟩, p := 716399, hp := Block57344.hp716399, r := 507951, t := 368245, hrt := by decide, hc1 := Block57344.hc1716399, hpExp := Block57344.hpExp716399, ht := by decide },
  { original := ⟨57599, by norm_num⟩, p := 716413, hp := Block57344.hp716413, r := 353398, t := 637890, hrt := by decide, hc1 := Block57344.hc1716413, hpExp := Block57344.hpExp716413, ht := by decide },
  { original := ⟨57600, by norm_num⟩, p := 716413, hp := Block57344.hp716413, r := 491219, t := 305421, hrt := by decide, hc1 := Block57344.hc1716413, hpExp := Block57344.hpExp716413, ht := by decide },
  { original := ⟨57601, by norm_num⟩, p := 716413, hp := Block57344.hp716413, r := 503880, t := 489515, hrt := by decide, hc1 := Block57344.hc1716413, hpExp := Block57344.hpExp716413, ht := by decide },
  { original := ⟨57602, by norm_num⟩, p := 716447, hp := Block57344.hp716447, r := 618932, t := 27419, hrt := by decide, hc1 := Block57344.hc1716447, hpExp := Block57344.hpExp716447, ht := by decide },
  { original := ⟨57603, by norm_num⟩, p := 716449, hp := Block57344.hp716449, r := 623111, t := 465346, hrt := by decide, hc1 := Block57344.hc1716449, hpExp := Block57344.hpExp716449, ht := by decide },
  { original := ⟨57604, by norm_num⟩, p := 716479, hp := Block57344.hp716479, r := 579790, t := 8608, hrt := by decide, hc1 := Block57344.hc1716479, hpExp := Block57344.hpExp716479, ht := by decide },
  { original := ⟨57605, by norm_num⟩, p := 716483, hp := Block57344.hp716483, r := 206526, t := 628759, hrt := by decide, hc1 := Block57344.hc1716483, hpExp := Block57344.hpExp716483, ht := by decide },
  { original := ⟨57606, by norm_num⟩, p := 716491, hp := Block57344.hp716491, r := 283681, t := 467390, hrt := by decide, hc1 := Block57344.hc1716491, hpExp := Block57344.hpExp716491, ht := by decide },
  { original := ⟨57607, by norm_num⟩, p := 716531, hp := Block57344.hp716531, r := 662368, t := 10018, hrt := by decide, hc1 := Block57344.hc1716531, hpExp := Block57344.hpExp716531, ht := by decide },
  { original := ⟨57608, by norm_num⟩, p := 716543, hp := Block57344.hp716543, r := 366586, t := 48597, hrt := by decide, hc1 := Block57344.hc1716543, hpExp := Block57344.hpExp716543, ht := by decide },
  { original := ⟨57609, by norm_num⟩, p := 716591, hp := Block57344.hp716591, r := 690543, t := 261289, hrt := by decide, hc1 := Block57344.hc1716591, hpExp := Block57344.hpExp716591, ht := by decide },
  { original := ⟨57610, by norm_num⟩, p := 716621, hp := Block57344.hp716621, r := 684671, t := 119448, hrt := by decide, hc1 := Block57344.hc1716621, hpExp := Block57344.hpExp716621, ht := by decide },
  { original := ⟨57611, by norm_num⟩, p := 716629, hp := Block57344.hp716629, r := 547677, t := 114778, hrt := by decide, hc1 := Block57344.hc1716629, hpExp := Block57344.hpExp716629, ht := by decide },
  { original := ⟨57612, by norm_num⟩, p := 716633, hp := Block57344.hp716633, r := 527011, t := 189955, hrt := by decide, hc1 := Block57344.hc1716633, hpExp := Block57344.hpExp716633, ht := by decide },
  { original := ⟨57613, by norm_num⟩, p := 716659, hp := Block57344.hp716659, r := 534848, t := 151757, hrt := by decide, hc1 := Block57344.hc1716659, hpExp := Block57344.hpExp716659, ht := by decide },
  { original := ⟨57614, by norm_num⟩, p := 716663, hp := Block57344.hp716663, r := 690165, t := 451039, hrt := by decide, hc1 := Block57344.hc1716663, hpExp := Block57344.hpExp716663, ht := by decide },
  { original := ⟨57615, by norm_num⟩, p := 716687, hp := Block57344.hp716687, r := 392245, t := 331658, hrt := by decide, hc1 := Block57344.hc1716687, hpExp := Block57344.hpExp716687, ht := by decide },
  { original := ⟨57616, by norm_num⟩, p := 716693, hp := Block57344.hp716693, r := 33942, t := 306023, hrt := by decide, hc1 := Block57344.hc1716693, hpExp := Block57344.hpExp716693, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime57344 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert57344 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert57344_original : CertSeq 57344 cert57344 := by intro i; fin_cases i <;> rfl

theorem cert57344_rawRoot (i : Fin 256) : rawEval (cert57344 i).p (cert57344 i).r = 0 := by
  exact cert_rawRoot (cert57344 i)

@[simp] theorem prime57344_absNorm (i : Fin 256) :
    (prime57344 i).asIdeal.absNorm = (cert57344 i).p := by
  simp [prime57344]

@[simp] theorem prime57344_inertiaDeg (i : Fin 256) :
    (prime57344 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime57344]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert57344_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert57344_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime57344_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime57344_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
