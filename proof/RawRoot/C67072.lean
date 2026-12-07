import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block67072
theorem hp844757 : Nat.Prime 844757 := by norm_num
theorem hc1844757 : (K28Cubic.c1 : ZMod 844757) ≠ 0 := by decide
theorem hpExp844757 : ¬ 844757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844763 : Nat.Prime 844763 := by norm_num
theorem hc1844763 : (K28Cubic.c1 : ZMod 844763) ≠ 0 := by decide
theorem hpExp844763 : ¬ 844763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844771 : Nat.Prime 844771 := by norm_num
theorem hc1844771 : (K28Cubic.c1 : ZMod 844771) ≠ 0 := by decide
theorem hpExp844771 : ¬ 844771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844777 : Nat.Prime 844777 := by norm_num
theorem hc1844777 : (K28Cubic.c1 : ZMod 844777) ≠ 0 := by decide
theorem hpExp844777 : ¬ 844777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844847 : Nat.Prime 844847 := by norm_num
theorem hc1844847 : (K28Cubic.c1 : ZMod 844847) ≠ 0 := by decide
theorem hpExp844847 : ¬ 844847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844861 : Nat.Prime 844861 := by norm_num
theorem hc1844861 : (K28Cubic.c1 : ZMod 844861) ≠ 0 := by decide
theorem hpExp844861 : ¬ 844861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844897 : Nat.Prime 844897 := by norm_num
theorem hc1844897 : (K28Cubic.c1 : ZMod 844897) ≠ 0 := by decide
theorem hpExp844897 : ¬ 844897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844903 : Nat.Prime 844903 := by norm_num
theorem hc1844903 : (K28Cubic.c1 : ZMod 844903) ≠ 0 := by decide
theorem hpExp844903 : ¬ 844903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844927 : Nat.Prime 844927 := by norm_num
theorem hc1844927 : (K28Cubic.c1 : ZMod 844927) ≠ 0 := by decide
theorem hpExp844927 : ¬ 844927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844957 : Nat.Prime 844957 := by norm_num
theorem hc1844957 : (K28Cubic.c1 : ZMod 844957) ≠ 0 := by decide
theorem hpExp844957 : ¬ 844957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp844999 : Nat.Prime 844999 := by norm_num
theorem hc1844999 : (K28Cubic.c1 : ZMod 844999) ≠ 0 := by decide
theorem hpExp844999 : ¬ 844999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 844999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845021 : Nat.Prime 845021 := by norm_num
theorem hc1845021 : (K28Cubic.c1 : ZMod 845021) ≠ 0 := by decide
theorem hpExp845021 : ¬ 845021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845027 : Nat.Prime 845027 := by norm_num
theorem hc1845027 : (K28Cubic.c1 : ZMod 845027) ≠ 0 := by decide
theorem hpExp845027 : ¬ 845027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845069 : Nat.Prime 845069 := by norm_num
theorem hc1845069 : (K28Cubic.c1 : ZMod 845069) ≠ 0 := by decide
theorem hpExp845069 : ¬ 845069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845083 : Nat.Prime 845083 := by norm_num
theorem hc1845083 : (K28Cubic.c1 : ZMod 845083) ≠ 0 := by decide
theorem hpExp845083 : ¬ 845083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845099 : Nat.Prime 845099 := by norm_num
theorem hc1845099 : (K28Cubic.c1 : ZMod 845099) ≠ 0 := by decide
theorem hpExp845099 : ¬ 845099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845111 : Nat.Prime 845111 := by norm_num
theorem hc1845111 : (K28Cubic.c1 : ZMod 845111) ≠ 0 := by decide
theorem hpExp845111 : ¬ 845111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845129 : Nat.Prime 845129 := by norm_num
theorem hc1845129 : (K28Cubic.c1 : ZMod 845129) ≠ 0 := by decide
theorem hpExp845129 : ¬ 845129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845137 : Nat.Prime 845137 := by norm_num
theorem hc1845137 : (K28Cubic.c1 : ZMod 845137) ≠ 0 := by decide
theorem hpExp845137 : ¬ 845137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845167 : Nat.Prime 845167 := by norm_num
theorem hc1845167 : (K28Cubic.c1 : ZMod 845167) ≠ 0 := by decide
theorem hpExp845167 : ¬ 845167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845179 : Nat.Prime 845179 := by norm_num
theorem hc1845179 : (K28Cubic.c1 : ZMod 845179) ≠ 0 := by decide
theorem hpExp845179 : ¬ 845179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845183 : Nat.Prime 845183 := by norm_num
theorem hc1845183 : (K28Cubic.c1 : ZMod 845183) ≠ 0 := by decide
theorem hpExp845183 : ¬ 845183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845197 : Nat.Prime 845197 := by norm_num
theorem hc1845197 : (K28Cubic.c1 : ZMod 845197) ≠ 0 := by decide
theorem hpExp845197 : ¬ 845197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845209 : Nat.Prime 845209 := by norm_num
theorem hc1845209 : (K28Cubic.c1 : ZMod 845209) ≠ 0 := by decide
theorem hpExp845209 : ¬ 845209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845219 : Nat.Prime 845219 := by norm_num
theorem hc1845219 : (K28Cubic.c1 : ZMod 845219) ≠ 0 := by decide
theorem hpExp845219 : ¬ 845219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845231 : Nat.Prime 845231 := by norm_num
theorem hc1845231 : (K28Cubic.c1 : ZMod 845231) ≠ 0 := by decide
theorem hpExp845231 : ¬ 845231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845303 : Nat.Prime 845303 := by norm_num
theorem hc1845303 : (K28Cubic.c1 : ZMod 845303) ≠ 0 := by decide
theorem hpExp845303 : ¬ 845303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845333 : Nat.Prime 845333 := by norm_num
theorem hc1845333 : (K28Cubic.c1 : ZMod 845333) ≠ 0 := by decide
theorem hpExp845333 : ¬ 845333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845357 : Nat.Prime 845357 := by norm_num
theorem hc1845357 : (K28Cubic.c1 : ZMod 845357) ≠ 0 := by decide
theorem hpExp845357 : ¬ 845357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845363 : Nat.Prime 845363 := by norm_num
theorem hc1845363 : (K28Cubic.c1 : ZMod 845363) ≠ 0 := by decide
theorem hpExp845363 : ¬ 845363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845387 : Nat.Prime 845387 := by norm_num
theorem hc1845387 : (K28Cubic.c1 : ZMod 845387) ≠ 0 := by decide
theorem hpExp845387 : ¬ 845387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845431 : Nat.Prime 845431 := by norm_num
theorem hc1845431 : (K28Cubic.c1 : ZMod 845431) ≠ 0 := by decide
theorem hpExp845431 : ¬ 845431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845441 : Nat.Prime 845441 := by norm_num
theorem hc1845441 : (K28Cubic.c1 : ZMod 845441) ≠ 0 := by decide
theorem hpExp845441 : ¬ 845441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845447 : Nat.Prime 845447 := by norm_num
theorem hc1845447 : (K28Cubic.c1 : ZMod 845447) ≠ 0 := by decide
theorem hpExp845447 : ¬ 845447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845459 : Nat.Prime 845459 := by norm_num
theorem hc1845459 : (K28Cubic.c1 : ZMod 845459) ≠ 0 := by decide
theorem hpExp845459 : ¬ 845459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845489 : Nat.Prime 845489 := by norm_num
theorem hc1845489 : (K28Cubic.c1 : ZMod 845489) ≠ 0 := by decide
theorem hpExp845489 : ¬ 845489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845491 : Nat.Prime 845491 := by norm_num
theorem hc1845491 : (K28Cubic.c1 : ZMod 845491) ≠ 0 := by decide
theorem hpExp845491 : ¬ 845491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845531 : Nat.Prime 845531 := by norm_num
theorem hc1845531 : (K28Cubic.c1 : ZMod 845531) ≠ 0 := by decide
theorem hpExp845531 : ¬ 845531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845567 : Nat.Prime 845567 := by norm_num
theorem hc1845567 : (K28Cubic.c1 : ZMod 845567) ≠ 0 := by decide
theorem hpExp845567 : ¬ 845567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845599 : Nat.Prime 845599 := by norm_num
theorem hc1845599 : (K28Cubic.c1 : ZMod 845599) ≠ 0 := by decide
theorem hpExp845599 : ¬ 845599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845653 : Nat.Prime 845653 := by norm_num
theorem hc1845653 : (K28Cubic.c1 : ZMod 845653) ≠ 0 := by decide
theorem hpExp845653 : ¬ 845653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845717 : Nat.Prime 845717 := by norm_num
theorem hc1845717 : (K28Cubic.c1 : ZMod 845717) ≠ 0 := by decide
theorem hpExp845717 : ¬ 845717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845729 : Nat.Prime 845729 := by norm_num
theorem hc1845729 : (K28Cubic.c1 : ZMod 845729) ≠ 0 := by decide
theorem hpExp845729 : ¬ 845729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845749 : Nat.Prime 845749 := by norm_num
theorem hc1845749 : (K28Cubic.c1 : ZMod 845749) ≠ 0 := by decide
theorem hpExp845749 : ¬ 845749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845771 : Nat.Prime 845771 := by norm_num
theorem hc1845771 : (K28Cubic.c1 : ZMod 845771) ≠ 0 := by decide
theorem hpExp845771 : ¬ 845771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845777 : Nat.Prime 845777 := by norm_num
theorem hc1845777 : (K28Cubic.c1 : ZMod 845777) ≠ 0 := by decide
theorem hpExp845777 : ¬ 845777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845809 : Nat.Prime 845809 := by norm_num
theorem hc1845809 : (K28Cubic.c1 : ZMod 845809) ≠ 0 := by decide
theorem hpExp845809 : ¬ 845809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845849 : Nat.Prime 845849 := by norm_num
theorem hc1845849 : (K28Cubic.c1 : ZMod 845849) ≠ 0 := by decide
theorem hpExp845849 : ¬ 845849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845863 : Nat.Prime 845863 := by norm_num
theorem hc1845863 : (K28Cubic.c1 : ZMod 845863) ≠ 0 := by decide
theorem hpExp845863 : ¬ 845863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845881 : Nat.Prime 845881 := by norm_num
theorem hc1845881 : (K28Cubic.c1 : ZMod 845881) ≠ 0 := by decide
theorem hpExp845881 : ¬ 845881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845893 : Nat.Prime 845893 := by norm_num
theorem hc1845893 : (K28Cubic.c1 : ZMod 845893) ≠ 0 := by decide
theorem hpExp845893 : ¬ 845893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845909 : Nat.Prime 845909 := by norm_num
theorem hc1845909 : (K28Cubic.c1 : ZMod 845909) ≠ 0 := by decide
theorem hpExp845909 : ¬ 845909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845927 : Nat.Prime 845927 := by norm_num
theorem hc1845927 : (K28Cubic.c1 : ZMod 845927) ≠ 0 := by decide
theorem hpExp845927 : ¬ 845927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845941 : Nat.Prime 845941 := by norm_num
theorem hc1845941 : (K28Cubic.c1 : ZMod 845941) ≠ 0 := by decide
theorem hpExp845941 : ¬ 845941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845951 : Nat.Prime 845951 := by norm_num
theorem hc1845951 : (K28Cubic.c1 : ZMod 845951) ≠ 0 := by decide
theorem hpExp845951 : ¬ 845951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845983 : Nat.Prime 845983 := by norm_num
theorem hc1845983 : (K28Cubic.c1 : ZMod 845983) ≠ 0 := by decide
theorem hpExp845983 : ¬ 845983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845987 : Nat.Prime 845987 := by norm_num
theorem hc1845987 : (K28Cubic.c1 : ZMod 845987) ≠ 0 := by decide
theorem hpExp845987 : ¬ 845987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp845989 : Nat.Prime 845989 := by norm_num
theorem hc1845989 : (K28Cubic.c1 : ZMod 845989) ≠ 0 := by decide
theorem hpExp845989 : ¬ 845989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 845989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846037 : Nat.Prime 846037 := by norm_num
theorem hc1846037 : (K28Cubic.c1 : ZMod 846037) ≠ 0 := by decide
theorem hpExp846037 : ¬ 846037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846059 : Nat.Prime 846059 := by norm_num
theorem hc1846059 : (K28Cubic.c1 : ZMod 846059) ≠ 0 := by decide
theorem hpExp846059 : ¬ 846059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846061 : Nat.Prime 846061 := by norm_num
theorem hc1846061 : (K28Cubic.c1 : ZMod 846061) ≠ 0 := by decide
theorem hpExp846061 : ¬ 846061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846067 : Nat.Prime 846067 := by norm_num
theorem hc1846067 : (K28Cubic.c1 : ZMod 846067) ≠ 0 := by decide
theorem hpExp846067 : ¬ 846067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846113 : Nat.Prime 846113 := by norm_num
theorem hc1846113 : (K28Cubic.c1 : ZMod 846113) ≠ 0 := by decide
theorem hpExp846113 : ¬ 846113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846137 : Nat.Prime 846137 := by norm_num
theorem hc1846137 : (K28Cubic.c1 : ZMod 846137) ≠ 0 := by decide
theorem hpExp846137 : ¬ 846137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846161 : Nat.Prime 846161 := by norm_num
theorem hc1846161 : (K28Cubic.c1 : ZMod 846161) ≠ 0 := by decide
theorem hpExp846161 : ¬ 846161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846179 : Nat.Prime 846179 := by norm_num
theorem hc1846179 : (K28Cubic.c1 : ZMod 846179) ≠ 0 := by decide
theorem hpExp846179 : ¬ 846179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846187 : Nat.Prime 846187 := by norm_num
theorem hc1846187 : (K28Cubic.c1 : ZMod 846187) ≠ 0 := by decide
theorem hpExp846187 : ¬ 846187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846217 : Nat.Prime 846217 := by norm_num
theorem hc1846217 : (K28Cubic.c1 : ZMod 846217) ≠ 0 := by decide
theorem hpExp846217 : ¬ 846217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846233 : Nat.Prime 846233 := by norm_num
theorem hc1846233 : (K28Cubic.c1 : ZMod 846233) ≠ 0 := by decide
theorem hpExp846233 : ¬ 846233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846247 : Nat.Prime 846247 := by norm_num
theorem hc1846247 : (K28Cubic.c1 : ZMod 846247) ≠ 0 := by decide
theorem hpExp846247 : ¬ 846247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846259 : Nat.Prime 846259 := by norm_num
theorem hc1846259 : (K28Cubic.c1 : ZMod 846259) ≠ 0 := by decide
theorem hpExp846259 : ¬ 846259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846271 : Nat.Prime 846271 := by norm_num
theorem hc1846271 : (K28Cubic.c1 : ZMod 846271) ≠ 0 := by decide
theorem hpExp846271 : ¬ 846271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846323 : Nat.Prime 846323 := by norm_num
theorem hc1846323 : (K28Cubic.c1 : ZMod 846323) ≠ 0 := by decide
theorem hpExp846323 : ¬ 846323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846341 : Nat.Prime 846341 := by norm_num
theorem hc1846341 : (K28Cubic.c1 : ZMod 846341) ≠ 0 := by decide
theorem hpExp846341 : ¬ 846341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846353 : Nat.Prime 846353 := by norm_num
theorem hc1846353 : (K28Cubic.c1 : ZMod 846353) ≠ 0 := by decide
theorem hpExp846353 : ¬ 846353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846361 : Nat.Prime 846361 := by norm_num
theorem hc1846361 : (K28Cubic.c1 : ZMod 846361) ≠ 0 := by decide
theorem hpExp846361 : ¬ 846361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846401 : Nat.Prime 846401 := by norm_num
theorem hc1846401 : (K28Cubic.c1 : ZMod 846401) ≠ 0 := by decide
theorem hpExp846401 : ¬ 846401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846403 : Nat.Prime 846403 := by norm_num
theorem hc1846403 : (K28Cubic.c1 : ZMod 846403) ≠ 0 := by decide
theorem hpExp846403 : ¬ 846403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846407 : Nat.Prime 846407 := by norm_num
theorem hc1846407 : (K28Cubic.c1 : ZMod 846407) ≠ 0 := by decide
theorem hpExp846407 : ¬ 846407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846427 : Nat.Prime 846427 := by norm_num
theorem hc1846427 : (K28Cubic.c1 : ZMod 846427) ≠ 0 := by decide
theorem hpExp846427 : ¬ 846427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846437 : Nat.Prime 846437 := by norm_num
theorem hc1846437 : (K28Cubic.c1 : ZMod 846437) ≠ 0 := by decide
theorem hpExp846437 : ¬ 846437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846457 : Nat.Prime 846457 := by norm_num
theorem hc1846457 : (K28Cubic.c1 : ZMod 846457) ≠ 0 := by decide
theorem hpExp846457 : ¬ 846457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846487 : Nat.Prime 846487 := by norm_num
theorem hc1846487 : (K28Cubic.c1 : ZMod 846487) ≠ 0 := by decide
theorem hpExp846487 : ¬ 846487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846499 : Nat.Prime 846499 := by norm_num
theorem hc1846499 : (K28Cubic.c1 : ZMod 846499) ≠ 0 := by decide
theorem hpExp846499 : ¬ 846499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846529 : Nat.Prime 846529 := by norm_num
theorem hc1846529 : (K28Cubic.c1 : ZMod 846529) ≠ 0 := by decide
theorem hpExp846529 : ¬ 846529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846563 : Nat.Prime 846563 := by norm_num
theorem hc1846563 : (K28Cubic.c1 : ZMod 846563) ≠ 0 := by decide
theorem hpExp846563 : ¬ 846563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846577 : Nat.Prime 846577 := by norm_num
theorem hc1846577 : (K28Cubic.c1 : ZMod 846577) ≠ 0 := by decide
theorem hpExp846577 : ¬ 846577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846647 : Nat.Prime 846647 := by norm_num
theorem hc1846647 : (K28Cubic.c1 : ZMod 846647) ≠ 0 := by decide
theorem hpExp846647 : ¬ 846647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846661 : Nat.Prime 846661 := by norm_num
theorem hc1846661 : (K28Cubic.c1 : ZMod 846661) ≠ 0 := by decide
theorem hpExp846661 : ¬ 846661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846667 : Nat.Prime 846667 := by norm_num
theorem hc1846667 : (K28Cubic.c1 : ZMod 846667) ≠ 0 := by decide
theorem hpExp846667 : ¬ 846667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846673 : Nat.Prime 846673 := by norm_num
theorem hc1846673 : (K28Cubic.c1 : ZMod 846673) ≠ 0 := by decide
theorem hpExp846673 : ¬ 846673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846689 : Nat.Prime 846689 := by norm_num
theorem hc1846689 : (K28Cubic.c1 : ZMod 846689) ≠ 0 := by decide
theorem hpExp846689 : ¬ 846689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846721 : Nat.Prime 846721 := by norm_num
theorem hc1846721 : (K28Cubic.c1 : ZMod 846721) ≠ 0 := by decide
theorem hpExp846721 : ¬ 846721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846823 : Nat.Prime 846823 := by norm_num
theorem hc1846823 : (K28Cubic.c1 : ZMod 846823) ≠ 0 := by decide
theorem hpExp846823 : ¬ 846823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846841 : Nat.Prime 846841 := by norm_num
theorem hc1846841 : (K28Cubic.c1 : ZMod 846841) ≠ 0 := by decide
theorem hpExp846841 : ¬ 846841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846851 : Nat.Prime 846851 := by norm_num
theorem hc1846851 : (K28Cubic.c1 : ZMod 846851) ≠ 0 := by decide
theorem hpExp846851 : ¬ 846851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846869 : Nat.Prime 846869 := by norm_num
theorem hc1846869 : (K28Cubic.c1 : ZMod 846869) ≠ 0 := by decide
theorem hpExp846869 : ¬ 846869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846871 : Nat.Prime 846871 := by norm_num
theorem hc1846871 : (K28Cubic.c1 : ZMod 846871) ≠ 0 := by decide
theorem hpExp846871 : ¬ 846871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846877 : Nat.Prime 846877 := by norm_num
theorem hc1846877 : (K28Cubic.c1 : ZMod 846877) ≠ 0 := by decide
theorem hpExp846877 : ¬ 846877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846913 : Nat.Prime 846913 := by norm_num
theorem hc1846913 : (K28Cubic.c1 : ZMod 846913) ≠ 0 := by decide
theorem hpExp846913 : ¬ 846913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846931 : Nat.Prime 846931 := by norm_num
theorem hc1846931 : (K28Cubic.c1 : ZMod 846931) ≠ 0 := by decide
theorem hpExp846931 : ¬ 846931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846943 : Nat.Prime 846943 := by norm_num
theorem hc1846943 : (K28Cubic.c1 : ZMod 846943) ≠ 0 := by decide
theorem hpExp846943 : ¬ 846943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846953 : Nat.Prime 846953 := by norm_num
theorem hc1846953 : (K28Cubic.c1 : ZMod 846953) ≠ 0 := by decide
theorem hpExp846953 : ¬ 846953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846961 : Nat.Prime 846961 := by norm_num
theorem hc1846961 : (K28Cubic.c1 : ZMod 846961) ≠ 0 := by decide
theorem hpExp846961 : ¬ 846961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846973 : Nat.Prime 846973 := by norm_num
theorem hc1846973 : (K28Cubic.c1 : ZMod 846973) ≠ 0 := by decide
theorem hpExp846973 : ¬ 846973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp846977 : Nat.Prime 846977 := by norm_num
theorem hc1846977 : (K28Cubic.c1 : ZMod 846977) ≠ 0 := by decide
theorem hpExp846977 : ¬ 846977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 846977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847009 : Nat.Prime 847009 := by norm_num
theorem hc1847009 : (K28Cubic.c1 : ZMod 847009) ≠ 0 := by decide
theorem hpExp847009 : ¬ 847009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847031 : Nat.Prime 847031 := by norm_num
theorem hc1847031 : (K28Cubic.c1 : ZMod 847031) ≠ 0 := by decide
theorem hpExp847031 : ¬ 847031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847037 : Nat.Prime 847037 := by norm_num
theorem hc1847037 : (K28Cubic.c1 : ZMod 847037) ≠ 0 := by decide
theorem hpExp847037 : ¬ 847037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847043 : Nat.Prime 847043 := by norm_num
theorem hc1847043 : (K28Cubic.c1 : ZMod 847043) ≠ 0 := by decide
theorem hpExp847043 : ¬ 847043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847051 : Nat.Prime 847051 := by norm_num
theorem hc1847051 : (K28Cubic.c1 : ZMod 847051) ≠ 0 := by decide
theorem hpExp847051 : ¬ 847051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847073 : Nat.Prime 847073 := by norm_num
theorem hc1847073 : (K28Cubic.c1 : ZMod 847073) ≠ 0 := by decide
theorem hpExp847073 : ¬ 847073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847103 : Nat.Prime 847103 := by norm_num
theorem hc1847103 : (K28Cubic.c1 : ZMod 847103) ≠ 0 := by decide
theorem hpExp847103 : ¬ 847103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847129 : Nat.Prime 847129 := by norm_num
theorem hc1847129 : (K28Cubic.c1 : ZMod 847129) ≠ 0 := by decide
theorem hpExp847129 : ¬ 847129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847139 : Nat.Prime 847139 := by norm_num
theorem hc1847139 : (K28Cubic.c1 : ZMod 847139) ≠ 0 := by decide
theorem hpExp847139 : ¬ 847139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847151 : Nat.Prime 847151 := by norm_num
theorem hc1847151 : (K28Cubic.c1 : ZMod 847151) ≠ 0 := by decide
theorem hpExp847151 : ¬ 847151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847193 : Nat.Prime 847193 := by norm_num
theorem hc1847193 : (K28Cubic.c1 : ZMod 847193) ≠ 0 := by decide
theorem hpExp847193 : ¬ 847193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847201 : Nat.Prime 847201 := by norm_num
theorem hc1847201 : (K28Cubic.c1 : ZMod 847201) ≠ 0 := by decide
theorem hpExp847201 : ¬ 847201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847219 : Nat.Prime 847219 := by norm_num
theorem hc1847219 : (K28Cubic.c1 : ZMod 847219) ≠ 0 := by decide
theorem hpExp847219 : ¬ 847219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847237 : Nat.Prime 847237 := by norm_num
theorem hc1847237 : (K28Cubic.c1 : ZMod 847237) ≠ 0 := by decide
theorem hpExp847237 : ¬ 847237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847247 : Nat.Prime 847247 := by norm_num
theorem hc1847247 : (K28Cubic.c1 : ZMod 847247) ≠ 0 := by decide
theorem hpExp847247 : ¬ 847247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847271 : Nat.Prime 847271 := by norm_num
theorem hc1847271 : (K28Cubic.c1 : ZMod 847271) ≠ 0 := by decide
theorem hpExp847271 : ¬ 847271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847277 : Nat.Prime 847277 := by norm_num
theorem hc1847277 : (K28Cubic.c1 : ZMod 847277) ≠ 0 := by decide
theorem hpExp847277 : ¬ 847277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847279 : Nat.Prime 847279 := by norm_num
theorem hc1847279 : (K28Cubic.c1 : ZMod 847279) ≠ 0 := by decide
theorem hpExp847279 : ¬ 847279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847283 : Nat.Prime 847283 := by norm_num
theorem hc1847283 : (K28Cubic.c1 : ZMod 847283) ≠ 0 := by decide
theorem hpExp847283 : ¬ 847283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847309 : Nat.Prime 847309 := by norm_num
theorem hc1847309 : (K28Cubic.c1 : ZMod 847309) ≠ 0 := by decide
theorem hpExp847309 : ¬ 847309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847321 : Nat.Prime 847321 := by norm_num
theorem hc1847321 : (K28Cubic.c1 : ZMod 847321) ≠ 0 := by decide
theorem hpExp847321 : ¬ 847321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847339 : Nat.Prime 847339 := by norm_num
theorem hc1847339 : (K28Cubic.c1 : ZMod 847339) ≠ 0 := by decide
theorem hpExp847339 : ¬ 847339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847367 : Nat.Prime 847367 := by norm_num
theorem hc1847367 : (K28Cubic.c1 : ZMod 847367) ≠ 0 := by decide
theorem hpExp847367 : ¬ 847367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847393 : Nat.Prime 847393 := by norm_num
theorem hc1847393 : (K28Cubic.c1 : ZMod 847393) ≠ 0 := by decide
theorem hpExp847393 : ¬ 847393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847423 : Nat.Prime 847423 := by norm_num
theorem hc1847423 : (K28Cubic.c1 : ZMod 847423) ≠ 0 := by decide
theorem hpExp847423 : ¬ 847423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847493 : Nat.Prime 847493 := by norm_num
theorem hc1847493 : (K28Cubic.c1 : ZMod 847493) ≠ 0 := by decide
theorem hpExp847493 : ¬ 847493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847499 : Nat.Prime 847499 := by norm_num
theorem hc1847499 : (K28Cubic.c1 : ZMod 847499) ≠ 0 := by decide
theorem hpExp847499 : ¬ 847499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847507 : Nat.Prime 847507 := by norm_num
theorem hc1847507 : (K28Cubic.c1 : ZMod 847507) ≠ 0 := by decide
theorem hpExp847507 : ¬ 847507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847519 : Nat.Prime 847519 := by norm_num
theorem hc1847519 : (K28Cubic.c1 : ZMod 847519) ≠ 0 := by decide
theorem hpExp847519 : ¬ 847519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847537 : Nat.Prime 847537 := by norm_num
theorem hc1847537 : (K28Cubic.c1 : ZMod 847537) ≠ 0 := by decide
theorem hpExp847537 : ¬ 847537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847577 : Nat.Prime 847577 := by norm_num
theorem hc1847577 : (K28Cubic.c1 : ZMod 847577) ≠ 0 := by decide
theorem hpExp847577 : ¬ 847577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847601 : Nat.Prime 847601 := by norm_num
theorem hc1847601 : (K28Cubic.c1 : ZMod 847601) ≠ 0 := by decide
theorem hpExp847601 : ¬ 847601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847621 : Nat.Prime 847621 := by norm_num
theorem hc1847621 : (K28Cubic.c1 : ZMod 847621) ≠ 0 := by decide
theorem hpExp847621 : ¬ 847621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847657 : Nat.Prime 847657 := by norm_num
theorem hc1847657 : (K28Cubic.c1 : ZMod 847657) ≠ 0 := by decide
theorem hpExp847657 : ¬ 847657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847663 : Nat.Prime 847663 := by norm_num
theorem hc1847663 : (K28Cubic.c1 : ZMod 847663) ≠ 0 := by decide
theorem hpExp847663 : ¬ 847663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847673 : Nat.Prime 847673 := by norm_num
theorem hc1847673 : (K28Cubic.c1 : ZMod 847673) ≠ 0 := by decide
theorem hpExp847673 : ¬ 847673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847687 : Nat.Prime 847687 := by norm_num
theorem hc1847687 : (K28Cubic.c1 : ZMod 847687) ≠ 0 := by decide
theorem hpExp847687 : ¬ 847687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847727 : Nat.Prime 847727 := by norm_num
theorem hc1847727 : (K28Cubic.c1 : ZMod 847727) ≠ 0 := by decide
theorem hpExp847727 : ¬ 847727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847741 : Nat.Prime 847741 := by norm_num
theorem hc1847741 : (K28Cubic.c1 : ZMod 847741) ≠ 0 := by decide
theorem hpExp847741 : ¬ 847741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847787 : Nat.Prime 847787 := by norm_num
theorem hc1847787 : (K28Cubic.c1 : ZMod 847787) ≠ 0 := by decide
theorem hpExp847787 : ¬ 847787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847813 : Nat.Prime 847813 := by norm_num
theorem hc1847813 : (K28Cubic.c1 : ZMod 847813) ≠ 0 := by decide
theorem hpExp847813 : ¬ 847813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847817 : Nat.Prime 847817 := by norm_num
theorem hc1847817 : (K28Cubic.c1 : ZMod 847817) ≠ 0 := by decide
theorem hpExp847817 : ¬ 847817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847853 : Nat.Prime 847853 := by norm_num
theorem hc1847853 : (K28Cubic.c1 : ZMod 847853) ≠ 0 := by decide
theorem hpExp847853 : ¬ 847853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847871 : Nat.Prime 847871 := by norm_num
theorem hc1847871 : (K28Cubic.c1 : ZMod 847871) ≠ 0 := by decide
theorem hpExp847871 : ¬ 847871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847883 : Nat.Prime 847883 := by norm_num
theorem hc1847883 : (K28Cubic.c1 : ZMod 847883) ≠ 0 := by decide
theorem hpExp847883 : ¬ 847883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847901 : Nat.Prime 847901 := by norm_num
theorem hc1847901 : (K28Cubic.c1 : ZMod 847901) ≠ 0 := by decide
theorem hpExp847901 : ¬ 847901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847919 : Nat.Prime 847919 := by norm_num
theorem hc1847919 : (K28Cubic.c1 : ZMod 847919) ≠ 0 := by decide
theorem hpExp847919 : ¬ 847919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847933 : Nat.Prime 847933 := by norm_num
theorem hc1847933 : (K28Cubic.c1 : ZMod 847933) ≠ 0 := by decide
theorem hpExp847933 : ¬ 847933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847969 : Nat.Prime 847969 := by norm_num
theorem hc1847969 : (K28Cubic.c1 : ZMod 847969) ≠ 0 := by decide
theorem hpExp847969 : ¬ 847969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp847991 : Nat.Prime 847991 := by norm_num
theorem hc1847991 : (K28Cubic.c1 : ZMod 847991) ≠ 0 := by decide
theorem hpExp847991 : ¬ 847991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 847991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848017 : Nat.Prime 848017 := by norm_num
theorem hc1848017 : (K28Cubic.c1 : ZMod 848017) ≠ 0 := by decide
theorem hpExp848017 : ¬ 848017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848051 : Nat.Prime 848051 := by norm_num
theorem hc1848051 : (K28Cubic.c1 : ZMod 848051) ≠ 0 := by decide
theorem hpExp848051 : ¬ 848051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848087 : Nat.Prime 848087 := by norm_num
theorem hc1848087 : (K28Cubic.c1 : ZMod 848087) ≠ 0 := by decide
theorem hpExp848087 : ¬ 848087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848119 : Nat.Prime 848119 := by norm_num
theorem hc1848119 : (K28Cubic.c1 : ZMod 848119) ≠ 0 := by decide
theorem hpExp848119 : ¬ 848119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848123 : Nat.Prime 848123 := by norm_num
theorem hc1848123 : (K28Cubic.c1 : ZMod 848123) ≠ 0 := by decide
theorem hpExp848123 : ¬ 848123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848131 : Nat.Prime 848131 := by norm_num
theorem hc1848131 : (K28Cubic.c1 : ZMod 848131) ≠ 0 := by decide
theorem hpExp848131 : ¬ 848131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848149 : Nat.Prime 848149 := by norm_num
theorem hc1848149 : (K28Cubic.c1 : ZMod 848149) ≠ 0 := by decide
theorem hpExp848149 : ¬ 848149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848173 : Nat.Prime 848173 := by norm_num
theorem hc1848173 : (K28Cubic.c1 : ZMod 848173) ≠ 0 := by decide
theorem hpExp848173 : ¬ 848173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848203 : Nat.Prime 848203 := by norm_num
theorem hc1848203 : (K28Cubic.c1 : ZMod 848203) ≠ 0 := by decide
theorem hpExp848203 : ¬ 848203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848213 : Nat.Prime 848213 := by norm_num
theorem hc1848213 : (K28Cubic.c1 : ZMod 848213) ≠ 0 := by decide
theorem hpExp848213 : ¬ 848213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block67072

/-- Raw-root certificates 67072 through 67327; original columns are stored explicitly. -/
def cert67072 : Fin 256 → RootCert := ![
  { original := ⟨67089, by norm_num⟩, p := 844757, hp := Block67072.hp844757, r := 231395, t := 141848, hrt := by decide, hc1 := Block67072.hc1844757, hpExp := Block67072.hpExp844757, ht := by decide },
  { original := ⟨67090, by norm_num⟩, p := 844763, hp := Block67072.hp844763, r := 456728, t := 242919, hrt := by decide, hc1 := Block67072.hc1844763, hpExp := Block67072.hpExp844763, ht := by decide },
  { original := ⟨67091, by norm_num⟩, p := 844771, hp := Block67072.hp844771, r := 819972, t := 254518, hrt := by decide, hc1 := Block67072.hc1844771, hpExp := Block67072.hpExp844771, ht := by decide },
  { original := ⟨67092, by norm_num⟩, p := 844777, hp := Block67072.hp844777, r := 816464, t := 336283, hrt := by decide, hc1 := Block67072.hc1844777, hpExp := Block67072.hpExp844777, ht := by decide },
  { original := ⟨67093, by norm_num⟩, p := 844847, hp := Block67072.hp844847, r := 2371, t := 242380, hrt := by decide, hc1 := Block67072.hc1844847, hpExp := Block67072.hpExp844847, ht := by decide },
  { original := ⟨67094, by norm_num⟩, p := 844861, hp := Block67072.hp844861, r := 413803, t := 255253, hrt := by decide, hc1 := Block67072.hc1844861, hpExp := Block67072.hpExp844861, ht := by decide },
  { original := ⟨67095, by norm_num⟩, p := 844897, hp := Block67072.hp844897, r := 126879, t := 259735, hrt := by decide, hc1 := Block67072.hc1844897, hpExp := Block67072.hpExp844897, ht := by decide },
  { original := ⟨67096, by norm_num⟩, p := 844897, hp := Block67072.hp844897, r := 229497, t := 712595, hrt := by decide, hc1 := Block67072.hc1844897, hpExp := Block67072.hpExp844897, ht := by decide },
  { original := ⟨67097, by norm_num⟩, p := 844897, hp := Block67072.hp844897, r := 666340, t := 717464, hrt := by decide, hc1 := Block67072.hc1844897, hpExp := Block67072.hpExp844897, ht := by decide },
  { original := ⟨67098, by norm_num⟩, p := 844903, hp := Block67072.hp844903, r := 275534, t := 785515, hrt := by decide, hc1 := Block67072.hc1844903, hpExp := Block67072.hpExp844903, ht := by decide },
  { original := ⟨67099, by norm_num⟩, p := 844927, hp := Block67072.hp844927, r := 264095, t := 453933, hrt := by decide, hc1 := Block67072.hc1844927, hpExp := Block67072.hpExp844927, ht := by decide },
  { original := ⟨67100, by norm_num⟩, p := 844957, hp := Block67072.hp844957, r := 592915, t := 431869, hrt := by decide, hc1 := Block67072.hc1844957, hpExp := Block67072.hpExp844957, ht := by decide },
  { original := ⟨67101, by norm_num⟩, p := 844999, hp := Block67072.hp844999, r := 489770, t := 202028, hrt := by decide, hc1 := Block67072.hc1844999, hpExp := Block67072.hpExp844999, ht := by decide },
  { original := ⟨67102, by norm_num⟩, p := 845021, hp := Block67072.hp845021, r := 684049, t := 408608, hrt := by decide, hc1 := Block67072.hc1845021, hpExp := Block67072.hpExp845021, ht := by decide },
  { original := ⟨67103, by norm_num⟩, p := 845027, hp := Block67072.hp845027, r := 306953, t := 779227, hrt := by decide, hc1 := Block67072.hc1845027, hpExp := Block67072.hpExp845027, ht := by decide },
  { original := ⟨67104, by norm_num⟩, p := 845069, hp := Block67072.hp845069, r := 774175, t := 370702, hrt := by decide, hc1 := Block67072.hc1845069, hpExp := Block67072.hpExp845069, ht := by decide },
  { original := ⟨67105, by norm_num⟩, p := 845083, hp := Block67072.hp845083, r := 13453, t := 473081, hrt := by decide, hc1 := Block67072.hc1845083, hpExp := Block67072.hpExp845083, ht := by decide },
  { original := ⟨67106, by norm_num⟩, p := 845099, hp := Block67072.hp845099, r := 357597, t := 344194, hrt := by decide, hc1 := Block67072.hc1845099, hpExp := Block67072.hpExp845099, ht := by decide },
  { original := ⟨67107, by norm_num⟩, p := 845099, hp := Block67072.hp845099, r := 411465, t := 470790, hrt := by decide, hc1 := Block67072.hc1845099, hpExp := Block67072.hpExp845099, ht := by decide },
  { original := ⟨67108, by norm_num⟩, p := 845099, hp := Block67072.hp845099, r := 477277, t := 30115, hrt := by decide, hc1 := Block67072.hc1845099, hpExp := Block67072.hpExp845099, ht := by decide },
  { original := ⟨67109, by norm_num⟩, p := 845111, hp := Block67072.hp845111, r := 330210, t := 703877, hrt := by decide, hc1 := Block67072.hc1845111, hpExp := Block67072.hpExp845111, ht := by decide },
  { original := ⟨67110, by norm_num⟩, p := 845111, hp := Block67072.hp845111, r := 677298, t := 648203, hrt := by decide, hc1 := Block67072.hc1845111, hpExp := Block67072.hpExp845111, ht := by decide },
  { original := ⟨67111, by norm_num⟩, p := 845111, hp := Block67072.hp845111, r := 710608, t := 338142, hrt := by decide, hc1 := Block67072.hc1845111, hpExp := Block67072.hpExp845111, ht := by decide },
  { original := ⟨67112, by norm_num⟩, p := 845129, hp := Block67072.hp845129, r := 197107, t := 463579, hrt := by decide, hc1 := Block67072.hc1845129, hpExp := Block67072.hpExp845129, ht := by decide },
  { original := ⟨67113, by norm_num⟩, p := 845137, hp := Block67072.hp845137, r := 256644, t := 38733, hrt := by decide, hc1 := Block67072.hc1845137, hpExp := Block67072.hpExp845137, ht := by decide },
  { original := ⟨67114, by norm_num⟩, p := 845167, hp := Block67072.hp845167, r := 475516, t := 149227, hrt := by decide, hc1 := Block67072.hc1845167, hpExp := Block67072.hpExp845167, ht := by decide },
  { original := ⟨67115, by norm_num⟩, p := 845179, hp := Block67072.hp845179, r := 126063, t := 317712, hrt := by decide, hc1 := Block67072.hc1845179, hpExp := Block67072.hpExp845179, ht := by decide },
  { original := ⟨67116, by norm_num⟩, p := 845179, hp := Block67072.hp845179, r := 166114, t := 505605, hrt := by decide, hc1 := Block67072.hc1845179, hpExp := Block67072.hpExp845179, ht := by decide },
  { original := ⟨67117, by norm_num⟩, p := 845179, hp := Block67072.hp845179, r := 513701, t := 21862, hrt := by decide, hc1 := Block67072.hc1845179, hpExp := Block67072.hpExp845179, ht := by decide },
  { original := ⟨67118, by norm_num⟩, p := 845183, hp := Block67072.hp845183, r := 398956, t := 269153, hrt := by decide, hc1 := Block67072.hc1845183, hpExp := Block67072.hpExp845183, ht := by decide },
  { original := ⟨67119, by norm_num⟩, p := 845183, hp := Block67072.hp845183, r := 418059, t := 655942, hrt := by decide, hc1 := Block67072.hc1845183, hpExp := Block67072.hpExp845183, ht := by decide },
  { original := ⟨67120, by norm_num⟩, p := 845183, hp := Block67072.hp845183, r := 657088, t := 765271, hrt := by decide, hc1 := Block67072.hc1845183, hpExp := Block67072.hpExp845183, ht := by decide },
  { original := ⟨67121, by norm_num⟩, p := 845197, hp := Block67072.hp845197, r := 694879, t := 791161, hrt := by decide, hc1 := Block67072.hc1845197, hpExp := Block67072.hpExp845197, ht := by decide },
  { original := ⟨67122, by norm_num⟩, p := 845209, hp := Block67072.hp845209, r := 319686, t := 273539, hrt := by decide, hc1 := Block67072.hc1845209, hpExp := Block67072.hpExp845209, ht := by decide },
  { original := ⟨67123, by norm_num⟩, p := 845219, hp := Block67072.hp845219, r := 501137, t := 289291, hrt := by decide, hc1 := Block67072.hc1845219, hpExp := Block67072.hpExp845219, ht := by decide },
  { original := ⟨67124, by norm_num⟩, p := 845231, hp := Block67072.hp845231, r := 7052, t := 187434, hrt := by decide, hc1 := Block67072.hc1845231, hpExp := Block67072.hpExp845231, ht := by decide },
  { original := ⟨67125, by norm_num⟩, p := 845231, hp := Block67072.hp845231, r := 406119, t := 293824, hrt := by decide, hc1 := Block67072.hc1845231, hpExp := Block67072.hpExp845231, ht := by decide },
  { original := ⟨67126, by norm_num⟩, p := 845231, hp := Block67072.hp845231, r := 741678, t := 363973, hrt := by decide, hc1 := Block67072.hc1845231, hpExp := Block67072.hpExp845231, ht := by decide },
  { original := ⟨67127, by norm_num⟩, p := 845303, hp := Block67072.hp845303, r := 247937, t := 216666, hrt := by decide, hc1 := Block67072.hc1845303, hpExp := Block67072.hpExp845303, ht := by decide },
  { original := ⟨67128, by norm_num⟩, p := 845303, hp := Block67072.hp845303, r := 471761, t := 295957, hrt := by decide, hc1 := Block67072.hc1845303, hpExp := Block67072.hpExp845303, ht := by decide },
  { original := ⟨67129, by norm_num⟩, p := 845303, hp := Block67072.hp845303, r := 804342, t := 332680, hrt := by decide, hc1 := Block67072.hc1845303, hpExp := Block67072.hpExp845303, ht := by decide },
  { original := ⟨67130, by norm_num⟩, p := 845333, hp := Block67072.hp845333, r := 547783, t := 605167, hrt := by decide, hc1 := Block67072.hc1845333, hpExp := Block67072.hpExp845333, ht := by decide },
  { original := ⟨67131, by norm_num⟩, p := 845357, hp := Block67072.hp845357, r := 247501, t := 503823, hrt := by decide, hc1 := Block67072.hc1845357, hpExp := Block67072.hpExp845357, ht := by decide },
  { original := ⟨67132, by norm_num⟩, p := 845357, hp := Block67072.hp845357, r := 473793, t := 384315, hrt := by decide, hc1 := Block67072.hc1845357, hpExp := Block67072.hpExp845357, ht := by decide },
  { original := ⟨67133, by norm_num⟩, p := 845357, hp := Block67072.hp845357, r := 664785, t := 802576, hrt := by decide, hc1 := Block67072.hc1845357, hpExp := Block67072.hpExp845357, ht := by decide },
  { original := ⟨67134, by norm_num⟩, p := 845363, hp := Block67072.hp845363, r := 519388, t := 711042, hrt := by decide, hc1 := Block67072.hc1845363, hpExp := Block67072.hpExp845363, ht := by decide },
  { original := ⟨67135, by norm_num⟩, p := 845363, hp := Block67072.hp845363, r := 628015, t := 472285, hrt := by decide, hc1 := Block67072.hc1845363, hpExp := Block67072.hpExp845363, ht := by decide },
  { original := ⟨67136, by norm_num⟩, p := 845363, hp := Block67072.hp845363, r := 741607, t := 507399, hrt := by decide, hc1 := Block67072.hc1845363, hpExp := Block67072.hpExp845363, ht := by decide },
  { original := ⟨67137, by norm_num⟩, p := 845387, hp := Block67072.hp845387, r := 198305, t := 47652, hrt := by decide, hc1 := Block67072.hc1845387, hpExp := Block67072.hpExp845387, ht := by decide },
  { original := ⟨67138, by norm_num⟩, p := 845431, hp := Block67072.hp845431, r := 104003, t := 226222, hrt := by decide, hc1 := Block67072.hc1845431, hpExp := Block67072.hpExp845431, ht := by decide },
  { original := ⟨67139, by norm_num⟩, p := 845431, hp := Block67072.hp845431, r := 418374, t := 92444, hrt := by decide, hc1 := Block67072.hc1845431, hpExp := Block67072.hpExp845431, ht := by decide },
  { original := ⟨67140, by norm_num⟩, p := 845431, hp := Block67072.hp845431, r := 783802, t := 526765, hrt := by decide, hc1 := Block67072.hc1845431, hpExp := Block67072.hpExp845431, ht := by decide },
  { original := ⟨67141, by norm_num⟩, p := 845441, hp := Block67072.hp845441, r := 692814, t := 402909, hrt := by decide, hc1 := Block67072.hc1845441, hpExp := Block67072.hpExp845441, ht := by decide },
  { original := ⟨67142, by norm_num⟩, p := 845447, hp := Block67072.hp845447, r := 47908, t := 266059, hrt := by decide, hc1 := Block67072.hc1845447, hpExp := Block67072.hpExp845447, ht := by decide },
  { original := ⟨67143, by norm_num⟩, p := 845459, hp := Block67072.hp845459, r := 478068, t := 496324, hrt := by decide, hc1 := Block67072.hc1845459, hpExp := Block67072.hpExp845459, ht := by decide },
  { original := ⟨67144, by norm_num⟩, p := 845489, hp := Block67072.hp845489, r := 226442, t := 341324, hrt := by decide, hc1 := Block67072.hc1845489, hpExp := Block67072.hpExp845489, ht := by decide },
  { original := ⟨67145, by norm_num⟩, p := 845491, hp := Block67072.hp845491, r := 586183, t := 613264, hrt := by decide, hc1 := Block67072.hc1845491, hpExp := Block67072.hpExp845491, ht := by decide },
  { original := ⟨67146, by norm_num⟩, p := 845531, hp := Block67072.hp845531, r := 770524, t := 465727, hrt := by decide, hc1 := Block67072.hc1845531, hpExp := Block67072.hpExp845531, ht := by decide },
  { original := ⟨67147, by norm_num⟩, p := 845567, hp := Block67072.hp845567, r := 354277, t := 806905, hrt := by decide, hc1 := Block67072.hc1845567, hpExp := Block67072.hpExp845567, ht := by decide },
  { original := ⟨67148, by norm_num⟩, p := 845599, hp := Block67072.hp845599, r := 514700, t := 80501, hrt := by decide, hc1 := Block67072.hc1845599, hpExp := Block67072.hpExp845599, ht := by decide },
  { original := ⟨67149, by norm_num⟩, p := 845653, hp := Block67072.hp845653, r := 34702, t := 742372, hrt := by decide, hc1 := Block67072.hc1845653, hpExp := Block67072.hpExp845653, ht := by decide },
  { original := ⟨67150, by norm_num⟩, p := 845653, hp := Block67072.hp845653, r := 51906, t := 477264, hrt := by decide, hc1 := Block67072.hc1845653, hpExp := Block67072.hpExp845653, ht := by decide },
  { original := ⟨67151, by norm_num⟩, p := 845653, hp := Block67072.hp845653, r := 188705, t := 471670, hrt := by decide, hc1 := Block67072.hc1845653, hpExp := Block67072.hpExp845653, ht := by decide },
  { original := ⟨67152, by norm_num⟩, p := 845717, hp := Block67072.hp845717, r := 145291, t := 804266, hrt := by decide, hc1 := Block67072.hc1845717, hpExp := Block67072.hpExp845717, ht := by decide },
  { original := ⟨67153, by norm_num⟩, p := 845729, hp := Block67072.hp845729, r := 734336, t := 225759, hrt := by decide, hc1 := Block67072.hc1845729, hpExp := Block67072.hpExp845729, ht := by decide },
  { original := ⟨67154, by norm_num⟩, p := 845749, hp := Block67072.hp845749, r := 367509, t := 121319, hrt := by decide, hc1 := Block67072.hc1845749, hpExp := Block67072.hpExp845749, ht := by decide },
  { original := ⟨67155, by norm_num⟩, p := 845771, hp := Block67072.hp845771, r := 211698, t := 55276, hrt := by decide, hc1 := Block67072.hc1845771, hpExp := Block67072.hpExp845771, ht := by decide },
  { original := ⟨67156, by norm_num⟩, p := 845771, hp := Block67072.hp845771, r := 483208, t := 120194, hrt := by decide, hc1 := Block67072.hc1845771, hpExp := Block67072.hpExp845771, ht := by decide },
  { original := ⟨67157, by norm_num⟩, p := 845771, hp := Block67072.hp845771, r := 703487, t := 670301, hrt := by decide, hc1 := Block67072.hc1845771, hpExp := Block67072.hpExp845771, ht := by decide },
  { original := ⟨67158, by norm_num⟩, p := 845777, hp := Block67072.hp845777, r := 46786, t := 146624, hrt := by decide, hc1 := Block67072.hc1845777, hpExp := Block67072.hpExp845777, ht := by decide },
  { original := ⟨67159, by norm_num⟩, p := 845777, hp := Block67072.hp845777, r := 334946, t := 756195, hrt := by decide, hc1 := Block67072.hc1845777, hpExp := Block67072.hpExp845777, ht := by decide },
  { original := ⟨67160, by norm_num⟩, p := 845777, hp := Block67072.hp845777, r := 362057, t := 788735, hrt := by decide, hc1 := Block67072.hc1845777, hpExp := Block67072.hpExp845777, ht := by decide },
  { original := ⟨67161, by norm_num⟩, p := 845809, hp := Block67072.hp845809, r := 149767, t := 487974, hrt := by decide, hc1 := Block67072.hc1845809, hpExp := Block67072.hpExp845809, ht := by decide },
  { original := ⟨67162, by norm_num⟩, p := 845809, hp := Block67072.hp845809, r := 423804, t := 272043, hrt := by decide, hc1 := Block67072.hc1845809, hpExp := Block67072.hpExp845809, ht := by decide },
  { original := ⟨67163, by norm_num⟩, p := 845809, hp := Block67072.hp845809, r := 840679, t := 85792, hrt := by decide, hc1 := Block67072.hc1845809, hpExp := Block67072.hpExp845809, ht := by decide },
  { original := ⟨67164, by norm_num⟩, p := 845849, hp := Block67072.hp845849, r := 275252, t := 418126, hrt := by decide, hc1 := Block67072.hc1845849, hpExp := Block67072.hpExp845849, ht := by decide },
  { original := ⟨67165, by norm_num⟩, p := 845863, hp := Block67072.hp845863, r := 124945, t := 596888, hrt := by decide, hc1 := Block67072.hc1845863, hpExp := Block67072.hpExp845863, ht := by decide },
  { original := ⟨67166, by norm_num⟩, p := 845863, hp := Block67072.hp845863, r := 487371, t := 111016, hrt := by decide, hc1 := Block67072.hc1845863, hpExp := Block67072.hpExp845863, ht := by decide },
  { original := ⟨67167, by norm_num⟩, p := 845863, hp := Block67072.hp845863, r := 672162, t := 137959, hrt := by decide, hc1 := Block67072.hc1845863, hpExp := Block67072.hpExp845863, ht := by decide },
  { original := ⟨67168, by norm_num⟩, p := 845881, hp := Block67072.hp845881, r := 839630, t := 292599, hrt := by decide, hc1 := Block67072.hc1845881, hpExp := Block67072.hpExp845881, ht := by decide },
  { original := ⟨67169, by norm_num⟩, p := 845893, hp := Block67072.hp845893, r := 381141, t := 758894, hrt := by decide, hc1 := Block67072.hc1845893, hpExp := Block67072.hpExp845893, ht := by decide },
  { original := ⟨67170, by norm_num⟩, p := 845909, hp := Block67072.hp845909, r := 718145, t := 220609, hrt := by decide, hc1 := Block67072.hc1845909, hpExp := Block67072.hpExp845909, ht := by decide },
  { original := ⟨67171, by norm_num⟩, p := 845927, hp := Block67072.hp845927, r := 89761, t := 316441, hrt := by decide, hc1 := Block67072.hc1845927, hpExp := Block67072.hpExp845927, ht := by decide },
  { original := ⟨67172, by norm_num⟩, p := 845927, hp := Block67072.hp845927, r := 453426, t := 167593, hrt := by decide, hc1 := Block67072.hc1845927, hpExp := Block67072.hpExp845927, ht := by decide },
  { original := ⟨67173, by norm_num⟩, p := 845927, hp := Block67072.hp845927, r := 604065, t := 361893, hrt := by decide, hc1 := Block67072.hc1845927, hpExp := Block67072.hpExp845927, ht := by decide },
  { original := ⟨67174, by norm_num⟩, p := 845941, hp := Block67072.hp845941, r := 488902, t := 230819, hrt := by decide, hc1 := Block67072.hc1845941, hpExp := Block67072.hpExp845941, ht := by decide },
  { original := ⟨67175, by norm_num⟩, p := 845951, hp := Block67072.hp845951, r := 124591, t := 389332, hrt := by decide, hc1 := Block67072.hc1845951, hpExp := Block67072.hpExp845951, ht := by decide },
  { original := ⟨67176, by norm_num⟩, p := 845951, hp := Block67072.hp845951, r := 453755, t := 8324, hrt := by decide, hc1 := Block67072.hc1845951, hpExp := Block67072.hpExp845951, ht := by decide },
  { original := ⟨67177, by norm_num⟩, p := 845951, hp := Block67072.hp845951, r := 749181, t := 448295, hrt := by decide, hc1 := Block67072.hc1845951, hpExp := Block67072.hpExp845951, ht := by decide },
  { original := ⟨67178, by norm_num⟩, p := 845983, hp := Block67072.hp845983, r := 812190, t := 672678, hrt := by decide, hc1 := Block67072.hc1845983, hpExp := Block67072.hpExp845983, ht := by decide },
  { original := ⟨67179, by norm_num⟩, p := 845987, hp := Block67072.hp845987, r := 28861, t := 298489, hrt := by decide, hc1 := Block67072.hc1845987, hpExp := Block67072.hpExp845987, ht := by decide },
  { original := ⟨67180, by norm_num⟩, p := 845989, hp := Block67072.hp845989, r := 302904, t := 164915, hrt := by decide, hc1 := Block67072.hc1845989, hpExp := Block67072.hpExp845989, ht := by decide },
  { original := ⟨67181, by norm_num⟩, p := 846037, hp := Block67072.hp846037, r := 725516, t := 167009, hrt := by decide, hc1 := Block67072.hc1846037, hpExp := Block67072.hpExp846037, ht := by decide },
  { original := ⟨67182, by norm_num⟩, p := 846059, hp := Block67072.hp846059, r := 402468, t := 593994, hrt := by decide, hc1 := Block67072.hc1846059, hpExp := Block67072.hpExp846059, ht := by decide },
  { original := ⟨67183, by norm_num⟩, p := 846061, hp := Block67072.hp846061, r := 560567, t := 357508, hrt := by decide, hc1 := Block67072.hc1846061, hpExp := Block67072.hpExp846061, ht := by decide },
  { original := ⟨67184, by norm_num⟩, p := 846067, hp := Block67072.hp846067, r := 747045, t := 790562, hrt := by decide, hc1 := Block67072.hc1846067, hpExp := Block67072.hpExp846067, ht := by decide },
  { original := ⟨67185, by norm_num⟩, p := 846067, hp := Block67072.hp846067, r := 780012, t := 526474, hrt := by decide, hc1 := Block67072.hc1846067, hpExp := Block67072.hpExp846067, ht := by decide },
  { original := ⟨67186, by norm_num⟩, p := 846067, hp := Block67072.hp846067, r := 790169, t := 375098, hrt := by decide, hc1 := Block67072.hc1846067, hpExp := Block67072.hpExp846067, ht := by decide },
  { original := ⟨67187, by norm_num⟩, p := 846113, hp := Block67072.hp846113, r := 785632, t := 308757, hrt := by decide, hc1 := Block67072.hc1846113, hpExp := Block67072.hpExp846113, ht := by decide },
  { original := ⟨67188, by norm_num⟩, p := 846137, hp := Block67072.hp846137, r := 89918, t := 781587, hrt := by decide, hc1 := Block67072.hc1846137, hpExp := Block67072.hpExp846137, ht := by decide },
  { original := ⟨67189, by norm_num⟩, p := 846161, hp := Block67072.hp846161, r := 308800, t := 702241, hrt := by decide, hc1 := Block67072.hc1846161, hpExp := Block67072.hpExp846161, ht := by decide },
  { original := ⟨67190, by norm_num⟩, p := 846179, hp := Block67072.hp846179, r := 138892, t := 727601, hrt := by decide, hc1 := Block67072.hc1846179, hpExp := Block67072.hpExp846179, ht := by decide },
  { original := ⟨67191, by norm_num⟩, p := 846179, hp := Block67072.hp846179, r := 419005, t := 43991, hrt := by decide, hc1 := Block67072.hc1846179, hpExp := Block67072.hpExp846179, ht := by decide },
  { original := ⟨67192, by norm_num⟩, p := 846179, hp := Block67072.hp846179, r := 838429, t := 74587, hrt := by decide, hc1 := Block67072.hc1846179, hpExp := Block67072.hpExp846179, ht := by decide },
  { original := ⟨67193, by norm_num⟩, p := 846187, hp := Block67072.hp846187, r := 660558, t := 325459, hrt := by decide, hc1 := Block67072.hc1846187, hpExp := Block67072.hpExp846187, ht := by decide },
  { original := ⟨67194, by norm_num⟩, p := 846217, hp := Block67072.hp846217, r := 437933, t := 290019, hrt := by decide, hc1 := Block67072.hc1846217, hpExp := Block67072.hpExp846217, ht := by decide },
  { original := ⟨67195, by norm_num⟩, p := 846233, hp := Block67072.hp846233, r := 448757, t := 532150, hrt := by decide, hc1 := Block67072.hc1846233, hpExp := Block67072.hpExp846233, ht := by decide },
  { original := ⟨67196, by norm_num⟩, p := 846247, hp := Block67072.hp846247, r := 483531, t := 220839, hrt := by decide, hc1 := Block67072.hc1846247, hpExp := Block67072.hpExp846247, ht := by decide },
  { original := ⟨67197, by norm_num⟩, p := 846259, hp := Block67072.hp846259, r := 761821, t := 205335, hrt := by decide, hc1 := Block67072.hc1846259, hpExp := Block67072.hpExp846259, ht := by decide },
  { original := ⟨67198, by norm_num⟩, p := 846271, hp := Block67072.hp846271, r := 619362, t := 176983, hrt := by decide, hc1 := Block67072.hc1846271, hpExp := Block67072.hpExp846271, ht := by decide },
  { original := ⟨67199, by norm_num⟩, p := 846323, hp := Block67072.hp846323, r := 620020, t := 317270, hrt := by decide, hc1 := Block67072.hc1846323, hpExp := Block67072.hpExp846323, ht := by decide },
  { original := ⟨67200, by norm_num⟩, p := 846341, hp := Block67072.hp846341, r := 584739, t := 284947, hrt := by decide, hc1 := Block67072.hc1846341, hpExp := Block67072.hpExp846341, ht := by decide },
  { original := ⟨67201, by norm_num⟩, p := 846353, hp := Block67072.hp846353, r := 198050, t := 111300, hrt := by decide, hc1 := Block67072.hc1846353, hpExp := Block67072.hpExp846353, ht := by decide },
  { original := ⟨67202, by norm_num⟩, p := 846353, hp := Block67072.hp846353, r := 708638, t := 282397, hrt := by decide, hc1 := Block67072.hc1846353, hpExp := Block67072.hpExp846353, ht := by decide },
  { original := ⟨67203, by norm_num⟩, p := 846353, hp := Block67072.hp846353, r := 824804, t := 452656, hrt := by decide, hc1 := Block67072.hc1846353, hpExp := Block67072.hpExp846353, ht := by decide },
  { original := ⟨67204, by norm_num⟩, p := 846361, hp := Block67072.hp846361, r := 209381, t := 167756, hrt := by decide, hc1 := Block67072.hc1846361, hpExp := Block67072.hpExp846361, ht := by decide },
  { original := ⟨67205, by norm_num⟩, p := 846361, hp := Block67072.hp846361, r := 275761, t := 640463, hrt := by decide, hc1 := Block67072.hc1846361, hpExp := Block67072.hpExp846361, ht := by decide },
  { original := ⟨67206, by norm_num⟩, p := 846361, hp := Block67072.hp846361, r := 733432, t := 38142, hrt := by decide, hc1 := Block67072.hc1846361, hpExp := Block67072.hpExp846361, ht := by decide },
  { original := ⟨67207, by norm_num⟩, p := 846401, hp := Block67072.hp846401, r := 595734, t := 246898, hrt := by decide, hc1 := Block67072.hc1846401, hpExp := Block67072.hpExp846401, ht := by decide },
  { original := ⟨67208, by norm_num⟩, p := 846403, hp := Block67072.hp846403, r := 40029, t := 114224, hrt := by decide, hc1 := Block67072.hc1846403, hpExp := Block67072.hpExp846403, ht := by decide },
  { original := ⟨67209, by norm_num⟩, p := 846407, hp := Block67072.hp846407, r := 88275, t := 348879, hrt := by decide, hc1 := Block67072.hc1846407, hpExp := Block67072.hpExp846407, ht := by decide },
  { original := ⟨67210, by norm_num⟩, p := 846427, hp := Block67072.hp846427, r := 677678, t := 264134, hrt := by decide, hc1 := Block67072.hc1846427, hpExp := Block67072.hpExp846427, ht := by decide },
  { original := ⟨67211, by norm_num⟩, p := 846437, hp := Block67072.hp846437, r := 570187, t := 109503, hrt := by decide, hc1 := Block67072.hc1846437, hpExp := Block67072.hpExp846437, ht := by decide },
  { original := ⟨67212, by norm_num⟩, p := 846457, hp := Block67072.hp846457, r := 514489, t := 217466, hrt := by decide, hc1 := Block67072.hc1846457, hpExp := Block67072.hpExp846457, ht := by decide },
  { original := ⟨67213, by norm_num⟩, p := 846487, hp := Block67072.hp846487, r := 273286, t := 354083, hrt := by decide, hc1 := Block67072.hc1846487, hpExp := Block67072.hpExp846487, ht := by decide },
  { original := ⟨67214, by norm_num⟩, p := 846499, hp := Block67072.hp846499, r := 257828, t := 822131, hrt := by decide, hc1 := Block67072.hc1846499, hpExp := Block67072.hpExp846499, ht := by decide },
  { original := ⟨67215, by norm_num⟩, p := 846499, hp := Block67072.hp846499, r := 541513, t := 23574, hrt := by decide, hc1 := Block67072.hc1846499, hpExp := Block67072.hpExp846499, ht := by decide },
  { original := ⟨67216, by norm_num⟩, p := 846499, hp := Block67072.hp846499, r := 665495, t := 794, hrt := by decide, hc1 := Block67072.hc1846499, hpExp := Block67072.hpExp846499, ht := by decide },
  { original := ⟨67217, by norm_num⟩, p := 846529, hp := Block67072.hp846529, r := 809136, t := 251323, hrt := by decide, hc1 := Block67072.hc1846529, hpExp := Block67072.hpExp846529, ht := by decide },
  { original := ⟨67218, by norm_num⟩, p := 846563, hp := Block67072.hp846563, r := 524456, t := 13220, hrt := by decide, hc1 := Block67072.hc1846563, hpExp := Block67072.hpExp846563, ht := by decide },
  { original := ⟨67219, by norm_num⟩, p := 846577, hp := Block67072.hp846577, r := 572736, t := 314365, hrt := by decide, hc1 := Block67072.hc1846577, hpExp := Block67072.hpExp846577, ht := by decide },
  { original := ⟨67220, by norm_num⟩, p := 846647, hp := Block67072.hp846647, r := 672405, t := 607047, hrt := by decide, hc1 := Block67072.hc1846647, hpExp := Block67072.hpExp846647, ht := by decide },
  { original := ⟨67221, by norm_num⟩, p := 846661, hp := Block67072.hp846661, r := 119329, t := 742259, hrt := by decide, hc1 := Block67072.hc1846661, hpExp := Block67072.hpExp846661, ht := by decide },
  { original := ⟨67222, by norm_num⟩, p := 846661, hp := Block67072.hp846661, r := 205409, t := 742019, hrt := by decide, hc1 := Block67072.hc1846661, hpExp := Block67072.hpExp846661, ht := by decide },
  { original := ⟨67223, by norm_num⟩, p := 846661, hp := Block67072.hp846661, r := 302610, t := 209044, hrt := by decide, hc1 := Block67072.hc1846661, hpExp := Block67072.hpExp846661, ht := by decide },
  { original := ⟨67224, by norm_num⟩, p := 846667, hp := Block67072.hp846667, r := 42434, t := 443703, hrt := by decide, hc1 := Block67072.hc1846667, hpExp := Block67072.hpExp846667, ht := by decide },
  { original := ⟨67225, by norm_num⟩, p := 846667, hp := Block67072.hp846667, r := 253731, t := 519964, hrt := by decide, hc1 := Block67072.hc1846667, hpExp := Block67072.hpExp846667, ht := by decide },
  { original := ⟨67226, by norm_num⟩, p := 846667, hp := Block67072.hp846667, r := 411762, t := 729667, hrt := by decide, hc1 := Block67072.hc1846667, hpExp := Block67072.hpExp846667, ht := by decide },
  { original := ⟨67227, by norm_num⟩, p := 846673, hp := Block67072.hp846673, r := 739391, t := 535089, hrt := by decide, hc1 := Block67072.hc1846673, hpExp := Block67072.hpExp846673, ht := by decide },
  { original := ⟨67228, by norm_num⟩, p := 846689, hp := Block67072.hp846689, r := 444693, t := 242548, hrt := by decide, hc1 := Block67072.hc1846689, hpExp := Block67072.hpExp846689, ht := by decide },
  { original := ⟨67229, by norm_num⟩, p := 846721, hp := Block67072.hp846721, r := 456716, t := 668142, hrt := by decide, hc1 := Block67072.hc1846721, hpExp := Block67072.hpExp846721, ht := by decide },
  { original := ⟨67230, by norm_num⟩, p := 846721, hp := Block67072.hp846721, r := 563803, t := 443235, hrt := by decide, hc1 := Block67072.hc1846721, hpExp := Block67072.hpExp846721, ht := by decide },
  { original := ⟨67231, by norm_num⟩, p := 846721, hp := Block67072.hp846721, r := 690046, t := 582065, hrt := by decide, hc1 := Block67072.hc1846721, hpExp := Block67072.hpExp846721, ht := by decide },
  { original := ⟨67232, by norm_num⟩, p := 846823, hp := Block67072.hp846823, r := 7093, t := 586444, hrt := by decide, hc1 := Block67072.hc1846823, hpExp := Block67072.hpExp846823, ht := by decide },
  { original := ⟨67233, by norm_num⟩, p := 846823, hp := Block67072.hp846823, r := 293103, t := 212649, hrt := by decide, hc1 := Block67072.hc1846823, hpExp := Block67072.hpExp846823, ht := by decide },
  { original := ⟨67234, by norm_num⟩, p := 846823, hp := Block67072.hp846823, r := 328287, t := 47730, hrt := by decide, hc1 := Block67072.hc1846823, hpExp := Block67072.hpExp846823, ht := by decide },
  { original := ⟨67235, by norm_num⟩, p := 846841, hp := Block67072.hp846841, r := 80111, t := 153600, hrt := by decide, hc1 := Block67072.hc1846841, hpExp := Block67072.hpExp846841, ht := by decide },
  { original := ⟨67236, by norm_num⟩, p := 846851, hp := Block67072.hp846851, r := 72457, t := 257900, hrt := by decide, hc1 := Block67072.hc1846851, hpExp := Block67072.hpExp846851, ht := by decide },
  { original := ⟨67237, by norm_num⟩, p := 846851, hp := Block67072.hp846851, r := 112889, t := 758997, hrt := by decide, hc1 := Block67072.hc1846851, hpExp := Block67072.hpExp846851, ht := by decide },
  { original := ⟨67238, by norm_num⟩, p := 846851, hp := Block67072.hp846851, r := 258382, t := 676805, hrt := by decide, hc1 := Block67072.hc1846851, hpExp := Block67072.hpExp846851, ht := by decide },
  { original := ⟨67239, by norm_num⟩, p := 846869, hp := Block67072.hp846869, r := 762265, t := 787419, hrt := by decide, hc1 := Block67072.hc1846869, hpExp := Block67072.hpExp846869, ht := by decide },
  { original := ⟨67240, by norm_num⟩, p := 846871, hp := Block67072.hp846871, r := 420669, t := 344334, hrt := by decide, hc1 := Block67072.hc1846871, hpExp := Block67072.hpExp846871, ht := by decide },
  { original := ⟨67241, by norm_num⟩, p := 846877, hp := Block67072.hp846877, r := 48945, t := 796000, hrt := by decide, hc1 := Block67072.hc1846877, hpExp := Block67072.hpExp846877, ht := by decide },
  { original := ⟨67242, by norm_num⟩, p := 846877, hp := Block67072.hp846877, r := 569398, t := 426854, hrt := by decide, hc1 := Block67072.hc1846877, hpExp := Block67072.hpExp846877, ht := by decide },
  { original := ⟨67243, by norm_num⟩, p := 846877, hp := Block67072.hp846877, r := 702994, t := 470900, hrt := by decide, hc1 := Block67072.hc1846877, hpExp := Block67072.hpExp846877, ht := by decide },
  { original := ⟨67244, by norm_num⟩, p := 846913, hp := Block67072.hp846913, r := 302922, t := 283937, hrt := by decide, hc1 := Block67072.hc1846913, hpExp := Block67072.hpExp846913, ht := by decide },
  { original := ⟨67245, by norm_num⟩, p := 846931, hp := Block67072.hp846931, r := 745201, t := 689057, hrt := by decide, hc1 := Block67072.hc1846931, hpExp := Block67072.hpExp846931, ht := by decide },
  { original := ⟨67246, by norm_num⟩, p := 846943, hp := Block67072.hp846943, r := 20172, t := 128195, hrt := by decide, hc1 := Block67072.hc1846943, hpExp := Block67072.hpExp846943, ht := by decide },
  { original := ⟨67247, by norm_num⟩, p := 846943, hp := Block67072.hp846943, r := 84513, t := 499545, hrt := by decide, hc1 := Block67072.hc1846943, hpExp := Block67072.hpExp846943, ht := by decide },
  { original := ⟨67248, by norm_num⟩, p := 846943, hp := Block67072.hp846943, r := 507715, t := 219203, hrt := by decide, hc1 := Block67072.hc1846943, hpExp := Block67072.hpExp846943, ht := by decide },
  { original := ⟨67249, by norm_num⟩, p := 846953, hp := Block67072.hp846953, r := 395576, t := 717480, hrt := by decide, hc1 := Block67072.hc1846953, hpExp := Block67072.hpExp846953, ht := by decide },
  { original := ⟨67250, by norm_num⟩, p := 846961, hp := Block67072.hp846961, r := 648049, t := 316039, hrt := by decide, hc1 := Block67072.hc1846961, hpExp := Block67072.hpExp846961, ht := by decide },
  { original := ⟨67251, by norm_num⟩, p := 846973, hp := Block67072.hp846973, r := 7750, t := 220125, hrt := by decide, hc1 := Block67072.hc1846973, hpExp := Block67072.hpExp846973, ht := by decide },
  { original := ⟨67252, by norm_num⟩, p := 846977, hp := Block67072.hp846977, r := 230131, t := 130170, hrt := by decide, hc1 := Block67072.hc1846977, hpExp := Block67072.hpExp846977, ht := by decide },
  { original := ⟨67253, by norm_num⟩, p := 846977, hp := Block67072.hp846977, r := 637576, t := 196827, hrt := by decide, hc1 := Block67072.hc1846977, hpExp := Block67072.hpExp846977, ht := by decide },
  { original := ⟨67254, by norm_num⟩, p := 846977, hp := Block67072.hp846977, r := 763387, t := 519980, hrt := by decide, hc1 := Block67072.hc1846977, hpExp := Block67072.hpExp846977, ht := by decide },
  { original := ⟨67255, by norm_num⟩, p := 847009, hp := Block67072.hp847009, r := 617400, t := 247784, hrt := by decide, hc1 := Block67072.hc1847009, hpExp := Block67072.hpExp847009, ht := by decide },
  { original := ⟨67256, by norm_num⟩, p := 847031, hp := Block67072.hp847031, r := 237736, t := 22759, hrt := by decide, hc1 := Block67072.hc1847031, hpExp := Block67072.hpExp847031, ht := by decide },
  { original := ⟨67257, by norm_num⟩, p := 847037, hp := Block67072.hp847037, r := 569487, t := 668754, hrt := by decide, hc1 := Block67072.hc1847037, hpExp := Block67072.hpExp847037, ht := by decide },
  { original := ⟨67258, by norm_num⟩, p := 847043, hp := Block67072.hp847043, r := 459060, t := 273746, hrt := by decide, hc1 := Block67072.hc1847043, hpExp := Block67072.hpExp847043, ht := by decide },
  { original := ⟨67259, by norm_num⟩, p := 847051, hp := Block67072.hp847051, r := 731663, t := 196260, hrt := by decide, hc1 := Block67072.hc1847051, hpExp := Block67072.hpExp847051, ht := by decide },
  { original := ⟨67260, by norm_num⟩, p := 847073, hp := Block67072.hp847073, r := 676287, t := 551791, hrt := by decide, hc1 := Block67072.hc1847073, hpExp := Block67072.hpExp847073, ht := by decide },
  { original := ⟨67261, by norm_num⟩, p := 847103, hp := Block67072.hp847103, r := 591361, t := 423883, hrt := by decide, hc1 := Block67072.hc1847103, hpExp := Block67072.hpExp847103, ht := by decide },
  { original := ⟨67262, by norm_num⟩, p := 847129, hp := Block67072.hp847129, r := 157878, t := 318771, hrt := by decide, hc1 := Block67072.hc1847129, hpExp := Block67072.hpExp847129, ht := by decide },
  { original := ⟨67263, by norm_num⟩, p := 847139, hp := Block67072.hp847139, r := 756608, t := 570039, hrt := by decide, hc1 := Block67072.hc1847139, hpExp := Block67072.hpExp847139, ht := by decide },
  { original := ⟨67264, by norm_num⟩, p := 847151, hp := Block67072.hp847151, r := 522624, t := 8278, hrt := by decide, hc1 := Block67072.hc1847151, hpExp := Block67072.hpExp847151, ht := by decide },
  { original := ⟨67265, by norm_num⟩, p := 847193, hp := Block67072.hp847193, r := 293970, t := 690698, hrt := by decide, hc1 := Block67072.hc1847193, hpExp := Block67072.hpExp847193, ht := by decide },
  { original := ⟨67266, by norm_num⟩, p := 847193, hp := Block67072.hp847193, r := 370314, t := 350628, hrt := by decide, hc1 := Block67072.hc1847193, hpExp := Block67072.hpExp847193, ht := by decide },
  { original := ⟨67267, by norm_num⟩, p := 847193, hp := Block67072.hp847193, r := 776740, t := 653060, hrt := by decide, hc1 := Block67072.hc1847193, hpExp := Block67072.hpExp847193, ht := by decide },
  { original := ⟨67268, by norm_num⟩, p := 847201, hp := Block67072.hp847201, r := 697862, t := 23525, hrt := by decide, hc1 := Block67072.hc1847201, hpExp := Block67072.hpExp847201, ht := by decide },
  { original := ⟨67269, by norm_num⟩, p := 847219, hp := Block67072.hp847219, r := 85200, t := 157533, hrt := by decide, hc1 := Block67072.hc1847219, hpExp := Block67072.hpExp847219, ht := by decide },
  { original := ⟨67270, by norm_num⟩, p := 847237, hp := Block67072.hp847237, r := 90573, t := 24743, hrt := by decide, hc1 := Block67072.hc1847237, hpExp := Block67072.hpExp847237, ht := by decide },
  { original := ⟨67271, by norm_num⟩, p := 847237, hp := Block67072.hp847237, r := 290669, t := 544493, hrt := by decide, hc1 := Block67072.hc1847237, hpExp := Block67072.hpExp847237, ht := by decide },
  { original := ⟨67272, by norm_num⟩, p := 847237, hp := Block67072.hp847237, r := 592964, t := 278001, hrt := by decide, hc1 := Block67072.hc1847237, hpExp := Block67072.hpExp847237, ht := by decide },
  { original := ⟨67273, by norm_num⟩, p := 847247, hp := Block67072.hp847247, r := 706658, t := 628935, hrt := by decide, hc1 := Block67072.hc1847247, hpExp := Block67072.hpExp847247, ht := by decide },
  { original := ⟨67274, by norm_num⟩, p := 847271, hp := Block67072.hp847271, r := 349793, t := 546353, hrt := by decide, hc1 := Block67072.hc1847271, hpExp := Block67072.hpExp847271, ht := by decide },
  { original := ⟨67275, by norm_num⟩, p := 847277, hp := Block67072.hp847277, r := 308509, t := 608181, hrt := by decide, hc1 := Block67072.hc1847277, hpExp := Block67072.hpExp847277, ht := by decide },
  { original := ⟨67276, by norm_num⟩, p := 847279, hp := Block67072.hp847279, r := 525431, t := 331885, hrt := by decide, hc1 := Block67072.hc1847279, hpExp := Block67072.hpExp847279, ht := by decide },
  { original := ⟨67277, by norm_num⟩, p := 847283, hp := Block67072.hp847283, r := 154156, t := 37584, hrt := by decide, hc1 := Block67072.hc1847283, hpExp := Block67072.hpExp847283, ht := by decide },
  { original := ⟨67278, by norm_num⟩, p := 847309, hp := Block67072.hp847309, r := 142088, t := 192807, hrt := by decide, hc1 := Block67072.hc1847309, hpExp := Block67072.hpExp847309, ht := by decide },
  { original := ⟨67279, by norm_num⟩, p := 847309, hp := Block67072.hp847309, r := 314217, t := 33092, hrt := by decide, hc1 := Block67072.hc1847309, hpExp := Block67072.hpExp847309, ht := by decide },
  { original := ⟨67280, by norm_num⟩, p := 847309, hp := Block67072.hp847309, r := 393250, t := 621410, hrt := by decide, hc1 := Block67072.hc1847309, hpExp := Block67072.hpExp847309, ht := by decide },
  { original := ⟨67281, by norm_num⟩, p := 847321, hp := Block67072.hp847321, r := 463222, t := 6767, hrt := by decide, hc1 := Block67072.hc1847321, hpExp := Block67072.hpExp847321, ht := by decide },
  { original := ⟨67282, by norm_num⟩, p := 847339, hp := Block67072.hp847339, r := 655206, t := 339895, hrt := by decide, hc1 := Block67072.hc1847339, hpExp := Block67072.hpExp847339, ht := by decide },
  { original := ⟨67283, by norm_num⟩, p := 847367, hp := Block67072.hp847367, r := 247945, t := 502435, hrt := by decide, hc1 := Block67072.hc1847367, hpExp := Block67072.hpExp847367, ht := by decide },
  { original := ⟨67284, by norm_num⟩, p := 847367, hp := Block67072.hp847367, r := 300420, t := 385135, hrt := by decide, hc1 := Block67072.hc1847367, hpExp := Block67072.hpExp847367, ht := by decide },
  { original := ⟨67285, by norm_num⟩, p := 847367, hp := Block67072.hp847367, r := 657932, t := 807164, hrt := by decide, hc1 := Block67072.hc1847367, hpExp := Block67072.hpExp847367, ht := by decide },
  { original := ⟨67286, by norm_num⟩, p := 847393, hp := Block67072.hp847393, r := 119878, t := 292002, hrt := by decide, hc1 := Block67072.hc1847393, hpExp := Block67072.hpExp847393, ht := by decide },
  { original := ⟨67287, by norm_num⟩, p := 847423, hp := Block67072.hp847423, r := 524601, t := 685827, hrt := by decide, hc1 := Block67072.hc1847423, hpExp := Block67072.hpExp847423, ht := by decide },
  { original := ⟨67288, by norm_num⟩, p := 847493, hp := Block67072.hp847493, r := 565748, t := 16817, hrt := by decide, hc1 := Block67072.hc1847493, hpExp := Block67072.hpExp847493, ht := by decide },
  { original := ⟨67289, by norm_num⟩, p := 847499, hp := Block67072.hp847499, r := 257627, t := 749934, hrt := by decide, hc1 := Block67072.hc1847499, hpExp := Block67072.hpExp847499, ht := by decide },
  { original := ⟨67290, by norm_num⟩, p := 847507, hp := Block67072.hp847507, r := 564825, t := 73560, hrt := by decide, hc1 := Block67072.hc1847507, hpExp := Block67072.hpExp847507, ht := by decide },
  { original := ⟨67291, by norm_num⟩, p := 847519, hp := Block67072.hp847519, r := 767388, t := 356941, hrt := by decide, hc1 := Block67072.hc1847519, hpExp := Block67072.hpExp847519, ht := by decide },
  { original := ⟨67292, by norm_num⟩, p := 847537, hp := Block67072.hp847537, r := 269353, t := 762921, hrt := by decide, hc1 := Block67072.hc1847537, hpExp := Block67072.hpExp847537, ht := by decide },
  { original := ⟨67293, by norm_num⟩, p := 847537, hp := Block67072.hp847537, r := 490595, t := 838567, hrt := by decide, hc1 := Block67072.hc1847537, hpExp := Block67072.hpExp847537, ht := by decide },
  { original := ⟨67294, by norm_num⟩, p := 847537, hp := Block67072.hp847537, r := 531258, t := 93586, hrt := by decide, hc1 := Block67072.hc1847537, hpExp := Block67072.hpExp847537, ht := by decide },
  { original := ⟨67295, by norm_num⟩, p := 847577, hp := Block67072.hp847577, r := 734880, t := 831995, hrt := by decide, hc1 := Block67072.hc1847577, hpExp := Block67072.hpExp847577, ht := by decide },
  { original := ⟨67296, by norm_num⟩, p := 847601, hp := Block67072.hp847601, r := 640782, t := 739818, hrt := by decide, hc1 := Block67072.hc1847601, hpExp := Block67072.hpExp847601, ht := by decide },
  { original := ⟨67297, by norm_num⟩, p := 847621, hp := Block67072.hp847621, r := 418023, t := 800439, hrt := by decide, hc1 := Block67072.hc1847621, hpExp := Block67072.hpExp847621, ht := by decide },
  { original := ⟨67298, by norm_num⟩, p := 847657, hp := Block67072.hp847657, r := 107230, t := 349001, hrt := by decide, hc1 := Block67072.hc1847657, hpExp := Block67072.hpExp847657, ht := by decide },
  { original := ⟨67299, by norm_num⟩, p := 847657, hp := Block67072.hp847657, r := 668212, t := 178121, hrt := by decide, hc1 := Block67072.hc1847657, hpExp := Block67072.hpExp847657, ht := by decide },
  { original := ⟨67300, by norm_num⟩, p := 847657, hp := Block67072.hp847657, r := 777314, t := 320535, hrt := by decide, hc1 := Block67072.hc1847657, hpExp := Block67072.hpExp847657, ht := by decide },
  { original := ⟨67301, by norm_num⟩, p := 847663, hp := Block67072.hp847663, r := 132537, t := 398442, hrt := by decide, hc1 := Block67072.hc1847663, hpExp := Block67072.hpExp847663, ht := by decide },
  { original := ⟨67302, by norm_num⟩, p := 847673, hp := Block67072.hp847673, r := 88072, t := 591739, hrt := by decide, hc1 := Block67072.hc1847673, hpExp := Block67072.hpExp847673, ht := by decide },
  { original := ⟨67303, by norm_num⟩, p := 847687, hp := Block67072.hp847687, r := 758727, t := 265269, hrt := by decide, hc1 := Block67072.hc1847687, hpExp := Block67072.hpExp847687, ht := by decide },
  { original := ⟨67304, by norm_num⟩, p := 847727, hp := Block67072.hp847727, r := 265229, t := 330495, hrt := by decide, hc1 := Block67072.hc1847727, hpExp := Block67072.hpExp847727, ht := by decide },
  { original := ⟨67305, by norm_num⟩, p := 847727, hp := Block67072.hp847727, r := 280220, t := 593718, hrt := by decide, hc1 := Block67072.hc1847727, hpExp := Block67072.hpExp847727, ht := by decide },
  { original := ⟨67306, by norm_num⟩, p := 847727, hp := Block67072.hp847727, r := 516984, t := 771241, hrt := by decide, hc1 := Block67072.hc1847727, hpExp := Block67072.hpExp847727, ht := by decide },
  { original := ⟨67307, by norm_num⟩, p := 847741, hp := Block67072.hp847741, r := 280625, t := 322009, hrt := by decide, hc1 := Block67072.hc1847741, hpExp := Block67072.hpExp847741, ht := by decide },
  { original := ⟨67308, by norm_num⟩, p := 847787, hp := Block67072.hp847787, r := 461905, t := 703529, hrt := by decide, hc1 := Block67072.hc1847787, hpExp := Block67072.hpExp847787, ht := by decide },
  { original := ⟨67309, by norm_num⟩, p := 847787, hp := Block67072.hp847787, r := 577217, t := 473437, hrt := by decide, hc1 := Block67072.hc1847787, hpExp := Block67072.hpExp847787, ht := by decide },
  { original := ⟨67310, by norm_num⟩, p := 847787, hp := Block67072.hp847787, r := 844097, t := 518608, hrt := by decide, hc1 := Block67072.hc1847787, hpExp := Block67072.hpExp847787, ht := by decide },
  { original := ⟨67311, by norm_num⟩, p := 847813, hp := Block67072.hp847813, r := 833578, t := 142007, hrt := by decide, hc1 := Block67072.hc1847813, hpExp := Block67072.hpExp847813, ht := by decide },
  { original := ⟨67312, by norm_num⟩, p := 847817, hp := Block67072.hp847817, r := 99105, t := 62118, hrt := by decide, hc1 := Block67072.hc1847817, hpExp := Block67072.hpExp847817, ht := by decide },
  { original := ⟨67313, by norm_num⟩, p := 847817, hp := Block67072.hp847817, r := 154774, t := 650913, hrt := by decide, hc1 := Block67072.hc1847817, hpExp := Block67072.hpExp847817, ht := by decide },
  { original := ⟨67314, by norm_num⟩, p := 847817, hp := Block67072.hp847817, r := 189799, t := 134786, hrt := by decide, hc1 := Block67072.hc1847817, hpExp := Block67072.hpExp847817, ht := by decide },
  { original := ⟨67315, by norm_num⟩, p := 847853, hp := Block67072.hp847853, r := 141795, t := 790221, hrt := by decide, hc1 := Block67072.hc1847853, hpExp := Block67072.hpExp847853, ht := by decide },
  { original := ⟨67316, by norm_num⟩, p := 847871, hp := Block67072.hp847871, r := 604144, t := 298348, hrt := by decide, hc1 := Block67072.hc1847871, hpExp := Block67072.hpExp847871, ht := by decide },
  { original := ⟨67317, by norm_num⟩, p := 847883, hp := Block67072.hp847883, r := 272882, t := 773274, hrt := by decide, hc1 := Block67072.hc1847883, hpExp := Block67072.hpExp847883, ht := by decide },
  { original := ⟨67318, by norm_num⟩, p := 847901, hp := Block67072.hp847901, r := 351198, t := 52143, hrt := by decide, hc1 := Block67072.hc1847901, hpExp := Block67072.hpExp847901, ht := by decide },
  { original := ⟨67319, by norm_num⟩, p := 847919, hp := Block67072.hp847919, r := 432, t := 39907, hrt := by decide, hc1 := Block67072.hc1847919, hpExp := Block67072.hpExp847919, ht := by decide },
  { original := ⟨67320, by norm_num⟩, p := 847933, hp := Block67072.hp847933, r := 109065, t := 327191, hrt := by decide, hc1 := Block67072.hc1847933, hpExp := Block67072.hpExp847933, ht := by decide },
  { original := ⟨67321, by norm_num⟩, p := 847969, hp := Block67072.hp847969, r := 288755, t := 426074, hrt := by decide, hc1 := Block67072.hc1847969, hpExp := Block67072.hpExp847969, ht := by decide },
  { original := ⟨67322, by norm_num⟩, p := 847969, hp := Block67072.hp847969, r := 359620, t := 422240, hrt := by decide, hc1 := Block67072.hc1847969, hpExp := Block67072.hpExp847969, ht := by decide },
  { original := ⟨67323, by norm_num⟩, p := 847969, hp := Block67072.hp847969, r := 579584, t := 847624, hrt := by decide, hc1 := Block67072.hc1847969, hpExp := Block67072.hpExp847969, ht := by decide },
  { original := ⟨67324, by norm_num⟩, p := 847991, hp := Block67072.hp847991, r := 743149, t := 106656, hrt := by decide, hc1 := Block67072.hc1847991, hpExp := Block67072.hpExp847991, ht := by decide },
  { original := ⟨67325, by norm_num⟩, p := 848017, hp := Block67072.hp848017, r := 319370, t := 496969, hrt := by decide, hc1 := Block67072.hc1848017, hpExp := Block67072.hpExp848017, ht := by decide },
  { original := ⟨67326, by norm_num⟩, p := 848017, hp := Block67072.hp848017, r := 540191, t := 828028, hrt := by decide, hc1 := Block67072.hc1848017, hpExp := Block67072.hpExp848017, ht := by decide },
  { original := ⟨67327, by norm_num⟩, p := 848017, hp := Block67072.hp848017, r := 789361, t := 371037, hrt := by decide, hc1 := Block67072.hc1848017, hpExp := Block67072.hpExp848017, ht := by decide },
  { original := ⟨67328, by norm_num⟩, p := 848051, hp := Block67072.hp848051, r := 200472, t := 318765, hrt := by decide, hc1 := Block67072.hc1848051, hpExp := Block67072.hpExp848051, ht := by decide },
  { original := ⟨67329, by norm_num⟩, p := 848087, hp := Block67072.hp848087, r := 268237, t := 349256, hrt := by decide, hc1 := Block67072.hc1848087, hpExp := Block67072.hpExp848087, ht := by decide },
  { original := ⟨67330, by norm_num⟩, p := 848119, hp := Block67072.hp848119, r := 47625, t := 440512, hrt := by decide, hc1 := Block67072.hc1848119, hpExp := Block67072.hpExp848119, ht := by decide },
  { original := ⟨67331, by norm_num⟩, p := 848119, hp := Block67072.hp848119, r := 319863, t := 827430, hrt := by decide, hc1 := Block67072.hc1848119, hpExp := Block67072.hpExp848119, ht := by decide },
  { original := ⟨67332, by norm_num⟩, p := 848119, hp := Block67072.hp848119, r := 717980, t := 428296, hrt := by decide, hc1 := Block67072.hc1848119, hpExp := Block67072.hpExp848119, ht := by decide },
  { original := ⟨67333, by norm_num⟩, p := 848123, hp := Block67072.hp848123, r := 430554, t := 437490, hrt := by decide, hc1 := Block67072.hc1848123, hpExp := Block67072.hpExp848123, ht := by decide },
  { original := ⟨67334, by norm_num⟩, p := 848131, hp := Block67072.hp848131, r := 409681, t := 736142, hrt := by decide, hc1 := Block67072.hc1848131, hpExp := Block67072.hpExp848131, ht := by decide },
  { original := ⟨67335, by norm_num⟩, p := 848149, hp := Block67072.hp848149, r := 354288, t := 783235, hrt := by decide, hc1 := Block67072.hc1848149, hpExp := Block67072.hpExp848149, ht := by decide },
  { original := ⟨67336, by norm_num⟩, p := 848149, hp := Block67072.hp848149, r := 609152, t := 396861, hrt := by decide, hc1 := Block67072.hc1848149, hpExp := Block67072.hpExp848149, ht := by decide },
  { original := ⟨67337, by norm_num⟩, p := 848149, hp := Block67072.hp848149, r := 790271, t := 516202, hrt := by decide, hc1 := Block67072.hc1848149, hpExp := Block67072.hpExp848149, ht := by decide },
  { original := ⟨67338, by norm_num⟩, p := 848173, hp := Block67072.hp848173, r := 278117, t := 584933, hrt := by decide, hc1 := Block67072.hc1848173, hpExp := Block67072.hpExp848173, ht := by decide },
  { original := ⟨67339, by norm_num⟩, p := 848173, hp := Block67072.hp848173, r := 703778, t := 145233, hrt := by decide, hc1 := Block67072.hc1848173, hpExp := Block67072.hpExp848173, ht := by decide },
  { original := ⟨67340, by norm_num⟩, p := 848173, hp := Block67072.hp848173, r := 723418, t := 118007, hrt := by decide, hc1 := Block67072.hc1848173, hpExp := Block67072.hpExp848173, ht := by decide },
  { original := ⟨67341, by norm_num⟩, p := 848203, hp := Block67072.hp848203, r := 336345, t := 572895, hrt := by decide, hc1 := Block67072.hc1848203, hpExp := Block67072.hpExp848203, ht := by decide },
  { original := ⟨67342, by norm_num⟩, p := 848203, hp := Block67072.hp848203, r := 665733, t := 741582, hrt := by decide, hc1 := Block67072.hc1848203, hpExp := Block67072.hpExp848203, ht := by decide },
  { original := ⟨67343, by norm_num⟩, p := 848203, hp := Block67072.hp848203, r := 789467, t := 381929, hrt := by decide, hc1 := Block67072.hc1848203, hpExp := Block67072.hpExp848203, ht := by decide },
  { original := ⟨67344, by norm_num⟩, p := 848213, hp := Block67072.hp848213, r := 699632, t := 374766, hrt := by decide, hc1 := Block67072.hc1848213, hpExp := Block67072.hpExp848213, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime67072 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert67072 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert67072_original : CertSeq 67072 cert67072 := by intro i; fin_cases i <;> rfl

theorem cert67072_rawRoot (i : Fin 256) : rawEval (cert67072 i).p (cert67072 i).r = 0 := by
  exact cert_rawRoot (cert67072 i)

@[simp] theorem prime67072_absNorm (i : Fin 256) :
    (prime67072 i).asIdeal.absNorm = (cert67072 i).p := by
  simp [prime67072]

@[simp] theorem prime67072_inertiaDeg (i : Fin 256) :
    (prime67072 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime67072]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert67072_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert67072_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime67072_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime67072_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
