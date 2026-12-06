import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block50688
theorem hp622879 : Nat.Prime 622879 := by norm_num
theorem hc1622879 : (K28Cubic.c1 : ZMod 622879) ≠ 0 := by decide
theorem hpExp622879 : ¬ 622879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622889 : Nat.Prime 622889 := by norm_num
theorem hc1622889 : (K28Cubic.c1 : ZMod 622889) ≠ 0 := by decide
theorem hpExp622889 : ¬ 622889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622901 : Nat.Prime 622901 := by norm_num
theorem hc1622901 : (K28Cubic.c1 : ZMod 622901) ≠ 0 := by decide
theorem hpExp622901 : ¬ 622901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp622927 : Nat.Prime 622927 := by norm_num
theorem hc1622927 : (K28Cubic.c1 : ZMod 622927) ≠ 0 := by decide
theorem hpExp622927 : ¬ 622927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 622927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623017 : Nat.Prime 623017 := by norm_num
theorem hc1623017 : (K28Cubic.c1 : ZMod 623017) ≠ 0 := by decide
theorem hpExp623017 : ¬ 623017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623041 : Nat.Prime 623041 := by norm_num
theorem hc1623041 : (K28Cubic.c1 : ZMod 623041) ≠ 0 := by decide
theorem hpExp623041 : ¬ 623041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623059 : Nat.Prime 623059 := by norm_num
theorem hc1623059 : (K28Cubic.c1 : ZMod 623059) ≠ 0 := by decide
theorem hpExp623059 : ¬ 623059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623071 : Nat.Prime 623071 := by norm_num
theorem hc1623071 : (K28Cubic.c1 : ZMod 623071) ≠ 0 := by decide
theorem hpExp623071 : ¬ 623071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623107 : Nat.Prime 623107 := by norm_num
theorem hc1623107 : (K28Cubic.c1 : ZMod 623107) ≠ 0 := by decide
theorem hpExp623107 : ¬ 623107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623261 : Nat.Prime 623261 := by norm_num
theorem hc1623261 : (K28Cubic.c1 : ZMod 623261) ≠ 0 := by decide
theorem hpExp623261 : ¬ 623261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623269 : Nat.Prime 623269 := by norm_num
theorem hc1623269 : (K28Cubic.c1 : ZMod 623269) ≠ 0 := by decide
theorem hpExp623269 : ¬ 623269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623281 : Nat.Prime 623281 := by norm_num
theorem hc1623281 : (K28Cubic.c1 : ZMod 623281) ≠ 0 := by decide
theorem hpExp623281 : ¬ 623281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623291 : Nat.Prime 623291 := by norm_num
theorem hc1623291 : (K28Cubic.c1 : ZMod 623291) ≠ 0 := by decide
theorem hpExp623291 : ¬ 623291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623299 : Nat.Prime 623299 := by norm_num
theorem hc1623299 : (K28Cubic.c1 : ZMod 623299) ≠ 0 := by decide
theorem hpExp623299 : ¬ 623299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623303 : Nat.Prime 623303 := by norm_num
theorem hc1623303 : (K28Cubic.c1 : ZMod 623303) ≠ 0 := by decide
theorem hpExp623303 : ¬ 623303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623327 : Nat.Prime 623327 := by norm_num
theorem hc1623327 : (K28Cubic.c1 : ZMod 623327) ≠ 0 := by decide
theorem hpExp623327 : ¬ 623327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623341 : Nat.Prime 623341 := by norm_num
theorem hc1623341 : (K28Cubic.c1 : ZMod 623341) ≠ 0 := by decide
theorem hpExp623341 : ¬ 623341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623351 : Nat.Prime 623351 := by norm_num
theorem hc1623351 : (K28Cubic.c1 : ZMod 623351) ≠ 0 := by decide
theorem hpExp623351 : ¬ 623351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623353 : Nat.Prime 623353 := by norm_num
theorem hc1623353 : (K28Cubic.c1 : ZMod 623353) ≠ 0 := by decide
theorem hpExp623353 : ¬ 623353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623383 : Nat.Prime 623383 := by norm_num
theorem hc1623383 : (K28Cubic.c1 : ZMod 623383) ≠ 0 := by decide
theorem hpExp623383 : ¬ 623383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623393 : Nat.Prime 623393 := by norm_num
theorem hc1623393 : (K28Cubic.c1 : ZMod 623393) ≠ 0 := by decide
theorem hpExp623393 : ¬ 623393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623417 : Nat.Prime 623417 := by norm_num
theorem hc1623417 : (K28Cubic.c1 : ZMod 623417) ≠ 0 := by decide
theorem hpExp623417 : ¬ 623417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623431 : Nat.Prime 623431 := by norm_num
theorem hc1623431 : (K28Cubic.c1 : ZMod 623431) ≠ 0 := by decide
theorem hpExp623431 : ¬ 623431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623437 : Nat.Prime 623437 := by norm_num
theorem hc1623437 : (K28Cubic.c1 : ZMod 623437) ≠ 0 := by decide
theorem hpExp623437 : ¬ 623437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623477 : Nat.Prime 623477 := by norm_num
theorem hc1623477 : (K28Cubic.c1 : ZMod 623477) ≠ 0 := by decide
theorem hpExp623477 : ¬ 623477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623521 : Nat.Prime 623521 := by norm_num
theorem hc1623521 : (K28Cubic.c1 : ZMod 623521) ≠ 0 := by decide
theorem hpExp623521 : ¬ 623521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623537 : Nat.Prime 623537 := by norm_num
theorem hc1623537 : (K28Cubic.c1 : ZMod 623537) ≠ 0 := by decide
theorem hpExp623537 : ¬ 623537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623563 : Nat.Prime 623563 := by norm_num
theorem hc1623563 : (K28Cubic.c1 : ZMod 623563) ≠ 0 := by decide
theorem hpExp623563 : ¬ 623563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623591 : Nat.Prime 623591 := by norm_num
theorem hc1623591 : (K28Cubic.c1 : ZMod 623591) ≠ 0 := by decide
theorem hpExp623591 : ¬ 623591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623617 : Nat.Prime 623617 := by norm_num
theorem hc1623617 : (K28Cubic.c1 : ZMod 623617) ≠ 0 := by decide
theorem hpExp623617 : ¬ 623617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623621 : Nat.Prime 623621 := by norm_num
theorem hc1623621 : (K28Cubic.c1 : ZMod 623621) ≠ 0 := by decide
theorem hpExp623621 : ¬ 623621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623633 : Nat.Prime 623633 := by norm_num
theorem hc1623633 : (K28Cubic.c1 : ZMod 623633) ≠ 0 := by decide
theorem hpExp623633 : ¬ 623633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623671 : Nat.Prime 623671 := by norm_num
theorem hc1623671 : (K28Cubic.c1 : ZMod 623671) ≠ 0 := by decide
theorem hpExp623671 : ¬ 623671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623677 : Nat.Prime 623677 := by norm_num
theorem hc1623677 : (K28Cubic.c1 : ZMod 623677) ≠ 0 := by decide
theorem hpExp623677 : ¬ 623677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623681 : Nat.Prime 623681 := by norm_num
theorem hc1623681 : (K28Cubic.c1 : ZMod 623681) ≠ 0 := by decide
theorem hpExp623681 : ¬ 623681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623683 : Nat.Prime 623683 := by norm_num
theorem hc1623683 : (K28Cubic.c1 : ZMod 623683) ≠ 0 := by decide
theorem hpExp623683 : ¬ 623683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623717 : Nat.Prime 623717 := by norm_num
theorem hc1623717 : (K28Cubic.c1 : ZMod 623717) ≠ 0 := by decide
theorem hpExp623717 : ¬ 623717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623723 : Nat.Prime 623723 := by norm_num
theorem hc1623723 : (K28Cubic.c1 : ZMod 623723) ≠ 0 := by decide
theorem hpExp623723 : ¬ 623723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623729 : Nat.Prime 623729 := by norm_num
theorem hc1623729 : (K28Cubic.c1 : ZMod 623729) ≠ 0 := by decide
theorem hpExp623729 : ¬ 623729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623759 : Nat.Prime 623759 := by norm_num
theorem hc1623759 : (K28Cubic.c1 : ZMod 623759) ≠ 0 := by decide
theorem hpExp623759 : ¬ 623759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623771 : Nat.Prime 623771 := by norm_num
theorem hc1623771 : (K28Cubic.c1 : ZMod 623771) ≠ 0 := by decide
theorem hpExp623771 : ¬ 623771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623839 : Nat.Prime 623839 := by norm_num
theorem hc1623839 : (K28Cubic.c1 : ZMod 623839) ≠ 0 := by decide
theorem hpExp623839 : ¬ 623839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623867 : Nat.Prime 623867 := by norm_num
theorem hc1623867 : (K28Cubic.c1 : ZMod 623867) ≠ 0 := by decide
theorem hpExp623867 : ¬ 623867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623869 : Nat.Prime 623869 := by norm_num
theorem hc1623869 : (K28Cubic.c1 : ZMod 623869) ≠ 0 := by decide
theorem hpExp623869 : ¬ 623869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623879 : Nat.Prime 623879 := by norm_num
theorem hc1623879 : (K28Cubic.c1 : ZMod 623879) ≠ 0 := by decide
theorem hpExp623879 : ¬ 623879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623881 : Nat.Prime 623881 := by norm_num
theorem hc1623881 : (K28Cubic.c1 : ZMod 623881) ≠ 0 := by decide
theorem hpExp623881 : ¬ 623881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623893 : Nat.Prime 623893 := by norm_num
theorem hc1623893 : (K28Cubic.c1 : ZMod 623893) ≠ 0 := by decide
theorem hpExp623893 : ¬ 623893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623933 : Nat.Prime 623933 := by norm_num
theorem hc1623933 : (K28Cubic.c1 : ZMod 623933) ≠ 0 := by decide
theorem hpExp623933 : ¬ 623933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623957 : Nat.Prime 623957 := by norm_num
theorem hc1623957 : (K28Cubic.c1 : ZMod 623957) ≠ 0 := by decide
theorem hpExp623957 : ¬ 623957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623963 : Nat.Prime 623963 := by norm_num
theorem hc1623963 : (K28Cubic.c1 : ZMod 623963) ≠ 0 := by decide
theorem hpExp623963 : ¬ 623963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623977 : Nat.Prime 623977 := by norm_num
theorem hc1623977 : (K28Cubic.c1 : ZMod 623977) ≠ 0 := by decide
theorem hpExp623977 : ¬ 623977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623983 : Nat.Prime 623983 := by norm_num
theorem hc1623983 : (K28Cubic.c1 : ZMod 623983) ≠ 0 := by decide
theorem hpExp623983 : ¬ 623983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp623989 : Nat.Prime 623989 := by norm_num
theorem hc1623989 : (K28Cubic.c1 : ZMod 623989) ≠ 0 := by decide
theorem hpExp623989 : ¬ 623989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 623989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624007 : Nat.Prime 624007 := by norm_num
theorem hc1624007 : (K28Cubic.c1 : ZMod 624007) ≠ 0 := by decide
theorem hpExp624007 : ¬ 624007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624031 : Nat.Prime 624031 := by norm_num
theorem hc1624031 : (K28Cubic.c1 : ZMod 624031) ≠ 0 := by decide
theorem hpExp624031 : ¬ 624031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624037 : Nat.Prime 624037 := by norm_num
theorem hc1624037 : (K28Cubic.c1 : ZMod 624037) ≠ 0 := by decide
theorem hpExp624037 : ¬ 624037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624047 : Nat.Prime 624047 := by norm_num
theorem hc1624047 : (K28Cubic.c1 : ZMod 624047) ≠ 0 := by decide
theorem hpExp624047 : ¬ 624047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624049 : Nat.Prime 624049 := by norm_num
theorem hc1624049 : (K28Cubic.c1 : ZMod 624049) ≠ 0 := by decide
theorem hpExp624049 : ¬ 624049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624067 : Nat.Prime 624067 := by norm_num
theorem hc1624067 : (K28Cubic.c1 : ZMod 624067) ≠ 0 := by decide
theorem hpExp624067 : ¬ 624067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624097 : Nat.Prime 624097 := by norm_num
theorem hc1624097 : (K28Cubic.c1 : ZMod 624097) ≠ 0 := by decide
theorem hpExp624097 : ¬ 624097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624119 : Nat.Prime 624119 := by norm_num
theorem hc1624119 : (K28Cubic.c1 : ZMod 624119) ≠ 0 := by decide
theorem hpExp624119 : ¬ 624119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624139 : Nat.Prime 624139 := by norm_num
theorem hc1624139 : (K28Cubic.c1 : ZMod 624139) ≠ 0 := by decide
theorem hpExp624139 : ¬ 624139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624149 : Nat.Prime 624149 := by norm_num
theorem hc1624149 : (K28Cubic.c1 : ZMod 624149) ≠ 0 := by decide
theorem hpExp624149 : ¬ 624149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624209 : Nat.Prime 624209 := by norm_num
theorem hc1624209 : (K28Cubic.c1 : ZMod 624209) ≠ 0 := by decide
theorem hpExp624209 : ¬ 624209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624229 : Nat.Prime 624229 := by norm_num
theorem hc1624229 : (K28Cubic.c1 : ZMod 624229) ≠ 0 := by decide
theorem hpExp624229 : ¬ 624229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624233 : Nat.Prime 624233 := by norm_num
theorem hc1624233 : (K28Cubic.c1 : ZMod 624233) ≠ 0 := by decide
theorem hpExp624233 : ¬ 624233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624241 : Nat.Prime 624241 := by norm_num
theorem hc1624241 : (K28Cubic.c1 : ZMod 624241) ≠ 0 := by decide
theorem hpExp624241 : ¬ 624241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624251 : Nat.Prime 624251 := by norm_num
theorem hc1624251 : (K28Cubic.c1 : ZMod 624251) ≠ 0 := by decide
theorem hpExp624251 : ¬ 624251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624259 : Nat.Prime 624259 := by norm_num
theorem hc1624259 : (K28Cubic.c1 : ZMod 624259) ≠ 0 := by decide
theorem hpExp624259 : ¬ 624259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624311 : Nat.Prime 624311 := by norm_num
theorem hc1624311 : (K28Cubic.c1 : ZMod 624311) ≠ 0 := by decide
theorem hpExp624311 : ¬ 624311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624313 : Nat.Prime 624313 := by norm_num
theorem hc1624313 : (K28Cubic.c1 : ZMod 624313) ≠ 0 := by decide
theorem hpExp624313 : ¬ 624313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624331 : Nat.Prime 624331 := by norm_num
theorem hc1624331 : (K28Cubic.c1 : ZMod 624331) ≠ 0 := by decide
theorem hpExp624331 : ¬ 624331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624347 : Nat.Prime 624347 := by norm_num
theorem hc1624347 : (K28Cubic.c1 : ZMod 624347) ≠ 0 := by decide
theorem hpExp624347 : ¬ 624347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624391 : Nat.Prime 624391 := by norm_num
theorem hc1624391 : (K28Cubic.c1 : ZMod 624391) ≠ 0 := by decide
theorem hpExp624391 : ¬ 624391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624401 : Nat.Prime 624401 := by norm_num
theorem hc1624401 : (K28Cubic.c1 : ZMod 624401) ≠ 0 := by decide
theorem hpExp624401 : ¬ 624401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624419 : Nat.Prime 624419 := by norm_num
theorem hc1624419 : (K28Cubic.c1 : ZMod 624419) ≠ 0 := by decide
theorem hpExp624419 : ¬ 624419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624443 : Nat.Prime 624443 := by norm_num
theorem hc1624443 : (K28Cubic.c1 : ZMod 624443) ≠ 0 := by decide
theorem hpExp624443 : ¬ 624443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624467 : Nat.Prime 624467 := by norm_num
theorem hc1624467 : (K28Cubic.c1 : ZMod 624467) ≠ 0 := by decide
theorem hpExp624467 : ¬ 624467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624469 : Nat.Prime 624469 := by norm_num
theorem hc1624469 : (K28Cubic.c1 : ZMod 624469) ≠ 0 := by decide
theorem hpExp624469 : ¬ 624469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624479 : Nat.Prime 624479 := by norm_num
theorem hc1624479 : (K28Cubic.c1 : ZMod 624479) ≠ 0 := by decide
theorem hpExp624479 : ¬ 624479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624497 : Nat.Prime 624497 := by norm_num
theorem hc1624497 : (K28Cubic.c1 : ZMod 624497) ≠ 0 := by decide
theorem hpExp624497 : ¬ 624497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624517 : Nat.Prime 624517 := by norm_num
theorem hc1624517 : (K28Cubic.c1 : ZMod 624517) ≠ 0 := by decide
theorem hpExp624517 : ¬ 624517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624539 : Nat.Prime 624539 := by norm_num
theorem hc1624539 : (K28Cubic.c1 : ZMod 624539) ≠ 0 := by decide
theorem hpExp624539 : ¬ 624539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624541 : Nat.Prime 624541 := by norm_num
theorem hc1624541 : (K28Cubic.c1 : ZMod 624541) ≠ 0 := by decide
theorem hpExp624541 : ¬ 624541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624593 : Nat.Prime 624593 := by norm_num
theorem hc1624593 : (K28Cubic.c1 : ZMod 624593) ≠ 0 := by decide
theorem hpExp624593 : ¬ 624593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624599 : Nat.Prime 624599 := by norm_num
theorem hc1624599 : (K28Cubic.c1 : ZMod 624599) ≠ 0 := by decide
theorem hpExp624599 : ¬ 624599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624607 : Nat.Prime 624607 := by norm_num
theorem hc1624607 : (K28Cubic.c1 : ZMod 624607) ≠ 0 := by decide
theorem hpExp624607 : ¬ 624607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624649 : Nat.Prime 624649 := by norm_num
theorem hc1624649 : (K28Cubic.c1 : ZMod 624649) ≠ 0 := by decide
theorem hpExp624649 : ¬ 624649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624683 : Nat.Prime 624683 := by norm_num
theorem hc1624683 : (K28Cubic.c1 : ZMod 624683) ≠ 0 := by decide
theorem hpExp624683 : ¬ 624683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624731 : Nat.Prime 624731 := by norm_num
theorem hc1624731 : (K28Cubic.c1 : ZMod 624731) ≠ 0 := by decide
theorem hpExp624731 : ¬ 624731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624763 : Nat.Prime 624763 := by norm_num
theorem hc1624763 : (K28Cubic.c1 : ZMod 624763) ≠ 0 := by decide
theorem hpExp624763 : ¬ 624763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624769 : Nat.Prime 624769 := by norm_num
theorem hc1624769 : (K28Cubic.c1 : ZMod 624769) ≠ 0 := by decide
theorem hpExp624769 : ¬ 624769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624787 : Nat.Prime 624787 := by norm_num
theorem hc1624787 : (K28Cubic.c1 : ZMod 624787) ≠ 0 := by decide
theorem hpExp624787 : ¬ 624787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624791 : Nat.Prime 624791 := by norm_num
theorem hc1624791 : (K28Cubic.c1 : ZMod 624791) ≠ 0 := by decide
theorem hpExp624791 : ¬ 624791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624809 : Nat.Prime 624809 := by norm_num
theorem hc1624809 : (K28Cubic.c1 : ZMod 624809) ≠ 0 := by decide
theorem hpExp624809 : ¬ 624809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624829 : Nat.Prime 624829 := by norm_num
theorem hc1624829 : (K28Cubic.c1 : ZMod 624829) ≠ 0 := by decide
theorem hpExp624829 : ¬ 624829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624851 : Nat.Prime 624851 := by norm_num
theorem hc1624851 : (K28Cubic.c1 : ZMod 624851) ≠ 0 := by decide
theorem hpExp624851 : ¬ 624851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624859 : Nat.Prime 624859 := by norm_num
theorem hc1624859 : (K28Cubic.c1 : ZMod 624859) ≠ 0 := by decide
theorem hpExp624859 : ¬ 624859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624917 : Nat.Prime 624917 := by norm_num
theorem hc1624917 : (K28Cubic.c1 : ZMod 624917) ≠ 0 := by decide
theorem hpExp624917 : ¬ 624917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624961 : Nat.Prime 624961 := by norm_num
theorem hc1624961 : (K28Cubic.c1 : ZMod 624961) ≠ 0 := by decide
theorem hpExp624961 : ¬ 624961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp624997 : Nat.Prime 624997 := by norm_num
theorem hc1624997 : (K28Cubic.c1 : ZMod 624997) ≠ 0 := by decide
theorem hpExp624997 : ¬ 624997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 624997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625007 : Nat.Prime 625007 := by norm_num
theorem hc1625007 : (K28Cubic.c1 : ZMod 625007) ≠ 0 := by decide
theorem hpExp625007 : ¬ 625007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625057 : Nat.Prime 625057 := by norm_num
theorem hc1625057 : (K28Cubic.c1 : ZMod 625057) ≠ 0 := by decide
theorem hpExp625057 : ¬ 625057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625063 : Nat.Prime 625063 := by norm_num
theorem hc1625063 : (K28Cubic.c1 : ZMod 625063) ≠ 0 := by decide
theorem hpExp625063 : ¬ 625063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625087 : Nat.Prime 625087 := by norm_num
theorem hc1625087 : (K28Cubic.c1 : ZMod 625087) ≠ 0 := by decide
theorem hpExp625087 : ¬ 625087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625103 : Nat.Prime 625103 := by norm_num
theorem hc1625103 : (K28Cubic.c1 : ZMod 625103) ≠ 0 := by decide
theorem hpExp625103 : ¬ 625103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625111 : Nat.Prime 625111 := by norm_num
theorem hc1625111 : (K28Cubic.c1 : ZMod 625111) ≠ 0 := by decide
theorem hpExp625111 : ¬ 625111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625129 : Nat.Prime 625129 := by norm_num
theorem hc1625129 : (K28Cubic.c1 : ZMod 625129) ≠ 0 := by decide
theorem hpExp625129 : ¬ 625129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625133 : Nat.Prime 625133 := by norm_num
theorem hc1625133 : (K28Cubic.c1 : ZMod 625133) ≠ 0 := by decide
theorem hpExp625133 : ¬ 625133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625169 : Nat.Prime 625169 := by norm_num
theorem hc1625169 : (K28Cubic.c1 : ZMod 625169) ≠ 0 := by decide
theorem hpExp625169 : ¬ 625169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625171 : Nat.Prime 625171 := by norm_num
theorem hc1625171 : (K28Cubic.c1 : ZMod 625171) ≠ 0 := by decide
theorem hpExp625171 : ¬ 625171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625181 : Nat.Prime 625181 := by norm_num
theorem hc1625181 : (K28Cubic.c1 : ZMod 625181) ≠ 0 := by decide
theorem hpExp625181 : ¬ 625181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625187 : Nat.Prime 625187 := by norm_num
theorem hc1625187 : (K28Cubic.c1 : ZMod 625187) ≠ 0 := by decide
theorem hpExp625187 : ¬ 625187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625199 : Nat.Prime 625199 := by norm_num
theorem hc1625199 : (K28Cubic.c1 : ZMod 625199) ≠ 0 := by decide
theorem hpExp625199 : ¬ 625199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625213 : Nat.Prime 625213 := by norm_num
theorem hc1625213 : (K28Cubic.c1 : ZMod 625213) ≠ 0 := by decide
theorem hpExp625213 : ¬ 625213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625237 : Nat.Prime 625237 := by norm_num
theorem hc1625237 : (K28Cubic.c1 : ZMod 625237) ≠ 0 := by decide
theorem hpExp625237 : ¬ 625237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625253 : Nat.Prime 625253 := by norm_num
theorem hc1625253 : (K28Cubic.c1 : ZMod 625253) ≠ 0 := by decide
theorem hpExp625253 : ¬ 625253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625267 : Nat.Prime 625267 := by norm_num
theorem hc1625267 : (K28Cubic.c1 : ZMod 625267) ≠ 0 := by decide
theorem hpExp625267 : ¬ 625267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625283 : Nat.Prime 625283 := by norm_num
theorem hc1625283 : (K28Cubic.c1 : ZMod 625283) ≠ 0 := by decide
theorem hpExp625283 : ¬ 625283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625307 : Nat.Prime 625307 := by norm_num
theorem hc1625307 : (K28Cubic.c1 : ZMod 625307) ≠ 0 := by decide
theorem hpExp625307 : ¬ 625307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625319 : Nat.Prime 625319 := by norm_num
theorem hc1625319 : (K28Cubic.c1 : ZMod 625319) ≠ 0 := by decide
theorem hpExp625319 : ¬ 625319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625369 : Nat.Prime 625369 := by norm_num
theorem hc1625369 : (K28Cubic.c1 : ZMod 625369) ≠ 0 := by decide
theorem hpExp625369 : ¬ 625369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625397 : Nat.Prime 625397 := by norm_num
theorem hc1625397 : (K28Cubic.c1 : ZMod 625397) ≠ 0 := by decide
theorem hpExp625397 : ¬ 625397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625409 : Nat.Prime 625409 := by norm_num
theorem hc1625409 : (K28Cubic.c1 : ZMod 625409) ≠ 0 := by decide
theorem hpExp625409 : ¬ 625409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625489 : Nat.Prime 625489 := by norm_num
theorem hc1625489 : (K28Cubic.c1 : ZMod 625489) ≠ 0 := by decide
theorem hpExp625489 : ¬ 625489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625507 : Nat.Prime 625507 := by norm_num
theorem hc1625507 : (K28Cubic.c1 : ZMod 625507) ≠ 0 := by decide
theorem hpExp625507 : ¬ 625507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625517 : Nat.Prime 625517 := by norm_num
theorem hc1625517 : (K28Cubic.c1 : ZMod 625517) ≠ 0 := by decide
theorem hpExp625517 : ¬ 625517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625529 : Nat.Prime 625529 := by norm_num
theorem hc1625529 : (K28Cubic.c1 : ZMod 625529) ≠ 0 := by decide
theorem hpExp625529 : ¬ 625529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625589 : Nat.Prime 625589 := by norm_num
theorem hc1625589 : (K28Cubic.c1 : ZMod 625589) ≠ 0 := by decide
theorem hpExp625589 : ¬ 625589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625591 : Nat.Prime 625591 := by norm_num
theorem hc1625591 : (K28Cubic.c1 : ZMod 625591) ≠ 0 := by decide
theorem hpExp625591 : ¬ 625591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625631 : Nat.Prime 625631 := by norm_num
theorem hc1625631 : (K28Cubic.c1 : ZMod 625631) ≠ 0 := by decide
theorem hpExp625631 : ¬ 625631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625643 : Nat.Prime 625643 := by norm_num
theorem hc1625643 : (K28Cubic.c1 : ZMod 625643) ≠ 0 := by decide
theorem hpExp625643 : ¬ 625643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625657 : Nat.Prime 625657 := by norm_num
theorem hc1625657 : (K28Cubic.c1 : ZMod 625657) ≠ 0 := by decide
theorem hpExp625657 : ¬ 625657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625661 : Nat.Prime 625661 := by norm_num
theorem hc1625661 : (K28Cubic.c1 : ZMod 625661) ≠ 0 := by decide
theorem hpExp625661 : ¬ 625661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625663 : Nat.Prime 625663 := by norm_num
theorem hc1625663 : (K28Cubic.c1 : ZMod 625663) ≠ 0 := by decide
theorem hpExp625663 : ¬ 625663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625697 : Nat.Prime 625697 := by norm_num
theorem hc1625697 : (K28Cubic.c1 : ZMod 625697) ≠ 0 := by decide
theorem hpExp625697 : ¬ 625697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625699 : Nat.Prime 625699 := by norm_num
theorem hc1625699 : (K28Cubic.c1 : ZMod 625699) ≠ 0 := by decide
theorem hpExp625699 : ¬ 625699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625763 : Nat.Prime 625763 := by norm_num
theorem hc1625763 : (K28Cubic.c1 : ZMod 625763) ≠ 0 := by decide
theorem hpExp625763 : ¬ 625763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625789 : Nat.Prime 625789 := by norm_num
theorem hc1625789 : (K28Cubic.c1 : ZMod 625789) ≠ 0 := by decide
theorem hpExp625789 : ¬ 625789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625811 : Nat.Prime 625811 := by norm_num
theorem hc1625811 : (K28Cubic.c1 : ZMod 625811) ≠ 0 := by decide
theorem hpExp625811 : ¬ 625811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625819 : Nat.Prime 625819 := by norm_num
theorem hc1625819 : (K28Cubic.c1 : ZMod 625819) ≠ 0 := by decide
theorem hpExp625819 : ¬ 625819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625831 : Nat.Prime 625831 := by norm_num
theorem hc1625831 : (K28Cubic.c1 : ZMod 625831) ≠ 0 := by decide
theorem hpExp625831 : ¬ 625831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625837 : Nat.Prime 625837 := by norm_num
theorem hc1625837 : (K28Cubic.c1 : ZMod 625837) ≠ 0 := by decide
theorem hpExp625837 : ¬ 625837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625861 : Nat.Prime 625861 := by norm_num
theorem hc1625861 : (K28Cubic.c1 : ZMod 625861) ≠ 0 := by decide
theorem hpExp625861 : ¬ 625861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625871 : Nat.Prime 625871 := by norm_num
theorem hc1625871 : (K28Cubic.c1 : ZMod 625871) ≠ 0 := by decide
theorem hpExp625871 : ¬ 625871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625883 : Nat.Prime 625883 := by norm_num
theorem hc1625883 : (K28Cubic.c1 : ZMod 625883) ≠ 0 := by decide
theorem hpExp625883 : ¬ 625883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625909 : Nat.Prime 625909 := by norm_num
theorem hc1625909 : (K28Cubic.c1 : ZMod 625909) ≠ 0 := by decide
theorem hpExp625909 : ¬ 625909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625913 : Nat.Prime 625913 := by norm_num
theorem hc1625913 : (K28Cubic.c1 : ZMod 625913) ≠ 0 := by decide
theorem hpExp625913 : ¬ 625913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625927 : Nat.Prime 625927 := by norm_num
theorem hc1625927 : (K28Cubic.c1 : ZMod 625927) ≠ 0 := by decide
theorem hpExp625927 : ¬ 625927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625969 : Nat.Prime 625969 := by norm_num
theorem hc1625969 : (K28Cubic.c1 : ZMod 625969) ≠ 0 := by decide
theorem hpExp625969 : ¬ 625969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625979 : Nat.Prime 625979 := by norm_num
theorem hc1625979 : (K28Cubic.c1 : ZMod 625979) ≠ 0 := by decide
theorem hpExp625979 : ¬ 625979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp625997 : Nat.Prime 625997 := by norm_num
theorem hc1625997 : (K28Cubic.c1 : ZMod 625997) ≠ 0 := by decide
theorem hpExp625997 : ¬ 625997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 625997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626009 : Nat.Prime 626009 := by norm_num
theorem hc1626009 : (K28Cubic.c1 : ZMod 626009) ≠ 0 := by decide
theorem hpExp626009 : ¬ 626009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626033 : Nat.Prime 626033 := by norm_num
theorem hc1626033 : (K28Cubic.c1 : ZMod 626033) ≠ 0 := by decide
theorem hpExp626033 : ¬ 626033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626051 : Nat.Prime 626051 := by norm_num
theorem hc1626051 : (K28Cubic.c1 : ZMod 626051) ≠ 0 := by decide
theorem hpExp626051 : ¬ 626051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626113 : Nat.Prime 626113 := by norm_num
theorem hc1626113 : (K28Cubic.c1 : ZMod 626113) ≠ 0 := by decide
theorem hpExp626113 : ¬ 626113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626117 : Nat.Prime 626117 := by norm_num
theorem hc1626117 : (K28Cubic.c1 : ZMod 626117) ≠ 0 := by decide
theorem hpExp626117 : ¬ 626117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626147 : Nat.Prime 626147 := by norm_num
theorem hc1626147 : (K28Cubic.c1 : ZMod 626147) ≠ 0 := by decide
theorem hpExp626147 : ¬ 626147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626159 : Nat.Prime 626159 := by norm_num
theorem hc1626159 : (K28Cubic.c1 : ZMod 626159) ≠ 0 := by decide
theorem hpExp626159 : ¬ 626159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626189 : Nat.Prime 626189 := by norm_num
theorem hc1626189 : (K28Cubic.c1 : ZMod 626189) ≠ 0 := by decide
theorem hpExp626189 : ¬ 626189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626191 : Nat.Prime 626191 := by norm_num
theorem hc1626191 : (K28Cubic.c1 : ZMod 626191) ≠ 0 := by decide
theorem hpExp626191 : ¬ 626191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626201 : Nat.Prime 626201 := by norm_num
theorem hc1626201 : (K28Cubic.c1 : ZMod 626201) ≠ 0 := by decide
theorem hpExp626201 : ¬ 626201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626239 : Nat.Prime 626239 := by norm_num
theorem hc1626239 : (K28Cubic.c1 : ZMod 626239) ≠ 0 := by decide
theorem hpExp626239 : ¬ 626239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626261 : Nat.Prime 626261 := by norm_num
theorem hc1626261 : (K28Cubic.c1 : ZMod 626261) ≠ 0 := by decide
theorem hpExp626261 : ¬ 626261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626317 : Nat.Prime 626317 := by norm_num
theorem hc1626317 : (K28Cubic.c1 : ZMod 626317) ≠ 0 := by decide
theorem hpExp626317 : ¬ 626317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626323 : Nat.Prime 626323 := by norm_num
theorem hc1626323 : (K28Cubic.c1 : ZMod 626323) ≠ 0 := by decide
theorem hpExp626323 : ¬ 626323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626341 : Nat.Prime 626341 := by norm_num
theorem hc1626341 : (K28Cubic.c1 : ZMod 626341) ≠ 0 := by decide
theorem hpExp626341 : ¬ 626341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626363 : Nat.Prime 626363 := by norm_num
theorem hc1626363 : (K28Cubic.c1 : ZMod 626363) ≠ 0 := by decide
theorem hpExp626363 : ¬ 626363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626393 : Nat.Prime 626393 := by norm_num
theorem hc1626393 : (K28Cubic.c1 : ZMod 626393) ≠ 0 := by decide
theorem hpExp626393 : ¬ 626393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626477 : Nat.Prime 626477 := by norm_num
theorem hc1626477 : (K28Cubic.c1 : ZMod 626477) ≠ 0 := by decide
theorem hpExp626477 : ¬ 626477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626489 : Nat.Prime 626489 := by norm_num
theorem hc1626489 : (K28Cubic.c1 : ZMod 626489) ≠ 0 := by decide
theorem hpExp626489 : ¬ 626489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626519 : Nat.Prime 626519 := by norm_num
theorem hc1626519 : (K28Cubic.c1 : ZMod 626519) ≠ 0 := by decide
theorem hpExp626519 : ¬ 626519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626539 : Nat.Prime 626539 := by norm_num
theorem hc1626539 : (K28Cubic.c1 : ZMod 626539) ≠ 0 := by decide
theorem hpExp626539 : ¬ 626539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626581 : Nat.Prime 626581 := by norm_num
theorem hc1626581 : (K28Cubic.c1 : ZMod 626581) ≠ 0 := by decide
theorem hpExp626581 : ¬ 626581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626597 : Nat.Prime 626597 := by norm_num
theorem hc1626597 : (K28Cubic.c1 : ZMod 626597) ≠ 0 := by decide
theorem hpExp626597 : ¬ 626597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626599 : Nat.Prime 626599 := by norm_num
theorem hc1626599 : (K28Cubic.c1 : ZMod 626599) ≠ 0 := by decide
theorem hpExp626599 : ¬ 626599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626609 : Nat.Prime 626609 := by norm_num
theorem hc1626609 : (K28Cubic.c1 : ZMod 626609) ≠ 0 := by decide
theorem hpExp626609 : ¬ 626609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626611 : Nat.Prime 626611 := by norm_num
theorem hc1626611 : (K28Cubic.c1 : ZMod 626611) ≠ 0 := by decide
theorem hpExp626611 : ¬ 626611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp626623 : Nat.Prime 626623 := by norm_num
theorem hc1626623 : (K28Cubic.c1 : ZMod 626623) ≠ 0 := by decide
theorem hpExp626623 : ¬ 626623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 626623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block50688

/-- Raw-root certificates 50688 through 50943; original columns are stored explicitly. -/
def cert50688 : Fin 256 → RootCert := ![
  { original := ⟨50705, by norm_num⟩, p := 622879, hp := Block50688.hp622879, r := 99798, t := 321573, hrt := by decide, hc1 := Block50688.hc1622879, hpExp := Block50688.hpExp622879, ht := by decide },
  { original := ⟨50706, by norm_num⟩, p := 622889, hp := Block50688.hp622889, r := 144628, t := 144570, hrt := by decide, hc1 := Block50688.hc1622889, hpExp := Block50688.hpExp622889, ht := by decide },
  { original := ⟨50707, by norm_num⟩, p := 622901, hp := Block50688.hp622901, r := 251093, t := 274020, hrt := by decide, hc1 := Block50688.hc1622901, hpExp := Block50688.hpExp622901, ht := by decide },
  { original := ⟨50708, by norm_num⟩, p := 622927, hp := Block50688.hp622927, r := 601419, t := 522202, hrt := by decide, hc1 := Block50688.hc1622927, hpExp := Block50688.hpExp622927, ht := by decide },
  { original := ⟨50709, by norm_num⟩, p := 623017, hp := Block50688.hp623017, r := 31277, t := 423264, hrt := by decide, hc1 := Block50688.hc1623017, hpExp := Block50688.hpExp623017, ht := by decide },
  { original := ⟨50710, by norm_num⟩, p := 623041, hp := Block50688.hp623041, r := 363405, t := 423351, hrt := by decide, hc1 := Block50688.hc1623041, hpExp := Block50688.hpExp623041, ht := by decide },
  { original := ⟨50711, by norm_num⟩, p := 623041, hp := Block50688.hp623041, r := 392632, t := 409813, hrt := by decide, hc1 := Block50688.hc1623041, hpExp := Block50688.hpExp623041, ht := by decide },
  { original := ⟨50712, by norm_num⟩, p := 623041, hp := Block50688.hp623041, r := 399413, t := 412918, hrt := by decide, hc1 := Block50688.hc1623041, hpExp := Block50688.hpExp623041, ht := by decide },
  { original := ⟨50713, by norm_num⟩, p := 623059, hp := Block50688.hp623059, r := 399178, t := 278554, hrt := by decide, hc1 := Block50688.hc1623059, hpExp := Block50688.hpExp623059, ht := by decide },
  { original := ⟨50714, by norm_num⟩, p := 623071, hp := Block50688.hp623071, r := 408092, t := 179922, hrt := by decide, hc1 := Block50688.hc1623071, hpExp := Block50688.hpExp623071, ht := by decide },
  { original := ⟨50715, by norm_num⟩, p := 623107, hp := Block50688.hp623107, r := 423007, t := 121094, hrt := by decide, hc1 := Block50688.hc1623107, hpExp := Block50688.hpExp623107, ht := by decide },
  { original := ⟨50716, by norm_num⟩, p := 623261, hp := Block50688.hp623261, r := 60098, t := 566704, hrt := by decide, hc1 := Block50688.hc1623261, hpExp := Block50688.hpExp623261, ht := by decide },
  { original := ⟨50717, by norm_num⟩, p := 623261, hp := Block50688.hp623261, r := 412762, t := 266081, hrt := by decide, hc1 := Block50688.hc1623261, hpExp := Block50688.hpExp623261, ht := by decide },
  { original := ⟨50718, by norm_num⟩, p := 623261, hp := Block50688.hp623261, r := 481002, t := 413737, hrt := by decide, hc1 := Block50688.hc1623261, hpExp := Block50688.hpExp623261, ht := by decide },
  { original := ⟨50719, by norm_num⟩, p := 623269, hp := Block50688.hp623269, r := 155892, t := 238686, hrt := by decide, hc1 := Block50688.hc1623269, hpExp := Block50688.hpExp623269, ht := by decide },
  { original := ⟨50720, by norm_num⟩, p := 623269, hp := Block50688.hp623269, r := 274378, t := 329890, hrt := by decide, hc1 := Block50688.hc1623269, hpExp := Block50688.hpExp623269, ht := by decide },
  { original := ⟨50721, by norm_num⟩, p := 623269, hp := Block50688.hp623269, r := 576882, t := 54693, hrt := by decide, hc1 := Block50688.hc1623269, hpExp := Block50688.hpExp623269, ht := by decide },
  { original := ⟨50722, by norm_num⟩, p := 623281, hp := Block50688.hp623281, r := 170360, t := 411349, hrt := by decide, hc1 := Block50688.hc1623281, hpExp := Block50688.hpExp623281, ht := by decide },
  { original := ⟨50723, by norm_num⟩, p := 623281, hp := Block50688.hp623281, r := 229282, t := 171462, hrt := by decide, hc1 := Block50688.hc1623281, hpExp := Block50688.hpExp623281, ht := by decide },
  { original := ⟨50724, by norm_num⟩, p := 623281, hp := Block50688.hp623281, r := 303639, t := 40470, hrt := by decide, hc1 := Block50688.hc1623281, hpExp := Block50688.hpExp623281, ht := by decide },
  { original := ⟨50725, by norm_num⟩, p := 623291, hp := Block50688.hp623291, r := 524335, t := 363966, hrt := by decide, hc1 := Block50688.hc1623291, hpExp := Block50688.hpExp623291, ht := by decide },
  { original := ⟨50726, by norm_num⟩, p := 623299, hp := Block50688.hp623299, r := 575292, t := 97480, hrt := by decide, hc1 := Block50688.hc1623299, hpExp := Block50688.hpExp623299, ht := by decide },
  { original := ⟨50727, by norm_num⟩, p := 623303, hp := Block50688.hp623303, r := 370554, t := 109445, hrt := by decide, hc1 := Block50688.hc1623303, hpExp := Block50688.hpExp623303, ht := by decide },
  { original := ⟨50728, by norm_num⟩, p := 623327, hp := Block50688.hp623327, r := 215126, t := 284603, hrt := by decide, hc1 := Block50688.hc1623327, hpExp := Block50688.hpExp623327, ht := by decide },
  { original := ⟨50729, by norm_num⟩, p := 623341, hp := Block50688.hp623341, r := 486470, t := 421515, hrt := by decide, hc1 := Block50688.hc1623341, hpExp := Block50688.hpExp623341, ht := by decide },
  { original := ⟨50730, by norm_num⟩, p := 623351, hp := Block50688.hp623351, r := 230599, t := 326098, hrt := by decide, hc1 := Block50688.hc1623351, hpExp := Block50688.hpExp623351, ht := by decide },
  { original := ⟨50731, by norm_num⟩, p := 623351, hp := Block50688.hp623351, r := 249666, t := 456333, hrt := by decide, hc1 := Block50688.hc1623351, hpExp := Block50688.hpExp623351, ht := by decide },
  { original := ⟨50732, by norm_num⟩, p := 623351, hp := Block50688.hp623351, r := 428804, t := 464271, hrt := by decide, hc1 := Block50688.hc1623351, hpExp := Block50688.hpExp623351, ht := by decide },
  { original := ⟨50733, by norm_num⟩, p := 623353, hp := Block50688.hp623353, r := 229008, t := 375475, hrt := by decide, hc1 := Block50688.hc1623353, hpExp := Block50688.hpExp623353, ht := by decide },
  { original := ⟨50734, by norm_num⟩, p := 623353, hp := Block50688.hp623353, r := 430018, t := 133797, hrt := by decide, hc1 := Block50688.hc1623353, hpExp := Block50688.hpExp623353, ht := by decide },
  { original := ⟨50735, by norm_num⟩, p := 623353, hp := Block50688.hp623353, r := 608833, t := 114081, hrt := by decide, hc1 := Block50688.hc1623353, hpExp := Block50688.hpExp623353, ht := by decide },
  { original := ⟨50736, by norm_num⟩, p := 623383, hp := Block50688.hp623383, r := 110244, t := 454341, hrt := by decide, hc1 := Block50688.hc1623383, hpExp := Block50688.hpExp623383, ht := by decide },
  { original := ⟨50737, by norm_num⟩, p := 623393, hp := Block50688.hp623393, r := 286564, t := 83703, hrt := by decide, hc1 := Block50688.hc1623393, hpExp := Block50688.hpExp623393, ht := by decide },
  { original := ⟨50738, by norm_num⟩, p := 623393, hp := Block50688.hp623393, r := 322174, t := 294270, hrt := by decide, hc1 := Block50688.hc1623393, hpExp := Block50688.hpExp623393, ht := by decide },
  { original := ⟨50739, by norm_num⟩, p := 623393, hp := Block50688.hp623393, r := 504708, t := 245420, hrt := by decide, hc1 := Block50688.hc1623393, hpExp := Block50688.hpExp623393, ht := by decide },
  { original := ⟨50740, by norm_num⟩, p := 623417, hp := Block50688.hp623417, r := 264747, t := 566489, hrt := by decide, hc1 := Block50688.hc1623417, hpExp := Block50688.hpExp623417, ht := by decide },
  { original := ⟨50741, by norm_num⟩, p := 623431, hp := Block50688.hp623431, r := 372135, t := 34496, hrt := by decide, hc1 := Block50688.hc1623431, hpExp := Block50688.hpExp623431, ht := by decide },
  { original := ⟨50742, by norm_num⟩, p := 623437, hp := Block50688.hp623437, r := 490646, t := 579308, hrt := by decide, hc1 := Block50688.hc1623437, hpExp := Block50688.hpExp623437, ht := by decide },
  { original := ⟨50743, by norm_num⟩, p := 623477, hp := Block50688.hp623477, r := 312362, t := 617305, hrt := by decide, hc1 := Block50688.hc1623477, hpExp := Block50688.hpExp623477, ht := by decide },
  { original := ⟨50744, by norm_num⟩, p := 623521, hp := Block50688.hp623521, r := 56725, t := 326060, hrt := by decide, hc1 := Block50688.hc1623521, hpExp := Block50688.hpExp623521, ht := by decide },
  { original := ⟨50745, by norm_num⟩, p := 623521, hp := Block50688.hp623521, r := 262979, t := 328389, hrt := by decide, hc1 := Block50688.hc1623521, hpExp := Block50688.hpExp623521, ht := by decide },
  { original := ⟨50746, by norm_num⟩, p := 623521, hp := Block50688.hp623521, r := 516731, t := 592593, hrt := by decide, hc1 := Block50688.hc1623521, hpExp := Block50688.hpExp623521, ht := by decide },
  { original := ⟨50747, by norm_num⟩, p := 623537, hp := Block50688.hp623537, r := 346619, t := 515570, hrt := by decide, hc1 := Block50688.hc1623537, hpExp := Block50688.hpExp623537, ht := by decide },
  { original := ⟨50748, by norm_num⟩, p := 623537, hp := Block50688.hp623537, r := 443373, t := 276069, hrt := by decide, hc1 := Block50688.hc1623537, hpExp := Block50688.hpExp623537, ht := by decide },
  { original := ⟨50749, by norm_num⟩, p := 623537, hp := Block50688.hp623537, r := 548293, t := 455435, hrt := by decide, hc1 := Block50688.hc1623537, hpExp := Block50688.hpExp623537, ht := by decide },
  { original := ⟨50750, by norm_num⟩, p := 623563, hp := Block50688.hp623563, r := 3878, t := 563285, hrt := by decide, hc1 := Block50688.hc1623563, hpExp := Block50688.hpExp623563, ht := by decide },
  { original := ⟨50751, by norm_num⟩, p := 623591, hp := Block50688.hp623591, r := 300298, t := 493661, hrt := by decide, hc1 := Block50688.hc1623591, hpExp := Block50688.hpExp623591, ht := by decide },
  { original := ⟨50752, by norm_num⟩, p := 623591, hp := Block50688.hp623591, r := 422932, t := 446056, hrt := by decide, hc1 := Block50688.hc1623591, hpExp := Block50688.hpExp623591, ht := by decide },
  { original := ⟨50753, by norm_num⟩, p := 623591, hp := Block50688.hp623591, r := 513592, t := 307465, hrt := by decide, hc1 := Block50688.hc1623591, hpExp := Block50688.hpExp623591, ht := by decide },
  { original := ⟨50754, by norm_num⟩, p := 623617, hp := Block50688.hp623617, r := 257942, t := 397672, hrt := by decide, hc1 := Block50688.hc1623617, hpExp := Block50688.hpExp623617, ht := by decide },
  { original := ⟨50755, by norm_num⟩, p := 623617, hp := Block50688.hp623617, r := 268844, t := 136632, hrt := by decide, hc1 := Block50688.hc1623617, hpExp := Block50688.hpExp623617, ht := by decide },
  { original := ⟨50756, by norm_num⟩, p := 623617, hp := Block50688.hp623617, r := 468068, t := 89313, hrt := by decide, hc1 := Block50688.hc1623617, hpExp := Block50688.hpExp623617, ht := by decide },
  { original := ⟨50757, by norm_num⟩, p := 623621, hp := Block50688.hp623621, r := 112704, t := 140003, hrt := by decide, hc1 := Block50688.hc1623621, hpExp := Block50688.hpExp623621, ht := by decide },
  { original := ⟨50758, by norm_num⟩, p := 623633, hp := Block50688.hp623633, r := 392934, t := 205847, hrt := by decide, hc1 := Block50688.hc1623633, hpExp := Block50688.hpExp623633, ht := by decide },
  { original := ⟨50759, by norm_num⟩, p := 623671, hp := Block50688.hp623671, r := 359632, t := 442795, hrt := by decide, hc1 := Block50688.hc1623671, hpExp := Block50688.hpExp623671, ht := by decide },
  { original := ⟨50760, by norm_num⟩, p := 623677, hp := Block50688.hp623677, r := 304125, t := 101827, hrt := by decide, hc1 := Block50688.hc1623677, hpExp := Block50688.hpExp623677, ht := by decide },
  { original := ⟨50761, by norm_num⟩, p := 623677, hp := Block50688.hp623677, r := 371695, t := 542611, hrt := by decide, hc1 := Block50688.hc1623677, hpExp := Block50688.hpExp623677, ht := by decide },
  { original := ⟨50762, by norm_num⟩, p := 623677, hp := Block50688.hp623677, r := 470892, t := 602916, hrt := by decide, hc1 := Block50688.hc1623677, hpExp := Block50688.hpExp623677, ht := by decide },
  { original := ⟨50763, by norm_num⟩, p := 623681, hp := Block50688.hp623681, r := 485079, t := 153436, hrt := by decide, hc1 := Block50688.hc1623681, hpExp := Block50688.hpExp623681, ht := by decide },
  { original := ⟨50764, by norm_num⟩, p := 623683, hp := Block50688.hp623683, r := 549372, t := 74814, hrt := by decide, hc1 := Block50688.hc1623683, hpExp := Block50688.hpExp623683, ht := by decide },
  { original := ⟨50765, by norm_num⟩, p := 623717, hp := Block50688.hp623717, r := 427223, t := 554913, hrt := by decide, hc1 := Block50688.hc1623717, hpExp := Block50688.hpExp623717, ht := by decide },
  { original := ⟨50766, by norm_num⟩, p := 623723, hp := Block50688.hp623723, r := 401200, t := 121340, hrt := by decide, hc1 := Block50688.hc1623723, hpExp := Block50688.hpExp623723, ht := by decide },
  { original := ⟨50767, by norm_num⟩, p := 623729, hp := Block50688.hp623729, r := 363216, t := 393546, hrt := by decide, hc1 := Block50688.hc1623729, hpExp := Block50688.hpExp623729, ht := by decide },
  { original := ⟨50768, by norm_num⟩, p := 623759, hp := Block50688.hp623759, r := 50790, t := 397307, hrt := by decide, hc1 := Block50688.hc1623759, hpExp := Block50688.hpExp623759, ht := by decide },
  { original := ⟨50769, by norm_num⟩, p := 623771, hp := Block50688.hp623771, r := 190485, t := 59413, hrt := by decide, hc1 := Block50688.hc1623771, hpExp := Block50688.hpExp623771, ht := by decide },
  { original := ⟨50770, by norm_num⟩, p := 623839, hp := Block50688.hp623839, r := 54281, t := 184383, hrt := by decide, hc1 := Block50688.hc1623839, hpExp := Block50688.hpExp623839, ht := by decide },
  { original := ⟨50771, by norm_num⟩, p := 623839, hp := Block50688.hp623839, r := 80207, t := 364246, hrt := by decide, hc1 := Block50688.hc1623839, hpExp := Block50688.hpExp623839, ht := by decide },
  { original := ⟨50772, by norm_num⟩, p := 623839, hp := Block50688.hp623839, r := 228773, t := 75210, hrt := by decide, hc1 := Block50688.hc1623839, hpExp := Block50688.hpExp623839, ht := by decide },
  { original := ⟨50773, by norm_num⟩, p := 623867, hp := Block50688.hp623867, r := 79745, t := 370714, hrt := by decide, hc1 := Block50688.hc1623867, hpExp := Block50688.hpExp623867, ht := by decide },
  { original := ⟨50774, by norm_num⟩, p := 623869, hp := Block50688.hp623869, r := 92093, t := 246648, hrt := by decide, hc1 := Block50688.hc1623869, hpExp := Block50688.hpExp623869, ht := by decide },
  { original := ⟨50775, by norm_num⟩, p := 623879, hp := Block50688.hp623879, r := 81208, t := 207606, hrt := by decide, hc1 := Block50688.hc1623879, hpExp := Block50688.hpExp623879, ht := by decide },
  { original := ⟨50776, by norm_num⟩, p := 623881, hp := Block50688.hp623881, r := 297215, t := 456688, hrt := by decide, hc1 := Block50688.hc1623881, hpExp := Block50688.hpExp623881, ht := by decide },
  { original := ⟨50777, by norm_num⟩, p := 623893, hp := Block50688.hp623893, r := 457112, t := 355701, hrt := by decide, hc1 := Block50688.hc1623893, hpExp := Block50688.hpExp623893, ht := by decide },
  { original := ⟨50778, by norm_num⟩, p := 623933, hp := Block50688.hp623933, r := 561555, t := 276921, hrt := by decide, hc1 := Block50688.hc1623933, hpExp := Block50688.hpExp623933, ht := by decide },
  { original := ⟨50779, by norm_num⟩, p := 623957, hp := Block50688.hp623957, r := 326513, t := 13483, hrt := by decide, hc1 := Block50688.hc1623957, hpExp := Block50688.hpExp623957, ht := by decide },
  { original := ⟨50780, by norm_num⟩, p := 623957, hp := Block50688.hp623957, r := 398620, t := 126687, hrt := by decide, hc1 := Block50688.hc1623957, hpExp := Block50688.hpExp623957, ht := by decide },
  { original := ⟨50781, by norm_num⟩, p := 623957, hp := Block50688.hp623957, r := 490424, t := 483787, hrt := by decide, hc1 := Block50688.hc1623957, hpExp := Block50688.hpExp623957, ht := by decide },
  { original := ⟨50782, by norm_num⟩, p := 623963, hp := Block50688.hp623963, r := 39364, t := 37990, hrt := by decide, hc1 := Block50688.hc1623963, hpExp := Block50688.hpExp623963, ht := by decide },
  { original := ⟨50783, by norm_num⟩, p := 623977, hp := Block50688.hp623977, r := 10509, t := 394007, hrt := by decide, hc1 := Block50688.hc1623977, hpExp := Block50688.hpExp623977, ht := by decide },
  { original := ⟨50784, by norm_num⟩, p := 623977, hp := Block50688.hp623977, r := 36054, t := 617554, hrt := by decide, hc1 := Block50688.hc1623977, hpExp := Block50688.hpExp623977, ht := by decide },
  { original := ⟨50785, by norm_num⟩, p := 623977, hp := Block50688.hp623977, r := 524040, t := 236393, hrt := by decide, hc1 := Block50688.hc1623977, hpExp := Block50688.hpExp623977, ht := by decide },
  { original := ⟨50786, by norm_num⟩, p := 623983, hp := Block50688.hp623983, r := 588138, t := 243241, hrt := by decide, hc1 := Block50688.hc1623983, hpExp := Block50688.hpExp623983, ht := by decide },
  { original := ⟨50787, by norm_num⟩, p := 623989, hp := Block50688.hp623989, r := 36943, t := 454499, hrt := by decide, hc1 := Block50688.hc1623989, hpExp := Block50688.hpExp623989, ht := by decide },
  { original := ⟨50788, by norm_num⟩, p := 623989, hp := Block50688.hp623989, r := 389055, t := 509125, hrt := by decide, hc1 := Block50688.hc1623989, hpExp := Block50688.hpExp623989, ht := by decide },
  { original := ⟨50789, by norm_num⟩, p := 623989, hp := Block50688.hp623989, r := 576180, t := 284354, hrt := by decide, hc1 := Block50688.hc1623989, hpExp := Block50688.hpExp623989, ht := by decide },
  { original := ⟨50790, by norm_num⟩, p := 624007, hp := Block50688.hp624007, r := 120318, t := 521261, hrt := by decide, hc1 := Block50688.hc1624007, hpExp := Block50688.hpExp624007, ht := by decide },
  { original := ⟨50791, by norm_num⟩, p := 624031, hp := Block50688.hp624031, r := 501864, t := 38443, hrt := by decide, hc1 := Block50688.hc1624031, hpExp := Block50688.hpExp624031, ht := by decide },
  { original := ⟨50792, by norm_num⟩, p := 624037, hp := Block50688.hp624037, r := 126444, t := 113373, hrt := by decide, hc1 := Block50688.hc1624037, hpExp := Block50688.hpExp624037, ht := by decide },
  { original := ⟨50793, by norm_num⟩, p := 624037, hp := Block50688.hp624037, r := 131764, t := 576592, hrt := by decide, hc1 := Block50688.hc1624037, hpExp := Block50688.hpExp624037, ht := by decide },
  { original := ⟨50794, by norm_num⟩, p := 624037, hp := Block50688.hp624037, r := 142317, t := 558109, hrt := by decide, hc1 := Block50688.hc1624037, hpExp := Block50688.hpExp624037, ht := by decide },
  { original := ⟨50795, by norm_num⟩, p := 624047, hp := Block50688.hp624047, r := 453736, t := 347665, hrt := by decide, hc1 := Block50688.hc1624047, hpExp := Block50688.hpExp624047, ht := by decide },
  { original := ⟨50796, by norm_num⟩, p := 624049, hp := Block50688.hp624049, r := 246775, t := 584041, hrt := by decide, hc1 := Block50688.hc1624049, hpExp := Block50688.hpExp624049, ht := by decide },
  { original := ⟨50797, by norm_num⟩, p := 624067, hp := Block50688.hp624067, r := 267606, t := 230591, hrt := by decide, hc1 := Block50688.hc1624067, hpExp := Block50688.hpExp624067, ht := by decide },
  { original := ⟨50798, by norm_num⟩, p := 624097, hp := Block50688.hp624097, r := 245688, t := 466008, hrt := by decide, hc1 := Block50688.hc1624097, hpExp := Block50688.hpExp624097, ht := by decide },
  { original := ⟨50799, by norm_num⟩, p := 624119, hp := Block50688.hp624119, r := 47425, t := 379081, hrt := by decide, hc1 := Block50688.hc1624119, hpExp := Block50688.hpExp624119, ht := by decide },
  { original := ⟨50800, by norm_num⟩, p := 624139, hp := Block50688.hp624139, r := 118907, t := 317792, hrt := by decide, hc1 := Block50688.hc1624139, hpExp := Block50688.hpExp624139, ht := by decide },
  { original := ⟨50801, by norm_num⟩, p := 624139, hp := Block50688.hp624139, r := 222314, t := 32711, hrt := by decide, hc1 := Block50688.hc1624139, hpExp := Block50688.hpExp624139, ht := by decide },
  { original := ⟨50802, by norm_num⟩, p := 624139, hp := Block50688.hp624139, r := 291295, t := 273636, hrt := by decide, hc1 := Block50688.hc1624139, hpExp := Block50688.hpExp624139, ht := by decide },
  { original := ⟨50803, by norm_num⟩, p := 624149, hp := Block50688.hp624149, r := 82443, t := 611469, hrt := by decide, hc1 := Block50688.hc1624149, hpExp := Block50688.hpExp624149, ht := by decide },
  { original := ⟨50804, by norm_num⟩, p := 624149, hp := Block50688.hp624149, r := 595072, t := 240528, hrt := by decide, hc1 := Block50688.hc1624149, hpExp := Block50688.hpExp624149, ht := by decide },
  { original := ⟨50805, by norm_num⟩, p := 624149, hp := Block50688.hp624149, r := 608302, t := 396301, hrt := by decide, hc1 := Block50688.hc1624149, hpExp := Block50688.hpExp624149, ht := by decide },
  { original := ⟨50806, by norm_num⟩, p := 624209, hp := Block50688.hp624209, r := 439425, t := 527089, hrt := by decide, hc1 := Block50688.hc1624209, hpExp := Block50688.hpExp624209, ht := by decide },
  { original := ⟨50807, by norm_num⟩, p := 624229, hp := Block50688.hp624229, r := 298123, t := 98943, hrt := by decide, hc1 := Block50688.hc1624229, hpExp := Block50688.hpExp624229, ht := by decide },
  { original := ⟨50808, by norm_num⟩, p := 624233, hp := Block50688.hp624233, r := 153100, t := 52407, hrt := by decide, hc1 := Block50688.hc1624233, hpExp := Block50688.hpExp624233, ht := by decide },
  { original := ⟨50809, by norm_num⟩, p := 624241, hp := Block50688.hp624241, r := 204037, t := 186210, hrt := by decide, hc1 := Block50688.hc1624241, hpExp := Block50688.hpExp624241, ht := by decide },
  { original := ⟨50810, by norm_num⟩, p := 624251, hp := Block50688.hp624251, r := 383833, t := 417298, hrt := by decide, hc1 := Block50688.hc1624251, hpExp := Block50688.hpExp624251, ht := by decide },
  { original := ⟨50811, by norm_num⟩, p := 624259, hp := Block50688.hp624259, r := 230782, t := 482582, hrt := by decide, hc1 := Block50688.hc1624259, hpExp := Block50688.hpExp624259, ht := by decide },
  { original := ⟨50812, by norm_num⟩, p := 624311, hp := Block50688.hp624311, r := 15388, t := 177292, hrt := by decide, hc1 := Block50688.hc1624311, hpExp := Block50688.hpExp624311, ht := by decide },
  { original := ⟨50813, by norm_num⟩, p := 624313, hp := Block50688.hp624313, r := 280872, t := 33468, hrt := by decide, hc1 := Block50688.hc1624313, hpExp := Block50688.hpExp624313, ht := by decide },
  { original := ⟨50814, by norm_num⟩, p := 624331, hp := Block50688.hp624331, r := 82630, t := 102733, hrt := by decide, hc1 := Block50688.hc1624331, hpExp := Block50688.hpExp624331, ht := by decide },
  { original := ⟨50815, by norm_num⟩, p := 624347, hp := Block50688.hp624347, r := 510245, t := 92554, hrt := by decide, hc1 := Block50688.hc1624347, hpExp := Block50688.hpExp624347, ht := by decide },
  { original := ⟨50816, by norm_num⟩, p := 624391, hp := Block50688.hp624391, r := 93317, t := 353181, hrt := by decide, hc1 := Block50688.hc1624391, hpExp := Block50688.hpExp624391, ht := by decide },
  { original := ⟨50817, by norm_num⟩, p := 624391, hp := Block50688.hp624391, r := 308570, t := 371866, hrt := by decide, hc1 := Block50688.hc1624391, hpExp := Block50688.hpExp624391, ht := by decide },
  { original := ⟨50818, by norm_num⟩, p := 624391, hp := Block50688.hp624391, r := 441683, t := 523735, hrt := by decide, hc1 := Block50688.hc1624391, hpExp := Block50688.hpExp624391, ht := by decide },
  { original := ⟨50819, by norm_num⟩, p := 624401, hp := Block50688.hp624401, r := 581688, t := 211163, hrt := by decide, hc1 := Block50688.hc1624401, hpExp := Block50688.hpExp624401, ht := by decide },
  { original := ⟨50820, by norm_num⟩, p := 624419, hp := Block50688.hp624419, r := 142293, t := 104028, hrt := by decide, hc1 := Block50688.hc1624419, hpExp := Block50688.hpExp624419, ht := by decide },
  { original := ⟨50821, by norm_num⟩, p := 624443, hp := Block50688.hp624443, r := 297549, t := 547117, hrt := by decide, hc1 := Block50688.hc1624443, hpExp := Block50688.hpExp624443, ht := by decide },
  { original := ⟨50822, by norm_num⟩, p := 624467, hp := Block50688.hp624467, r := 497738, t := 245213, hrt := by decide, hc1 := Block50688.hc1624467, hpExp := Block50688.hpExp624467, ht := by decide },
  { original := ⟨50823, by norm_num⟩, p := 624469, hp := Block50688.hp624469, r := 117331, t := 509241, hrt := by decide, hc1 := Block50688.hc1624469, hpExp := Block50688.hpExp624469, ht := by decide },
  { original := ⟨50824, by norm_num⟩, p := 624469, hp := Block50688.hp624469, r := 223916, t := 330853, hrt := by decide, hc1 := Block50688.hc1624469, hpExp := Block50688.hpExp624469, ht := by decide },
  { original := ⟨50825, by norm_num⟩, p := 624469, hp := Block50688.hp624469, r := 623573, t := 408844, hrt := by decide, hc1 := Block50688.hc1624469, hpExp := Block50688.hpExp624469, ht := by decide },
  { original := ⟨50826, by norm_num⟩, p := 624479, hp := Block50688.hp624479, r := 140362, t := 215321, hrt := by decide, hc1 := Block50688.hc1624479, hpExp := Block50688.hpExp624479, ht := by decide },
  { original := ⟨50827, by norm_num⟩, p := 624497, hp := Block50688.hp624497, r := 83534, t := 571354, hrt := by decide, hc1 := Block50688.hc1624497, hpExp := Block50688.hpExp624497, ht := by decide },
  { original := ⟨50828, by norm_num⟩, p := 624497, hp := Block50688.hp624497, r := 121775, t := 475739, hrt := by decide, hc1 := Block50688.hc1624497, hpExp := Block50688.hpExp624497, ht := by decide },
  { original := ⟨50829, by norm_num⟩, p := 624497, hp := Block50688.hp624497, r := 329175, t := 201901, hrt := by decide, hc1 := Block50688.hc1624497, hpExp := Block50688.hpExp624497, ht := by decide },
  { original := ⟨50830, by norm_num⟩, p := 624517, hp := Block50688.hp624517, r := 88110, t := 302919, hrt := by decide, hc1 := Block50688.hc1624517, hpExp := Block50688.hpExp624517, ht := by decide },
  { original := ⟨50831, by norm_num⟩, p := 624539, hp := Block50688.hp624539, r := 569852, t := 163348, hrt := by decide, hc1 := Block50688.hc1624539, hpExp := Block50688.hpExp624539, ht := by decide },
  { original := ⟨50832, by norm_num⟩, p := 624541, hp := Block50688.hp624541, r := 369597, t := 37707, hrt := by decide, hc1 := Block50688.hc1624541, hpExp := Block50688.hpExp624541, ht := by decide },
  { original := ⟨50833, by norm_num⟩, p := 624593, hp := Block50688.hp624593, r := 93842, t := 167969, hrt := by decide, hc1 := Block50688.hc1624593, hpExp := Block50688.hpExp624593, ht := by decide },
  { original := ⟨50834, by norm_num⟩, p := 624599, hp := Block50688.hp624599, r := 174344, t := 362449, hrt := by decide, hc1 := Block50688.hc1624599, hpExp := Block50688.hpExp624599, ht := by decide },
  { original := ⟨50835, by norm_num⟩, p := 624607, hp := Block50688.hp624607, r := 35024, t := 607193, hrt := by decide, hc1 := Block50688.hc1624607, hpExp := Block50688.hpExp624607, ht := by decide },
  { original := ⟨50836, by norm_num⟩, p := 624649, hp := Block50688.hp624649, r := 201718, t := 236967, hrt := by decide, hc1 := Block50688.hc1624649, hpExp := Block50688.hpExp624649, ht := by decide },
  { original := ⟨50837, by norm_num⟩, p := 624683, hp := Block50688.hp624683, r := 495540, t := 488515, hrt := by decide, hc1 := Block50688.hc1624683, hpExp := Block50688.hpExp624683, ht := by decide },
  { original := ⟨50838, by norm_num⟩, p := 624731, hp := Block50688.hp624731, r := 161890, t := 360397, hrt := by decide, hc1 := Block50688.hc1624731, hpExp := Block50688.hpExp624731, ht := by decide },
  { original := ⟨50839, by norm_num⟩, p := 624763, hp := Block50688.hp624763, r := 9544, t := 91085, hrt := by decide, hc1 := Block50688.hc1624763, hpExp := Block50688.hpExp624763, ht := by decide },
  { original := ⟨50840, by norm_num⟩, p := 624769, hp := Block50688.hp624769, r := 168214, t := 238916, hrt := by decide, hc1 := Block50688.hc1624769, hpExp := Block50688.hpExp624769, ht := by decide },
  { original := ⟨50841, by norm_num⟩, p := 624787, hp := Block50688.hp624787, r := 319101, t := 318928, hrt := by decide, hc1 := Block50688.hc1624787, hpExp := Block50688.hpExp624787, ht := by decide },
  { original := ⟨50842, by norm_num⟩, p := 624787, hp := Block50688.hp624787, r := 425543, t := 380918, hrt := by decide, hc1 := Block50688.hc1624787, hpExp := Block50688.hpExp624787, ht := by decide },
  { original := ⟨50843, by norm_num⟩, p := 624787, hp := Block50688.hp624787, r := 592946, t := 549728, hrt := by decide, hc1 := Block50688.hc1624787, hpExp := Block50688.hpExp624787, ht := by decide },
  { original := ⟨50844, by norm_num⟩, p := 624791, hp := Block50688.hp624791, r := 86204, t := 5583, hrt := by decide, hc1 := Block50688.hc1624791, hpExp := Block50688.hpExp624791, ht := by decide },
  { original := ⟨50845, by norm_num⟩, p := 624809, hp := Block50688.hp624809, r := 404735, t := 467992, hrt := by decide, hc1 := Block50688.hc1624809, hpExp := Block50688.hpExp624809, ht := by decide },
  { original := ⟨50846, by norm_num⟩, p := 624829, hp := Block50688.hp624829, r := 20735, t := 444575, hrt := by decide, hc1 := Block50688.hc1624829, hpExp := Block50688.hpExp624829, ht := by decide },
  { original := ⟨50847, by norm_num⟩, p := 624829, hp := Block50688.hp624829, r := 262311, t := 275759, hrt := by decide, hc1 := Block50688.hc1624829, hpExp := Block50688.hpExp624829, ht := by decide },
  { original := ⟨50848, by norm_num⟩, p := 624829, hp := Block50688.hp624829, r := 380058, t := 529324, hrt := by decide, hc1 := Block50688.hc1624829, hpExp := Block50688.hpExp624829, ht := by decide },
  { original := ⟨50849, by norm_num⟩, p := 624851, hp := Block50688.hp624851, r := 432282, t := 106322, hrt := by decide, hc1 := Block50688.hc1624851, hpExp := Block50688.hpExp624851, ht := by decide },
  { original := ⟨50850, by norm_num⟩, p := 624859, hp := Block50688.hp624859, r := 554936, t := 55701, hrt := by decide, hc1 := Block50688.hc1624859, hpExp := Block50688.hpExp624859, ht := by decide },
  { original := ⟨50851, by norm_num⟩, p := 624917, hp := Block50688.hp624917, r := 4402, t := 515812, hrt := by decide, hc1 := Block50688.hc1624917, hpExp := Block50688.hpExp624917, ht := by decide },
  { original := ⟨50852, by norm_num⟩, p := 624961, hp := Block50688.hp624961, r := 285851, t := 584447, hrt := by decide, hc1 := Block50688.hc1624961, hpExp := Block50688.hpExp624961, ht := by decide },
  { original := ⟨50853, by norm_num⟩, p := 624997, hp := Block50688.hp624997, r := 366458, t := 76034, hrt := by decide, hc1 := Block50688.hc1624997, hpExp := Block50688.hpExp624997, ht := by decide },
  { original := ⟨50854, by norm_num⟩, p := 625007, hp := Block50688.hp625007, r := 106965, t := 623659, hrt := by decide, hc1 := Block50688.hc1625007, hpExp := Block50688.hpExp625007, ht := by decide },
  { original := ⟨50855, by norm_num⟩, p := 625057, hp := Block50688.hp625057, r := 547138, t := 306787, hrt := by decide, hc1 := Block50688.hc1625057, hpExp := Block50688.hpExp625057, ht := by decide },
  { original := ⟨50856, by norm_num⟩, p := 625063, hp := Block50688.hp625063, r := 431850, t := 471288, hrt := by decide, hc1 := Block50688.hc1625063, hpExp := Block50688.hpExp625063, ht := by decide },
  { original := ⟨50857, by norm_num⟩, p := 625087, hp := Block50688.hp625087, r := 153288, t := 416641, hrt := by decide, hc1 := Block50688.hc1625087, hpExp := Block50688.hpExp625087, ht := by decide },
  { original := ⟨50858, by norm_num⟩, p := 625103, hp := Block50688.hp625103, r := 43888, t := 220688, hrt := by decide, hc1 := Block50688.hc1625103, hpExp := Block50688.hpExp625103, ht := by decide },
  { original := ⟨50859, by norm_num⟩, p := 625111, hp := Block50688.hp625111, r := 312968, t := 69380, hrt := by decide, hc1 := Block50688.hc1625111, hpExp := Block50688.hpExp625111, ht := by decide },
  { original := ⟨50860, by norm_num⟩, p := 625129, hp := Block50688.hp625129, r := 482487, t := 339747, hrt := by decide, hc1 := Block50688.hc1625129, hpExp := Block50688.hpExp625129, ht := by decide },
  { original := ⟨50861, by norm_num⟩, p := 625133, hp := Block50688.hp625133, r := 492004, t := 73603, hrt := by decide, hc1 := Block50688.hc1625133, hpExp := Block50688.hpExp625133, ht := by decide },
  { original := ⟨50862, by norm_num⟩, p := 625169, hp := Block50688.hp625169, r := 368770, t := 130124, hrt := by decide, hc1 := Block50688.hc1625169, hpExp := Block50688.hpExp625169, ht := by decide },
  { original := ⟨50863, by norm_num⟩, p := 625169, hp := Block50688.hp625169, r := 567861, t := 215116, hrt := by decide, hc1 := Block50688.hc1625169, hpExp := Block50688.hpExp625169, ht := by decide },
  { original := ⟨50864, by norm_num⟩, p := 625169, hp := Block50688.hp625169, r := 582170, t := 279929, hrt := by decide, hc1 := Block50688.hc1625169, hpExp := Block50688.hpExp625169, ht := by decide },
  { original := ⟨50865, by norm_num⟩, p := 625171, hp := Block50688.hp625171, r := 477370, t := 541007, hrt := by decide, hc1 := Block50688.hc1625171, hpExp := Block50688.hpExp625171, ht := by decide },
  { original := ⟨50866, by norm_num⟩, p := 625181, hp := Block50688.hp625181, r := 531130, t := 510096, hrt := by decide, hc1 := Block50688.hc1625181, hpExp := Block50688.hpExp625181, ht := by decide },
  { original := ⟨50867, by norm_num⟩, p := 625187, hp := Block50688.hp625187, r := 417018, t := 559804, hrt := by decide, hc1 := Block50688.hc1625187, hpExp := Block50688.hpExp625187, ht := by decide },
  { original := ⟨50868, by norm_num⟩, p := 625199, hp := Block50688.hp625199, r := 114112, t := 539927, hrt := by decide, hc1 := Block50688.hc1625199, hpExp := Block50688.hpExp625199, ht := by decide },
  { original := ⟨50869, by norm_num⟩, p := 625199, hp := Block50688.hp625199, r := 159954, t := 84206, hrt := by decide, hc1 := Block50688.hc1625199, hpExp := Block50688.hpExp625199, ht := by decide },
  { original := ⟨50870, by norm_num⟩, p := 625199, hp := Block50688.hp625199, r := 586472, t := 1066, hrt := by decide, hc1 := Block50688.hc1625199, hpExp := Block50688.hpExp625199, ht := by decide },
  { original := ⟨50871, by norm_num⟩, p := 625213, hp := Block50688.hp625213, r := 359315, t := 450150, hrt := by decide, hc1 := Block50688.hc1625213, hpExp := Block50688.hpExp625213, ht := by decide },
  { original := ⟨50872, by norm_num⟩, p := 625237, hp := Block50688.hp625237, r := 297722, t := 332871, hrt := by decide, hc1 := Block50688.hc1625237, hpExp := Block50688.hpExp625237, ht := by decide },
  { original := ⟨50873, by norm_num⟩, p := 625253, hp := Block50688.hp625253, r := 22825, t := 468565, hrt := by decide, hc1 := Block50688.hc1625253, hpExp := Block50688.hpExp625253, ht := by decide },
  { original := ⟨50874, by norm_num⟩, p := 625253, hp := Block50688.hp625253, r := 288808, t := 348990, hrt := by decide, hc1 := Block50688.hc1625253, hpExp := Block50688.hpExp625253, ht := by decide },
  { original := ⟨50875, by norm_num⟩, p := 625253, hp := Block50688.hp625253, r := 426481, t := 432951, hrt := by decide, hc1 := Block50688.hc1625253, hpExp := Block50688.hpExp625253, ht := by decide },
  { original := ⟨50876, by norm_num⟩, p := 625267, hp := Block50688.hp625267, r := 3426, t := 53874, hrt := by decide, hc1 := Block50688.hc1625267, hpExp := Block50688.hpExp625267, ht := by decide },
  { original := ⟨50877, by norm_num⟩, p := 625283, hp := Block50688.hp625283, r := 312909, t := 268420, hrt := by decide, hc1 := Block50688.hc1625283, hpExp := Block50688.hpExp625283, ht := by decide },
  { original := ⟨50878, by norm_num⟩, p := 625283, hp := Block50688.hp625283, r := 469167, t := 210094, hrt := by decide, hc1 := Block50688.hc1625283, hpExp := Block50688.hpExp625283, ht := by decide },
  { original := ⟨50879, by norm_num⟩, p := 625283, hp := Block50688.hp625283, r := 512616, t := 146769, hrt := by decide, hc1 := Block50688.hc1625283, hpExp := Block50688.hpExp625283, ht := by decide },
  { original := ⟨50880, by norm_num⟩, p := 625307, hp := Block50688.hp625307, r := 112205, t := 142402, hrt := by decide, hc1 := Block50688.hc1625307, hpExp := Block50688.hpExp625307, ht := by decide },
  { original := ⟨50881, by norm_num⟩, p := 625307, hp := Block50688.hp625307, r := 154946, t := 289756, hrt := by decide, hc1 := Block50688.hc1625307, hpExp := Block50688.hpExp625307, ht := by decide },
  { original := ⟨50882, by norm_num⟩, p := 625307, hp := Block50688.hp625307, r := 242583, t := 193149, hrt := by decide, hc1 := Block50688.hc1625307, hpExp := Block50688.hpExp625307, ht := by decide },
  { original := ⟨50883, by norm_num⟩, p := 625319, hp := Block50688.hp625319, r := 563200, t := 256645, hrt := by decide, hc1 := Block50688.hc1625319, hpExp := Block50688.hpExp625319, ht := by decide },
  { original := ⟨50884, by norm_num⟩, p := 625369, hp := Block50688.hp625369, r := 448503, t := 188812, hrt := by decide, hc1 := Block50688.hc1625369, hpExp := Block50688.hpExp625369, ht := by decide },
  { original := ⟨50885, by norm_num⟩, p := 625397, hp := Block50688.hp625397, r := 152799, t := 300659, hrt := by decide, hc1 := Block50688.hc1625397, hpExp := Block50688.hpExp625397, ht := by decide },
  { original := ⟨50886, by norm_num⟩, p := 625409, hp := Block50688.hp625409, r := 65365, t := 337100, hrt := by decide, hc1 := Block50688.hc1625409, hpExp := Block50688.hpExp625409, ht := by decide },
  { original := ⟨50887, by norm_num⟩, p := 625489, hp := Block50688.hp625489, r := 299189, t := 548110, hrt := by decide, hc1 := Block50688.hc1625489, hpExp := Block50688.hpExp625489, ht := by decide },
  { original := ⟨50888, by norm_num⟩, p := 625507, hp := Block50688.hp625507, r := 358897, t := 260689, hrt := by decide, hc1 := Block50688.hc1625507, hpExp := Block50688.hpExp625507, ht := by decide },
  { original := ⟨50889, by norm_num⟩, p := 625517, hp := Block50688.hp625517, r := 448355, t := 544370, hrt := by decide, hc1 := Block50688.hc1625517, hpExp := Block50688.hpExp625517, ht := by decide },
  { original := ⟨50890, by norm_num⟩, p := 625529, hp := Block50688.hp625529, r := 406503, t := 466981, hrt := by decide, hc1 := Block50688.hc1625529, hpExp := Block50688.hpExp625529, ht := by decide },
  { original := ⟨50891, by norm_num⟩, p := 625589, hp := Block50688.hp625589, r := 105455, t := 342556, hrt := by decide, hc1 := Block50688.hc1625589, hpExp := Block50688.hpExp625589, ht := by decide },
  { original := ⟨50892, by norm_num⟩, p := 625591, hp := Block50688.hp625591, r := 322951, t := 484881, hrt := by decide, hc1 := Block50688.hc1625591, hpExp := Block50688.hpExp625591, ht := by decide },
  { original := ⟨50893, by norm_num⟩, p := 625631, hp := Block50688.hp625631, r := 113896, t := 576103, hrt := by decide, hc1 := Block50688.hc1625631, hpExp := Block50688.hpExp625631, ht := by decide },
  { original := ⟨50894, by norm_num⟩, p := 625643, hp := Block50688.hp625643, r := 114549, t := 310336, hrt := by decide, hc1 := Block50688.hc1625643, hpExp := Block50688.hpExp625643, ht := by decide },
  { original := ⟨50895, by norm_num⟩, p := 625643, hp := Block50688.hp625643, r := 303603, t := 194156, hrt := by decide, hc1 := Block50688.hc1625643, hpExp := Block50688.hpExp625643, ht := by decide },
  { original := ⟨50896, by norm_num⟩, p := 625643, hp := Block50688.hp625643, r := 363218, t := 121151, hrt := by decide, hc1 := Block50688.hc1625643, hpExp := Block50688.hpExp625643, ht := by decide },
  { original := ⟨50897, by norm_num⟩, p := 625657, hp := Block50688.hp625657, r := 417500, t := 154481, hrt := by decide, hc1 := Block50688.hc1625657, hpExp := Block50688.hpExp625657, ht := by decide },
  { original := ⟨50898, by norm_num⟩, p := 625661, hp := Block50688.hp625661, r := 218618, t := 604443, hrt := by decide, hc1 := Block50688.hc1625661, hpExp := Block50688.hpExp625661, ht := by decide },
  { original := ⟨50899, by norm_num⟩, p := 625663, hp := Block50688.hp625663, r := 217884, t := 229207, hrt := by decide, hc1 := Block50688.hc1625663, hpExp := Block50688.hpExp625663, ht := by decide },
  { original := ⟨50900, by norm_num⟩, p := 625697, hp := Block50688.hp625697, r := 275297, t := 143236, hrt := by decide, hc1 := Block50688.hc1625697, hpExp := Block50688.hpExp625697, ht := by decide },
  { original := ⟨50901, by norm_num⟩, p := 625699, hp := Block50688.hp625699, r := 581356, t := 105465, hrt := by decide, hc1 := Block50688.hc1625699, hpExp := Block50688.hpExp625699, ht := by decide },
  { original := ⟨50902, by norm_num⟩, p := 625763, hp := Block50688.hp625763, r := 249634, t := 343915, hrt := by decide, hc1 := Block50688.hc1625763, hpExp := Block50688.hpExp625763, ht := by decide },
  { original := ⟨50903, by norm_num⟩, p := 625789, hp := Block50688.hp625789, r := 173433, t := 11301, hrt := by decide, hc1 := Block50688.hc1625789, hpExp := Block50688.hpExp625789, ht := by decide },
  { original := ⟨50904, by norm_num⟩, p := 625811, hp := Block50688.hp625811, r := 185097, t := 250431, hrt := by decide, hc1 := Block50688.hc1625811, hpExp := Block50688.hpExp625811, ht := by decide },
  { original := ⟨50905, by norm_num⟩, p := 625819, hp := Block50688.hp625819, r := 479150, t := 152353, hrt := by decide, hc1 := Block50688.hc1625819, hpExp := Block50688.hpExp625819, ht := by decide },
  { original := ⟨50906, by norm_num⟩, p := 625831, hp := Block50688.hp625831, r := 597597, t := 406591, hrt := by decide, hc1 := Block50688.hc1625831, hpExp := Block50688.hpExp625831, ht := by decide },
  { original := ⟨50907, by norm_num⟩, p := 625837, hp := Block50688.hp625837, r := 270392, t := 135937, hrt := by decide, hc1 := Block50688.hc1625837, hpExp := Block50688.hpExp625837, ht := by decide },
  { original := ⟨50908, by norm_num⟩, p := 625837, hp := Block50688.hp625837, r := 302447, t := 302651, hrt := by decide, hc1 := Block50688.hc1625837, hpExp := Block50688.hpExp625837, ht := by decide },
  { original := ⟨50909, by norm_num⟩, p := 625837, hp := Block50688.hp625837, r := 473812, t := 187249, hrt := by decide, hc1 := Block50688.hc1625837, hpExp := Block50688.hpExp625837, ht := by decide },
  { original := ⟨50910, by norm_num⟩, p := 625861, hp := Block50688.hp625861, r := 46578, t := 65946, hrt := by decide, hc1 := Block50688.hc1625861, hpExp := Block50688.hpExp625861, ht := by decide },
  { original := ⟨50911, by norm_num⟩, p := 625871, hp := Block50688.hp625871, r := 147911, t := 457927, hrt := by decide, hc1 := Block50688.hc1625871, hpExp := Block50688.hpExp625871, ht := by decide },
  { original := ⟨50912, by norm_num⟩, p := 625883, hp := Block50688.hp625883, r := 426556, t := 259263, hrt := by decide, hc1 := Block50688.hc1625883, hpExp := Block50688.hpExp625883, ht := by decide },
  { original := ⟨50913, by norm_num⟩, p := 625909, hp := Block50688.hp625909, r := 245580, t := 300806, hrt := by decide, hc1 := Block50688.hc1625909, hpExp := Block50688.hpExp625909, ht := by decide },
  { original := ⟨50914, by norm_num⟩, p := 625913, hp := Block50688.hp625913, r := 566108, t := 44208, hrt := by decide, hc1 := Block50688.hc1625913, hpExp := Block50688.hpExp625913, ht := by decide },
  { original := ⟨50915, by norm_num⟩, p := 625927, hp := Block50688.hp625927, r := 44799, t := 252245, hrt := by decide, hc1 := Block50688.hc1625927, hpExp := Block50688.hpExp625927, ht := by decide },
  { original := ⟨50916, by norm_num⟩, p := 625927, hp := Block50688.hp625927, r := 215467, t := 407640, hrt := by decide, hc1 := Block50688.hc1625927, hpExp := Block50688.hpExp625927, ht := by decide },
  { original := ⟨50917, by norm_num⟩, p := 625927, hp := Block50688.hp625927, r := 336302, t := 591969, hrt := by decide, hc1 := Block50688.hc1625927, hpExp := Block50688.hpExp625927, ht := by decide },
  { original := ⟨50918, by norm_num⟩, p := 625969, hp := Block50688.hp625969, r := 617029, t := 611773, hrt := by decide, hc1 := Block50688.hc1625969, hpExp := Block50688.hpExp625969, ht := by decide },
  { original := ⟨50919, by norm_num⟩, p := 625979, hp := Block50688.hp625979, r := 69109, t := 431512, hrt := by decide, hc1 := Block50688.hc1625979, hpExp := Block50688.hpExp625979, ht := by decide },
  { original := ⟨50920, by norm_num⟩, p := 625997, hp := Block50688.hp625997, r := 313277, t := 298120, hrt := by decide, hc1 := Block50688.hc1625997, hpExp := Block50688.hpExp625997, ht := by decide },
  { original := ⟨50921, by norm_num⟩, p := 626009, hp := Block50688.hp626009, r := 110386, t := 132259, hrt := by decide, hc1 := Block50688.hc1626009, hpExp := Block50688.hpExp626009, ht := by decide },
  { original := ⟨50922, by norm_num⟩, p := 626033, hp := Block50688.hp626033, r := 51020, t := 363828, hrt := by decide, hc1 := Block50688.hc1626033, hpExp := Block50688.hpExp626033, ht := by decide },
  { original := ⟨50923, by norm_num⟩, p := 626033, hp := Block50688.hp626033, r := 77037, t := 511285, hrt := by decide, hc1 := Block50688.hc1626033, hpExp := Block50688.hpExp626033, ht := by decide },
  { original := ⟨50924, by norm_num⟩, p := 626033, hp := Block50688.hp626033, r := 555204, t := 376953, hrt := by decide, hc1 := Block50688.hc1626033, hpExp := Block50688.hpExp626033, ht := by decide },
  { original := ⟨50925, by norm_num⟩, p := 626051, hp := Block50688.hp626051, r := 594332, t := 188182, hrt := by decide, hc1 := Block50688.hc1626051, hpExp := Block50688.hpExp626051, ht := by decide },
  { original := ⟨50926, by norm_num⟩, p := 626113, hp := Block50688.hp626113, r := 344492, t := 260335, hrt := by decide, hc1 := Block50688.hc1626113, hpExp := Block50688.hpExp626113, ht := by decide },
  { original := ⟨50927, by norm_num⟩, p := 626117, hp := Block50688.hp626117, r := 577943, t := 304149, hrt := by decide, hc1 := Block50688.hc1626117, hpExp := Block50688.hpExp626117, ht := by decide },
  { original := ⟨50928, by norm_num⟩, p := 626147, hp := Block50688.hp626147, r := 520175, t := 108250, hrt := by decide, hc1 := Block50688.hc1626147, hpExp := Block50688.hpExp626147, ht := by decide },
  { original := ⟨50929, by norm_num⟩, p := 626159, hp := Block50688.hp626159, r := 129768, t := 134202, hrt := by decide, hc1 := Block50688.hc1626159, hpExp := Block50688.hpExp626159, ht := by decide },
  { original := ⟨50930, by norm_num⟩, p := 626189, hp := Block50688.hp626189, r := 295038, t := 419636, hrt := by decide, hc1 := Block50688.hc1626189, hpExp := Block50688.hpExp626189, ht := by decide },
  { original := ⟨50931, by norm_num⟩, p := 626189, hp := Block50688.hp626189, r := 521890, t := 475691, hrt := by decide, hc1 := Block50688.hc1626189, hpExp := Block50688.hpExp626189, ht := by decide },
  { original := ⟨50932, by norm_num⟩, p := 626189, hp := Block50688.hp626189, r := 561489, t := 357051, hrt := by decide, hc1 := Block50688.hc1626189, hpExp := Block50688.hpExp626189, ht := by decide },
  { original := ⟨50933, by norm_num⟩, p := 626191, hp := Block50688.hp626191, r := 170672, t := 475059, hrt := by decide, hc1 := Block50688.hc1626191, hpExp := Block50688.hpExp626191, ht := by decide },
  { original := ⟨50934, by norm_num⟩, p := 626201, hp := Block50688.hp626201, r := 269023, t := 333419, hrt := by decide, hc1 := Block50688.hc1626201, hpExp := Block50688.hpExp626201, ht := by decide },
  { original := ⟨50935, by norm_num⟩, p := 626239, hp := Block50688.hp626239, r := 289374, t := 46192, hrt := by decide, hc1 := Block50688.hc1626239, hpExp := Block50688.hpExp626239, ht := by decide },
  { original := ⟨50936, by norm_num⟩, p := 626261, hp := Block50688.hp626261, r := 267196, t := 153125, hrt := by decide, hc1 := Block50688.hc1626261, hpExp := Block50688.hpExp626261, ht := by decide },
  { original := ⟨50937, by norm_num⟩, p := 626317, hp := Block50688.hp626317, r := 436326, t := 329002, hrt := by decide, hc1 := Block50688.hc1626317, hpExp := Block50688.hpExp626317, ht := by decide },
  { original := ⟨50938, by norm_num⟩, p := 626323, hp := Block50688.hp626323, r := 335543, t := 485035, hrt := by decide, hc1 := Block50688.hc1626323, hpExp := Block50688.hpExp626323, ht := by decide },
  { original := ⟨50939, by norm_num⟩, p := 626341, hp := Block50688.hp626341, r := 395638, t := 232977, hrt := by decide, hc1 := Block50688.hc1626341, hpExp := Block50688.hpExp626341, ht := by decide },
  { original := ⟨50940, by norm_num⟩, p := 626341, hp := Block50688.hp626341, r := 436840, t := 470409, hrt := by decide, hc1 := Block50688.hc1626341, hpExp := Block50688.hpExp626341, ht := by decide },
  { original := ⟨50941, by norm_num⟩, p := 626341, hp := Block50688.hp626341, r := 467671, t := 549296, hrt := by decide, hc1 := Block50688.hc1626341, hpExp := Block50688.hpExp626341, ht := by decide },
  { original := ⟨50942, by norm_num⟩, p := 626363, hp := Block50688.hp626363, r := 339309, t := 425279, hrt := by decide, hc1 := Block50688.hc1626363, hpExp := Block50688.hpExp626363, ht := by decide },
  { original := ⟨50943, by norm_num⟩, p := 626393, hp := Block50688.hp626393, r := 170870, t := 566220, hrt := by decide, hc1 := Block50688.hc1626393, hpExp := Block50688.hpExp626393, ht := by decide },
  { original := ⟨50944, by norm_num⟩, p := 626477, hp := Block50688.hp626477, r := 66712, t := 9581, hrt := by decide, hc1 := Block50688.hc1626477, hpExp := Block50688.hpExp626477, ht := by decide },
  { original := ⟨50945, by norm_num⟩, p := 626477, hp := Block50688.hp626477, r := 240819, t := 624673, hrt := by decide, hc1 := Block50688.hc1626477, hpExp := Block50688.hpExp626477, ht := by decide },
  { original := ⟨50946, by norm_num⟩, p := 626477, hp := Block50688.hp626477, r := 493775, t := 618700, hrt := by decide, hc1 := Block50688.hc1626477, hpExp := Block50688.hpExp626477, ht := by decide },
  { original := ⟨50947, by norm_num⟩, p := 626489, hp := Block50688.hp626489, r := 197978, t := 50165, hrt := by decide, hc1 := Block50688.hc1626489, hpExp := Block50688.hpExp626489, ht := by decide },
  { original := ⟨50948, by norm_num⟩, p := 626519, hp := Block50688.hp626519, r := 248059, t := 192225, hrt := by decide, hc1 := Block50688.hc1626519, hpExp := Block50688.hpExp626519, ht := by decide },
  { original := ⟨50949, by norm_num⟩, p := 626539, hp := Block50688.hp626539, r := 177869, t := 623084, hrt := by decide, hc1 := Block50688.hc1626539, hpExp := Block50688.hpExp626539, ht := by decide },
  { original := ⟨50950, by norm_num⟩, p := 626581, hp := Block50688.hp626581, r := 257959, t := 374841, hrt := by decide, hc1 := Block50688.hc1626581, hpExp := Block50688.hpExp626581, ht := by decide },
  { original := ⟨50951, by norm_num⟩, p := 626597, hp := Block50688.hp626597, r := 540471, t := 493127, hrt := by decide, hc1 := Block50688.hc1626597, hpExp := Block50688.hpExp626597, ht := by decide },
  { original := ⟨50952, by norm_num⟩, p := 626597, hp := Block50688.hp626597, r := 568743, t := 586999, hrt := by decide, hc1 := Block50688.hc1626597, hpExp := Block50688.hpExp626597, ht := by decide },
  { original := ⟨50953, by norm_num⟩, p := 626597, hp := Block50688.hp626597, r := 583558, t := 173068, hrt := by decide, hc1 := Block50688.hc1626597, hpExp := Block50688.hpExp626597, ht := by decide },
  { original := ⟨50954, by norm_num⟩, p := 626599, hp := Block50688.hp626599, r := 265214, t := 409789, hrt := by decide, hc1 := Block50688.hc1626599, hpExp := Block50688.hpExp626599, ht := by decide },
  { original := ⟨50955, by norm_num⟩, p := 626609, hp := Block50688.hp626609, r := 380636, t := 71444, hrt := by decide, hc1 := Block50688.hc1626609, hpExp := Block50688.hpExp626609, ht := by decide },
  { original := ⟨50956, by norm_num⟩, p := 626609, hp := Block50688.hp626609, r := 444465, t := 584314, hrt := by decide, hc1 := Block50688.hc1626609, hpExp := Block50688.hpExp626609, ht := by decide },
  { original := ⟨50957, by norm_num⟩, p := 626609, hp := Block50688.hp626609, r := 586695, t := 597460, hrt := by decide, hc1 := Block50688.hc1626609, hpExp := Block50688.hpExp626609, ht := by decide },
  { original := ⟨50958, by norm_num⟩, p := 626611, hp := Block50688.hp626611, r := 135087, t := 11916, hrt := by decide, hc1 := Block50688.hc1626611, hpExp := Block50688.hpExp626611, ht := by decide },
  { original := ⟨50959, by norm_num⟩, p := 626623, hp := Block50688.hp626623, r := 48908, t := 199974, hrt := by decide, hc1 := Block50688.hc1626623, hpExp := Block50688.hpExp626623, ht := by decide },
  { original := ⟨50960, by norm_num⟩, p := 626623, hp := Block50688.hp626623, r := 75377, t := 549655, hrt := by decide, hc1 := Block50688.hc1626623, hpExp := Block50688.hpExp626623, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime50688 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert50688 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert50688_original : CertSeq 50688 cert50688 := by intro i; fin_cases i <;> rfl

theorem cert50688_rawRoot (i : Fin 256) : rawEval (cert50688 i).p (cert50688 i).r = 0 := by
  exact cert_rawRoot (cert50688 i)

@[simp] theorem prime50688_absNorm (i : Fin 256) :
    (prime50688 i).asIdeal.absNorm = (cert50688 i).p := by
  simp [prime50688]

@[simp] theorem prime50688_inertiaDeg (i : Fin 256) :
    (prime50688 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime50688]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert50688_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert50688_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime50688_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime50688_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
