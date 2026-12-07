import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block67584
theorem hp851891 : Nat.Prime 851891 := by norm_num
theorem hc1851891 : (K28Cubic.c1 : ZMod 851891) ≠ 0 := by decide
theorem hpExp851891 : ¬ 851891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851953 : Nat.Prime 851953 := by norm_num
theorem hc1851953 : (K28Cubic.c1 : ZMod 851953) ≠ 0 := by decide
theorem hpExp851953 : ¬ 851953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852011 : Nat.Prime 852011 := by norm_num
theorem hc1852011 : (K28Cubic.c1 : ZMod 852011) ≠ 0 := by decide
theorem hpExp852011 : ¬ 852011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852013 : Nat.Prime 852013 := by norm_num
theorem hc1852013 : (K28Cubic.c1 : ZMod 852013) ≠ 0 := by decide
theorem hpExp852013 : ¬ 852013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852031 : Nat.Prime 852031 := by norm_num
theorem hc1852031 : (K28Cubic.c1 : ZMod 852031) ≠ 0 := by decide
theorem hpExp852031 : ¬ 852031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852079 : Nat.Prime 852079 := by norm_num
theorem hc1852079 : (K28Cubic.c1 : ZMod 852079) ≠ 0 := by decide
theorem hpExp852079 : ¬ 852079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852101 : Nat.Prime 852101 := by norm_num
theorem hc1852101 : (K28Cubic.c1 : ZMod 852101) ≠ 0 := by decide
theorem hpExp852101 : ¬ 852101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852121 : Nat.Prime 852121 := by norm_num
theorem hc1852121 : (K28Cubic.c1 : ZMod 852121) ≠ 0 := by decide
theorem hpExp852121 : ¬ 852121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852143 : Nat.Prime 852143 := by norm_num
theorem hc1852143 : (K28Cubic.c1 : ZMod 852143) ≠ 0 := by decide
theorem hpExp852143 : ¬ 852143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852149 : Nat.Prime 852149 := by norm_num
theorem hc1852149 : (K28Cubic.c1 : ZMod 852149) ≠ 0 := by decide
theorem hpExp852149 : ¬ 852149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852179 : Nat.Prime 852179 := by norm_num
theorem hc1852179 : (K28Cubic.c1 : ZMod 852179) ≠ 0 := by decide
theorem hpExp852179 : ¬ 852179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852191 : Nat.Prime 852191 := by norm_num
theorem hc1852191 : (K28Cubic.c1 : ZMod 852191) ≠ 0 := by decide
theorem hpExp852191 : ¬ 852191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852197 : Nat.Prime 852197 := by norm_num
theorem hc1852197 : (K28Cubic.c1 : ZMod 852197) ≠ 0 := by decide
theorem hpExp852197 : ¬ 852197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852199 : Nat.Prime 852199 := by norm_num
theorem hc1852199 : (K28Cubic.c1 : ZMod 852199) ≠ 0 := by decide
theorem hpExp852199 : ¬ 852199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852211 : Nat.Prime 852211 := by norm_num
theorem hc1852211 : (K28Cubic.c1 : ZMod 852211) ≠ 0 := by decide
theorem hpExp852211 : ¬ 852211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852233 : Nat.Prime 852233 := by norm_num
theorem hc1852233 : (K28Cubic.c1 : ZMod 852233) ≠ 0 := by decide
theorem hpExp852233 : ¬ 852233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852259 : Nat.Prime 852259 := by norm_num
theorem hc1852259 : (K28Cubic.c1 : ZMod 852259) ≠ 0 := by decide
theorem hpExp852259 : ¬ 852259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852263 : Nat.Prime 852263 := by norm_num
theorem hc1852263 : (K28Cubic.c1 : ZMod 852263) ≠ 0 := by decide
theorem hpExp852263 : ¬ 852263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852287 : Nat.Prime 852287 := by norm_num
theorem hc1852287 : (K28Cubic.c1 : ZMod 852287) ≠ 0 := by decide
theorem hpExp852287 : ¬ 852287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852289 : Nat.Prime 852289 := by norm_num
theorem hc1852289 : (K28Cubic.c1 : ZMod 852289) ≠ 0 := by decide
theorem hpExp852289 : ¬ 852289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852301 : Nat.Prime 852301 := by norm_num
theorem hc1852301 : (K28Cubic.c1 : ZMod 852301) ≠ 0 := by decide
theorem hpExp852301 : ¬ 852301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852323 : Nat.Prime 852323 := by norm_num
theorem hc1852323 : (K28Cubic.c1 : ZMod 852323) ≠ 0 := by decide
theorem hpExp852323 : ¬ 852323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852391 : Nat.Prime 852391 := by norm_num
theorem hc1852391 : (K28Cubic.c1 : ZMod 852391) ≠ 0 := by decide
theorem hpExp852391 : ¬ 852391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852409 : Nat.Prime 852409 := by norm_num
theorem hc1852409 : (K28Cubic.c1 : ZMod 852409) ≠ 0 := by decide
theorem hpExp852409 : ¬ 852409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852457 : Nat.Prime 852457 := by norm_num
theorem hc1852457 : (K28Cubic.c1 : ZMod 852457) ≠ 0 := by decide
theorem hpExp852457 : ¬ 852457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852463 : Nat.Prime 852463 := by norm_num
theorem hc1852463 : (K28Cubic.c1 : ZMod 852463) ≠ 0 := by decide
theorem hpExp852463 : ¬ 852463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852559 : Nat.Prime 852559 := by norm_num
theorem hc1852559 : (K28Cubic.c1 : ZMod 852559) ≠ 0 := by decide
theorem hpExp852559 : ¬ 852559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852569 : Nat.Prime 852569 := by norm_num
theorem hc1852569 : (K28Cubic.c1 : ZMod 852569) ≠ 0 := by decide
theorem hpExp852569 : ¬ 852569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852581 : Nat.Prime 852581 := by norm_num
theorem hc1852581 : (K28Cubic.c1 : ZMod 852581) ≠ 0 := by decide
theorem hpExp852581 : ¬ 852581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852583 : Nat.Prime 852583 := by norm_num
theorem hc1852583 : (K28Cubic.c1 : ZMod 852583) ≠ 0 := by decide
theorem hpExp852583 : ¬ 852583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852613 : Nat.Prime 852613 := by norm_num
theorem hc1852613 : (K28Cubic.c1 : ZMod 852613) ≠ 0 := by decide
theorem hpExp852613 : ¬ 852613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852617 : Nat.Prime 852617 := by norm_num
theorem hc1852617 : (K28Cubic.c1 : ZMod 852617) ≠ 0 := by decide
theorem hpExp852617 : ¬ 852617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852689 : Nat.Prime 852689 := by norm_num
theorem hc1852689 : (K28Cubic.c1 : ZMod 852689) ≠ 0 := by decide
theorem hpExp852689 : ¬ 852689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852749 : Nat.Prime 852749 := by norm_num
theorem hc1852749 : (K28Cubic.c1 : ZMod 852749) ≠ 0 := by decide
theorem hpExp852749 : ¬ 852749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852751 : Nat.Prime 852751 := by norm_num
theorem hc1852751 : (K28Cubic.c1 : ZMod 852751) ≠ 0 := by decide
theorem hpExp852751 : ¬ 852751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852763 : Nat.Prime 852763 := by norm_num
theorem hc1852763 : (K28Cubic.c1 : ZMod 852763) ≠ 0 := by decide
theorem hpExp852763 : ¬ 852763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852769 : Nat.Prime 852769 := by norm_num
theorem hc1852769 : (K28Cubic.c1 : ZMod 852769) ≠ 0 := by decide
theorem hpExp852769 : ¬ 852769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852809 : Nat.Prime 852809 := by norm_num
theorem hc1852809 : (K28Cubic.c1 : ZMod 852809) ≠ 0 := by decide
theorem hpExp852809 : ¬ 852809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852847 : Nat.Prime 852847 := by norm_num
theorem hc1852847 : (K28Cubic.c1 : ZMod 852847) ≠ 0 := by decide
theorem hpExp852847 : ¬ 852847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852851 : Nat.Prime 852851 := by norm_num
theorem hc1852851 : (K28Cubic.c1 : ZMod 852851) ≠ 0 := by decide
theorem hpExp852851 : ¬ 852851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852871 : Nat.Prime 852871 := by norm_num
theorem hc1852871 : (K28Cubic.c1 : ZMod 852871) ≠ 0 := by decide
theorem hpExp852871 : ¬ 852871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852881 : Nat.Prime 852881 := by norm_num
theorem hc1852881 : (K28Cubic.c1 : ZMod 852881) ≠ 0 := by decide
theorem hpExp852881 : ¬ 852881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852893 : Nat.Prime 852893 := by norm_num
theorem hc1852893 : (K28Cubic.c1 : ZMod 852893) ≠ 0 := by decide
theorem hpExp852893 : ¬ 852893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852913 : Nat.Prime 852913 := by norm_num
theorem hc1852913 : (K28Cubic.c1 : ZMod 852913) ≠ 0 := by decide
theorem hpExp852913 : ¬ 852913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852937 : Nat.Prime 852937 := by norm_num
theorem hc1852937 : (K28Cubic.c1 : ZMod 852937) ≠ 0 := by decide
theorem hpExp852937 : ¬ 852937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852953 : Nat.Prime 852953 := by norm_num
theorem hc1852953 : (K28Cubic.c1 : ZMod 852953) ≠ 0 := by decide
theorem hpExp852953 : ¬ 852953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852959 : Nat.Prime 852959 := by norm_num
theorem hc1852959 : (K28Cubic.c1 : ZMod 852959) ≠ 0 := by decide
theorem hpExp852959 : ¬ 852959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp852997 : Nat.Prime 852997 := by norm_num
theorem hc1852997 : (K28Cubic.c1 : ZMod 852997) ≠ 0 := by decide
theorem hpExp852997 : ¬ 852997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 852997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853031 : Nat.Prime 853031 := by norm_num
theorem hc1853031 : (K28Cubic.c1 : ZMod 853031) ≠ 0 := by decide
theorem hpExp853031 : ¬ 853031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853049 : Nat.Prime 853049 := by norm_num
theorem hc1853049 : (K28Cubic.c1 : ZMod 853049) ≠ 0 := by decide
theorem hpExp853049 : ¬ 853049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853079 : Nat.Prime 853079 := by norm_num
theorem hc1853079 : (K28Cubic.c1 : ZMod 853079) ≠ 0 := by decide
theorem hpExp853079 : ¬ 853079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853091 : Nat.Prime 853091 := by norm_num
theorem hc1853091 : (K28Cubic.c1 : ZMod 853091) ≠ 0 := by decide
theorem hpExp853091 : ¬ 853091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853133 : Nat.Prime 853133 := by norm_num
theorem hc1853133 : (K28Cubic.c1 : ZMod 853133) ≠ 0 := by decide
theorem hpExp853133 : ¬ 853133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853159 : Nat.Prime 853159 := by norm_num
theorem hc1853159 : (K28Cubic.c1 : ZMod 853159) ≠ 0 := by decide
theorem hpExp853159 : ¬ 853159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853189 : Nat.Prime 853189 := by norm_num
theorem hc1853189 : (K28Cubic.c1 : ZMod 853189) ≠ 0 := by decide
theorem hpExp853189 : ¬ 853189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853211 : Nat.Prime 853211 := by norm_num
theorem hc1853211 : (K28Cubic.c1 : ZMod 853211) ≠ 0 := by decide
theorem hpExp853211 : ¬ 853211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853241 : Nat.Prime 853241 := by norm_num
theorem hc1853241 : (K28Cubic.c1 : ZMod 853241) ≠ 0 := by decide
theorem hpExp853241 : ¬ 853241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853289 : Nat.Prime 853289 := by norm_num
theorem hc1853289 : (K28Cubic.c1 : ZMod 853289) ≠ 0 := by decide
theorem hpExp853289 : ¬ 853289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853319 : Nat.Prime 853319 := by norm_num
theorem hc1853319 : (K28Cubic.c1 : ZMod 853319) ≠ 0 := by decide
theorem hpExp853319 : ¬ 853319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853357 : Nat.Prime 853357 := by norm_num
theorem hc1853357 : (K28Cubic.c1 : ZMod 853357) ≠ 0 := by decide
theorem hpExp853357 : ¬ 853357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853439 : Nat.Prime 853439 := by norm_num
theorem hc1853439 : (K28Cubic.c1 : ZMod 853439) ≠ 0 := by decide
theorem hpExp853439 : ¬ 853439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853481 : Nat.Prime 853481 := by norm_num
theorem hc1853481 : (K28Cubic.c1 : ZMod 853481) ≠ 0 := by decide
theorem hpExp853481 : ¬ 853481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853493 : Nat.Prime 853493 := by norm_num
theorem hc1853493 : (K28Cubic.c1 : ZMod 853493) ≠ 0 := by decide
theorem hpExp853493 : ¬ 853493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853529 : Nat.Prime 853529 := by norm_num
theorem hc1853529 : (K28Cubic.c1 : ZMod 853529) ≠ 0 := by decide
theorem hpExp853529 : ¬ 853529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853547 : Nat.Prime 853547 := by norm_num
theorem hc1853547 : (K28Cubic.c1 : ZMod 853547) ≠ 0 := by decide
theorem hpExp853547 : ¬ 853547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853571 : Nat.Prime 853571 := by norm_num
theorem hc1853571 : (K28Cubic.c1 : ZMod 853571) ≠ 0 := by decide
theorem hpExp853571 : ¬ 853571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853637 : Nat.Prime 853637 := by norm_num
theorem hc1853637 : (K28Cubic.c1 : ZMod 853637) ≠ 0 := by decide
theorem hpExp853637 : ¬ 853637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853669 : Nat.Prime 853669 := by norm_num
theorem hc1853669 : (K28Cubic.c1 : ZMod 853669) ≠ 0 := by decide
theorem hpExp853669 : ¬ 853669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853717 : Nat.Prime 853717 := by norm_num
theorem hc1853717 : (K28Cubic.c1 : ZMod 853717) ≠ 0 := by decide
theorem hpExp853717 : ¬ 853717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853733 : Nat.Prime 853733 := by norm_num
theorem hc1853733 : (K28Cubic.c1 : ZMod 853733) ≠ 0 := by decide
theorem hpExp853733 : ¬ 853733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853739 : Nat.Prime 853739 := by norm_num
theorem hc1853739 : (K28Cubic.c1 : ZMod 853739) ≠ 0 := by decide
theorem hpExp853739 : ¬ 853739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853763 : Nat.Prime 853763 := by norm_num
theorem hc1853763 : (K28Cubic.c1 : ZMod 853763) ≠ 0 := by decide
theorem hpExp853763 : ¬ 853763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853793 : Nat.Prime 853793 := by norm_num
theorem hc1853793 : (K28Cubic.c1 : ZMod 853793) ≠ 0 := by decide
theorem hpExp853793 : ¬ 853793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853807 : Nat.Prime 853807 := by norm_num
theorem hc1853807 : (K28Cubic.c1 : ZMod 853807) ≠ 0 := by decide
theorem hpExp853807 : ¬ 853807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853813 : Nat.Prime 853813 := by norm_num
theorem hc1853813 : (K28Cubic.c1 : ZMod 853813) ≠ 0 := by decide
theorem hpExp853813 : ¬ 853813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853823 : Nat.Prime 853823 := by norm_num
theorem hc1853823 : (K28Cubic.c1 : ZMod 853823) ≠ 0 := by decide
theorem hpExp853823 : ¬ 853823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853843 : Nat.Prime 853843 := by norm_num
theorem hc1853843 : (K28Cubic.c1 : ZMod 853843) ≠ 0 := by decide
theorem hpExp853843 : ¬ 853843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853873 : Nat.Prime 853873 := by norm_num
theorem hc1853873 : (K28Cubic.c1 : ZMod 853873) ≠ 0 := by decide
theorem hpExp853873 : ¬ 853873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853901 : Nat.Prime 853901 := by norm_num
theorem hc1853901 : (K28Cubic.c1 : ZMod 853901) ≠ 0 := by decide
theorem hpExp853901 : ¬ 853901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853903 : Nat.Prime 853903 := by norm_num
theorem hc1853903 : (K28Cubic.c1 : ZMod 853903) ≠ 0 := by decide
theorem hpExp853903 : ¬ 853903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853933 : Nat.Prime 853933 := by norm_num
theorem hc1853933 : (K28Cubic.c1 : ZMod 853933) ≠ 0 := by decide
theorem hpExp853933 : ¬ 853933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853969 : Nat.Prime 853969 := by norm_num
theorem hc1853969 : (K28Cubic.c1 : ZMod 853969) ≠ 0 := by decide
theorem hpExp853969 : ¬ 853969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853981 : Nat.Prime 853981 := by norm_num
theorem hc1853981 : (K28Cubic.c1 : ZMod 853981) ≠ 0 := by decide
theorem hpExp853981 : ¬ 853981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp853999 : Nat.Prime 853999 := by norm_num
theorem hc1853999 : (K28Cubic.c1 : ZMod 853999) ≠ 0 := by decide
theorem hpExp853999 : ¬ 853999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 853999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854041 : Nat.Prime 854041 := by norm_num
theorem hc1854041 : (K28Cubic.c1 : ZMod 854041) ≠ 0 := by decide
theorem hpExp854041 : ¬ 854041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854053 : Nat.Prime 854053 := by norm_num
theorem hc1854053 : (K28Cubic.c1 : ZMod 854053) ≠ 0 := by decide
theorem hpExp854053 : ¬ 854053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854083 : Nat.Prime 854083 := by norm_num
theorem hc1854083 : (K28Cubic.c1 : ZMod 854083) ≠ 0 := by decide
theorem hpExp854083 : ¬ 854083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854089 : Nat.Prime 854089 := by norm_num
theorem hc1854089 : (K28Cubic.c1 : ZMod 854089) ≠ 0 := by decide
theorem hpExp854089 : ¬ 854089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854099 : Nat.Prime 854099 := by norm_num
theorem hc1854099 : (K28Cubic.c1 : ZMod 854099) ≠ 0 := by decide
theorem hpExp854099 : ¬ 854099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854111 : Nat.Prime 854111 := by norm_num
theorem hc1854111 : (K28Cubic.c1 : ZMod 854111) ≠ 0 := by decide
theorem hpExp854111 : ¬ 854111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854123 : Nat.Prime 854123 := by norm_num
theorem hc1854123 : (K28Cubic.c1 : ZMod 854123) ≠ 0 := by decide
theorem hpExp854123 : ¬ 854123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854129 : Nat.Prime 854129 := by norm_num
theorem hc1854129 : (K28Cubic.c1 : ZMod 854129) ≠ 0 := by decide
theorem hpExp854129 : ¬ 854129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854141 : Nat.Prime 854141 := by norm_num
theorem hc1854141 : (K28Cubic.c1 : ZMod 854141) ≠ 0 := by decide
theorem hpExp854141 : ¬ 854141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854149 : Nat.Prime 854149 := by norm_num
theorem hc1854149 : (K28Cubic.c1 : ZMod 854149) ≠ 0 := by decide
theorem hpExp854149 : ¬ 854149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854171 : Nat.Prime 854171 := by norm_num
theorem hc1854171 : (K28Cubic.c1 : ZMod 854171) ≠ 0 := by decide
theorem hpExp854171 : ¬ 854171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854263 : Nat.Prime 854263 := by norm_num
theorem hc1854263 : (K28Cubic.c1 : ZMod 854263) ≠ 0 := by decide
theorem hpExp854263 : ¬ 854263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854299 : Nat.Prime 854299 := by norm_num
theorem hc1854299 : (K28Cubic.c1 : ZMod 854299) ≠ 0 := by decide
theorem hpExp854299 : ¬ 854299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854303 : Nat.Prime 854303 := by norm_num
theorem hc1854303 : (K28Cubic.c1 : ZMod 854303) ≠ 0 := by decide
theorem hpExp854303 : ¬ 854303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854323 : Nat.Prime 854323 := by norm_num
theorem hc1854323 : (K28Cubic.c1 : ZMod 854323) ≠ 0 := by decide
theorem hpExp854323 : ¬ 854323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854327 : Nat.Prime 854327 := by norm_num
theorem hc1854327 : (K28Cubic.c1 : ZMod 854327) ≠ 0 := by decide
theorem hpExp854327 : ¬ 854327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854333 : Nat.Prime 854333 := by norm_num
theorem hc1854333 : (K28Cubic.c1 : ZMod 854333) ≠ 0 := by decide
theorem hpExp854333 : ¬ 854333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854351 : Nat.Prime 854351 := by norm_num
theorem hc1854351 : (K28Cubic.c1 : ZMod 854351) ≠ 0 := by decide
theorem hpExp854351 : ¬ 854351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854383 : Nat.Prime 854383 := by norm_num
theorem hc1854383 : (K28Cubic.c1 : ZMod 854383) ≠ 0 := by decide
theorem hpExp854383 : ¬ 854383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854407 : Nat.Prime 854407 := by norm_num
theorem hc1854407 : (K28Cubic.c1 : ZMod 854407) ≠ 0 := by decide
theorem hpExp854407 : ¬ 854407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854423 : Nat.Prime 854423 := by norm_num
theorem hc1854423 : (K28Cubic.c1 : ZMod 854423) ≠ 0 := by decide
theorem hpExp854423 : ¬ 854423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854459 : Nat.Prime 854459 := by norm_num
theorem hc1854459 : (K28Cubic.c1 : ZMod 854459) ≠ 0 := by decide
theorem hpExp854459 : ¬ 854459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854461 : Nat.Prime 854461 := by norm_num
theorem hc1854461 : (K28Cubic.c1 : ZMod 854461) ≠ 0 := by decide
theorem hpExp854461 : ¬ 854461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854467 : Nat.Prime 854467 := by norm_num
theorem hc1854467 : (K28Cubic.c1 : ZMod 854467) ≠ 0 := by decide
theorem hpExp854467 : ¬ 854467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854527 : Nat.Prime 854527 := by norm_num
theorem hc1854527 : (K28Cubic.c1 : ZMod 854527) ≠ 0 := by decide
theorem hpExp854527 : ¬ 854527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854587 : Nat.Prime 854587 := by norm_num
theorem hc1854587 : (K28Cubic.c1 : ZMod 854587) ≠ 0 := by decide
theorem hpExp854587 : ¬ 854587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854593 : Nat.Prime 854593 := by norm_num
theorem hc1854593 : (K28Cubic.c1 : ZMod 854593) ≠ 0 := by decide
theorem hpExp854593 : ¬ 854593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854617 : Nat.Prime 854617 := by norm_num
theorem hc1854617 : (K28Cubic.c1 : ZMod 854617) ≠ 0 := by decide
theorem hpExp854617 : ¬ 854617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854621 : Nat.Prime 854621 := by norm_num
theorem hc1854621 : (K28Cubic.c1 : ZMod 854621) ≠ 0 := by decide
theorem hpExp854621 : ¬ 854621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854629 : Nat.Prime 854629 := by norm_num
theorem hc1854629 : (K28Cubic.c1 : ZMod 854629) ≠ 0 := by decide
theorem hpExp854629 : ¬ 854629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854647 : Nat.Prime 854647 := by norm_num
theorem hc1854647 : (K28Cubic.c1 : ZMod 854647) ≠ 0 := by decide
theorem hpExp854647 : ¬ 854647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854713 : Nat.Prime 854713 := by norm_num
theorem hc1854713 : (K28Cubic.c1 : ZMod 854713) ≠ 0 := by decide
theorem hpExp854713 : ¬ 854713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854729 : Nat.Prime 854729 := by norm_num
theorem hc1854729 : (K28Cubic.c1 : ZMod 854729) ≠ 0 := by decide
theorem hpExp854729 : ¬ 854729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854747 : Nat.Prime 854747 := by norm_num
theorem hc1854747 : (K28Cubic.c1 : ZMod 854747) ≠ 0 := by decide
theorem hpExp854747 : ¬ 854747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854771 : Nat.Prime 854771 := by norm_num
theorem hc1854771 : (K28Cubic.c1 : ZMod 854771) ≠ 0 := by decide
theorem hpExp854771 : ¬ 854771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854801 : Nat.Prime 854801 := by norm_num
theorem hc1854801 : (K28Cubic.c1 : ZMod 854801) ≠ 0 := by decide
theorem hpExp854801 : ¬ 854801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854807 : Nat.Prime 854807 := by norm_num
theorem hc1854807 : (K28Cubic.c1 : ZMod 854807) ≠ 0 := by decide
theorem hpExp854807 : ¬ 854807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854849 : Nat.Prime 854849 := by norm_num
theorem hc1854849 : (K28Cubic.c1 : ZMod 854849) ≠ 0 := by decide
theorem hpExp854849 : ¬ 854849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854869 : Nat.Prime 854869 := by norm_num
theorem hc1854869 : (K28Cubic.c1 : ZMod 854869) ≠ 0 := by decide
theorem hpExp854869 : ¬ 854869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854881 : Nat.Prime 854881 := by norm_num
theorem hc1854881 : (K28Cubic.c1 : ZMod 854881) ≠ 0 := by decide
theorem hpExp854881 : ¬ 854881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854899 : Nat.Prime 854899 := by norm_num
theorem hc1854899 : (K28Cubic.c1 : ZMod 854899) ≠ 0 := by decide
theorem hpExp854899 : ¬ 854899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854921 : Nat.Prime 854921 := by norm_num
theorem hc1854921 : (K28Cubic.c1 : ZMod 854921) ≠ 0 := by decide
theorem hpExp854921 : ¬ 854921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854923 : Nat.Prime 854923 := by norm_num
theorem hc1854923 : (K28Cubic.c1 : ZMod 854923) ≠ 0 := by decide
theorem hpExp854923 : ¬ 854923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854927 : Nat.Prime 854927 := by norm_num
theorem hc1854927 : (K28Cubic.c1 : ZMod 854927) ≠ 0 := by decide
theorem hpExp854927 : ¬ 854927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854957 : Nat.Prime 854957 := by norm_num
theorem hc1854957 : (K28Cubic.c1 : ZMod 854957) ≠ 0 := by decide
theorem hpExp854957 : ¬ 854957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854963 : Nat.Prime 854963 := by norm_num
theorem hc1854963 : (K28Cubic.c1 : ZMod 854963) ≠ 0 := by decide
theorem hpExp854963 : ¬ 854963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp854993 : Nat.Prime 854993 := by norm_num
theorem hc1854993 : (K28Cubic.c1 : ZMod 854993) ≠ 0 := by decide
theorem hpExp854993 : ¬ 854993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 854993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855059 : Nat.Prime 855059 := by norm_num
theorem hc1855059 : (K28Cubic.c1 : ZMod 855059) ≠ 0 := by decide
theorem hpExp855059 : ¬ 855059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855061 : Nat.Prime 855061 := by norm_num
theorem hc1855061 : (K28Cubic.c1 : ZMod 855061) ≠ 0 := by decide
theorem hpExp855061 : ¬ 855061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855079 : Nat.Prime 855079 := by norm_num
theorem hc1855079 : (K28Cubic.c1 : ZMod 855079) ≠ 0 := by decide
theorem hpExp855079 : ¬ 855079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855089 : Nat.Prime 855089 := by norm_num
theorem hc1855089 : (K28Cubic.c1 : ZMod 855089) ≠ 0 := by decide
theorem hpExp855089 : ¬ 855089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855119 : Nat.Prime 855119 := by norm_num
theorem hc1855119 : (K28Cubic.c1 : ZMod 855119) ≠ 0 := by decide
theorem hpExp855119 : ¬ 855119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855131 : Nat.Prime 855131 := by norm_num
theorem hc1855131 : (K28Cubic.c1 : ZMod 855131) ≠ 0 := by decide
theorem hpExp855131 : ¬ 855131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855143 : Nat.Prime 855143 := by norm_num
theorem hc1855143 : (K28Cubic.c1 : ZMod 855143) ≠ 0 := by decide
theorem hpExp855143 : ¬ 855143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855191 : Nat.Prime 855191 := by norm_num
theorem hc1855191 : (K28Cubic.c1 : ZMod 855191) ≠ 0 := by decide
theorem hpExp855191 : ¬ 855191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855203 : Nat.Prime 855203 := by norm_num
theorem hc1855203 : (K28Cubic.c1 : ZMod 855203) ≠ 0 := by decide
theorem hpExp855203 : ¬ 855203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855221 : Nat.Prime 855221 := by norm_num
theorem hc1855221 : (K28Cubic.c1 : ZMod 855221) ≠ 0 := by decide
theorem hpExp855221 : ¬ 855221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855229 : Nat.Prime 855229 := by norm_num
theorem hc1855229 : (K28Cubic.c1 : ZMod 855229) ≠ 0 := by decide
theorem hpExp855229 : ¬ 855229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855241 : Nat.Prime 855241 := by norm_num
theorem hc1855241 : (K28Cubic.c1 : ZMod 855241) ≠ 0 := by decide
theorem hpExp855241 : ¬ 855241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855269 : Nat.Prime 855269 := by norm_num
theorem hc1855269 : (K28Cubic.c1 : ZMod 855269) ≠ 0 := by decide
theorem hpExp855269 : ¬ 855269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855277 : Nat.Prime 855277 := by norm_num
theorem hc1855277 : (K28Cubic.c1 : ZMod 855277) ≠ 0 := by decide
theorem hpExp855277 : ¬ 855277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855293 : Nat.Prime 855293 := by norm_num
theorem hc1855293 : (K28Cubic.c1 : ZMod 855293) ≠ 0 := by decide
theorem hpExp855293 : ¬ 855293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855307 : Nat.Prime 855307 := by norm_num
theorem hc1855307 : (K28Cubic.c1 : ZMod 855307) ≠ 0 := by decide
theorem hpExp855307 : ¬ 855307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855311 : Nat.Prime 855311 := by norm_num
theorem hc1855311 : (K28Cubic.c1 : ZMod 855311) ≠ 0 := by decide
theorem hpExp855311 : ¬ 855311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855317 : Nat.Prime 855317 := by norm_num
theorem hc1855317 : (K28Cubic.c1 : ZMod 855317) ≠ 0 := by decide
theorem hpExp855317 : ¬ 855317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855331 : Nat.Prime 855331 := by norm_num
theorem hc1855331 : (K28Cubic.c1 : ZMod 855331) ≠ 0 := by decide
theorem hpExp855331 : ¬ 855331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855359 : Nat.Prime 855359 := by norm_num
theorem hc1855359 : (K28Cubic.c1 : ZMod 855359) ≠ 0 := by decide
theorem hpExp855359 : ¬ 855359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855373 : Nat.Prime 855373 := by norm_num
theorem hc1855373 : (K28Cubic.c1 : ZMod 855373) ≠ 0 := by decide
theorem hpExp855373 : ¬ 855373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855377 : Nat.Prime 855377 := by norm_num
theorem hc1855377 : (K28Cubic.c1 : ZMod 855377) ≠ 0 := by decide
theorem hpExp855377 : ¬ 855377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855391 : Nat.Prime 855391 := by norm_num
theorem hc1855391 : (K28Cubic.c1 : ZMod 855391) ≠ 0 := by decide
theorem hpExp855391 : ¬ 855391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855397 : Nat.Prime 855397 := by norm_num
theorem hc1855397 : (K28Cubic.c1 : ZMod 855397) ≠ 0 := by decide
theorem hpExp855397 : ¬ 855397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855401 : Nat.Prime 855401 := by norm_num
theorem hc1855401 : (K28Cubic.c1 : ZMod 855401) ≠ 0 := by decide
theorem hpExp855401 : ¬ 855401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855419 : Nat.Prime 855419 := by norm_num
theorem hc1855419 : (K28Cubic.c1 : ZMod 855419) ≠ 0 := by decide
theorem hpExp855419 : ¬ 855419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855427 : Nat.Prime 855427 := by norm_num
theorem hc1855427 : (K28Cubic.c1 : ZMod 855427) ≠ 0 := by decide
theorem hpExp855427 : ¬ 855427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855431 : Nat.Prime 855431 := by norm_num
theorem hc1855431 : (K28Cubic.c1 : ZMod 855431) ≠ 0 := by decide
theorem hpExp855431 : ¬ 855431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855461 : Nat.Prime 855461 := by norm_num
theorem hc1855461 : (K28Cubic.c1 : ZMod 855461) ≠ 0 := by decide
theorem hpExp855461 : ¬ 855461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855467 : Nat.Prime 855467 := by norm_num
theorem hc1855467 : (K28Cubic.c1 : ZMod 855467) ≠ 0 := by decide
theorem hpExp855467 : ¬ 855467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855499 : Nat.Prime 855499 := by norm_num
theorem hc1855499 : (K28Cubic.c1 : ZMod 855499) ≠ 0 := by decide
theorem hpExp855499 : ¬ 855499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855511 : Nat.Prime 855511 := by norm_num
theorem hc1855511 : (K28Cubic.c1 : ZMod 855511) ≠ 0 := by decide
theorem hpExp855511 : ¬ 855511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855521 : Nat.Prime 855521 := by norm_num
theorem hc1855521 : (K28Cubic.c1 : ZMod 855521) ≠ 0 := by decide
theorem hpExp855521 : ¬ 855521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855527 : Nat.Prime 855527 := by norm_num
theorem hc1855527 : (K28Cubic.c1 : ZMod 855527) ≠ 0 := by decide
theorem hpExp855527 : ¬ 855527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855581 : Nat.Prime 855581 := by norm_num
theorem hc1855581 : (K28Cubic.c1 : ZMod 855581) ≠ 0 := by decide
theorem hpExp855581 : ¬ 855581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855601 : Nat.Prime 855601 := by norm_num
theorem hc1855601 : (K28Cubic.c1 : ZMod 855601) ≠ 0 := by decide
theorem hpExp855601 : ¬ 855601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855607 : Nat.Prime 855607 := by norm_num
theorem hc1855607 : (K28Cubic.c1 : ZMod 855607) ≠ 0 := by decide
theorem hpExp855607 : ¬ 855607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855619 : Nat.Prime 855619 := by norm_num
theorem hc1855619 : (K28Cubic.c1 : ZMod 855619) ≠ 0 := by decide
theorem hpExp855619 : ¬ 855619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855667 : Nat.Prime 855667 := by norm_num
theorem hc1855667 : (K28Cubic.c1 : ZMod 855667) ≠ 0 := by decide
theorem hpExp855667 : ¬ 855667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855683 : Nat.Prime 855683 := by norm_num
theorem hc1855683 : (K28Cubic.c1 : ZMod 855683) ≠ 0 := by decide
theorem hpExp855683 : ¬ 855683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855697 : Nat.Prime 855697 := by norm_num
theorem hc1855697 : (K28Cubic.c1 : ZMod 855697) ≠ 0 := by decide
theorem hpExp855697 : ¬ 855697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855709 : Nat.Prime 855709 := by norm_num
theorem hc1855709 : (K28Cubic.c1 : ZMod 855709) ≠ 0 := by decide
theorem hpExp855709 : ¬ 855709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp855719 : Nat.Prime 855719 := by norm_num
theorem hc1855719 : (K28Cubic.c1 : ZMod 855719) ≠ 0 := by decide
theorem hpExp855719 : ¬ 855719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 855719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block67584

/-- Raw-root certificates 67584 through 67839; original columns are stored explicitly. -/
def cert67584 : Fin 256 → RootCert := ![
  { original := ⟨67601, by norm_num⟩, p := 851891, hp := Block67584.hp851891, r := 129630, t := 741740, hrt := by decide, hc1 := Block67584.hc1851891, hpExp := Block67584.hpExp851891, ht := by decide },
  { original := ⟨67602, by norm_num⟩, p := 851891, hp := Block67584.hp851891, r := 457484, t := 622025, hrt := by decide, hc1 := Block67584.hc1851891, hpExp := Block67584.hpExp851891, ht := by decide },
  { original := ⟨67603, by norm_num⟩, p := 851891, hp := Block67584.hp851891, r := 639191, t := 340017, hrt := by decide, hc1 := Block67584.hc1851891, hpExp := Block67584.hpExp851891, ht := by decide },
  { original := ⟨67604, by norm_num⟩, p := 851953, hp := Block67584.hp851953, r := 488944, t := 661792, hrt := by decide, hc1 := Block67584.hc1851953, hpExp := Block67584.hpExp851953, ht := by decide },
  { original := ⟨67605, by norm_num⟩, p := 852011, hp := Block67584.hp852011, r := 148443, t := 540501, hrt := by decide, hc1 := Block67584.hc1852011, hpExp := Block67584.hpExp852011, ht := by decide },
  { original := ⟨67606, by norm_num⟩, p := 852013, hp := Block67584.hp852013, r := 239851, t := 554566, hrt := by decide, hc1 := Block67584.hc1852013, hpExp := Block67584.hpExp852013, ht := by decide },
  { original := ⟨67607, by norm_num⟩, p := 852031, hp := Block67584.hp852031, r := 569275, t := 455681, hrt := by decide, hc1 := Block67584.hc1852031, hpExp := Block67584.hpExp852031, ht := by decide },
  { original := ⟨67608, by norm_num⟩, p := 852079, hp := Block67584.hp852079, r := 246051, t := 809715, hrt := by decide, hc1 := Block67584.hc1852079, hpExp := Block67584.hpExp852079, ht := by decide },
  { original := ⟨67609, by norm_num⟩, p := 852101, hp := Block67584.hp852101, r := 205205, t := 577523, hrt := by decide, hc1 := Block67584.hc1852101, hpExp := Block67584.hpExp852101, ht := by decide },
  { original := ⟨67610, by norm_num⟩, p := 852121, hp := Block67584.hp852121, r := 2581, t := 362178, hrt := by decide, hc1 := Block67584.hc1852121, hpExp := Block67584.hpExp852121, ht := by decide },
  { original := ⟨67611, by norm_num⟩, p := 852143, hp := Block67584.hp852143, r := 307099, t := 531470, hrt := by decide, hc1 := Block67584.hc1852143, hpExp := Block67584.hpExp852143, ht := by decide },
  { original := ⟨67612, by norm_num⟩, p := 852143, hp := Block67584.hp852143, r := 408602, t := 656394, hrt := by decide, hc1 := Block67584.hc1852143, hpExp := Block67584.hpExp852143, ht := by decide },
  { original := ⟨67613, by norm_num⟩, p := 852143, hp := Block67584.hp852143, r := 824641, t := 516422, hrt := by decide, hc1 := Block67584.hc1852143, hpExp := Block67584.hpExp852143, ht := by decide },
  { original := ⟨67614, by norm_num⟩, p := 852149, hp := Block67584.hp852149, r := 93703, t := 319594, hrt := by decide, hc1 := Block67584.hc1852149, hpExp := Block67584.hpExp852149, ht := by decide },
  { original := ⟨67615, by norm_num⟩, p := 852149, hp := Block67584.hp852149, r := 322268, t := 290769, hrt := by decide, hc1 := Block67584.hc1852149, hpExp := Block67584.hpExp852149, ht := by decide },
  { original := ⟨67616, by norm_num⟩, p := 852149, hp := Block67584.hp852149, r := 689093, t := 241786, hrt := by decide, hc1 := Block67584.hc1852149, hpExp := Block67584.hpExp852149, ht := by decide },
  { original := ⟨67617, by norm_num⟩, p := 852179, hp := Block67584.hp852179, r := 802422, t := 422063, hrt := by decide, hc1 := Block67584.hc1852179, hpExp := Block67584.hpExp852179, ht := by decide },
  { original := ⟨67618, by norm_num⟩, p := 852191, hp := Block67584.hp852191, r := 462398, t := 312059, hrt := by decide, hc1 := Block67584.hc1852191, hpExp := Block67584.hpExp852191, ht := by decide },
  { original := ⟨67619, by norm_num⟩, p := 852191, hp := Block67584.hp852191, r := 538548, t := 323312, hrt := by decide, hc1 := Block67584.hc1852191, hpExp := Block67584.hpExp852191, ht := by decide },
  { original := ⟨67620, by norm_num⟩, p := 852191, hp := Block67584.hp852191, r := 621177, t := 216820, hrt := by decide, hc1 := Block67584.hc1852191, hpExp := Block67584.hpExp852191, ht := by decide },
  { original := ⟨67621, by norm_num⟩, p := 852197, hp := Block67584.hp852197, r := 134422, t := 571091, hrt := by decide, hc1 := Block67584.hc1852197, hpExp := Block67584.hpExp852197, ht := by decide },
  { original := ⟨67622, by norm_num⟩, p := 852197, hp := Block67584.hp852197, r := 256480, t := 761540, hrt := by decide, hc1 := Block67584.hc1852197, hpExp := Block67584.hpExp852197, ht := by decide },
  { original := ⟨67623, by norm_num⟩, p := 852197, hp := Block67584.hp852197, r := 500127, t := 371763, hrt := by decide, hc1 := Block67584.hc1852197, hpExp := Block67584.hpExp852197, ht := by decide },
  { original := ⟨67624, by norm_num⟩, p := 852199, hp := Block67584.hp852199, r := 616999, t := 171638, hrt := by decide, hc1 := Block67584.hc1852199, hpExp := Block67584.hpExp852199, ht := by decide },
  { original := ⟨67625, by norm_num⟩, p := 852211, hp := Block67584.hp852211, r := 340438, t := 19741, hrt := by decide, hc1 := Block67584.hc1852211, hpExp := Block67584.hpExp852211, ht := by decide },
  { original := ⟨67626, by norm_num⟩, p := 852233, hp := Block67584.hp852233, r := 535174, t := 3579, hrt := by decide, hc1 := Block67584.hc1852233, hpExp := Block67584.hpExp852233, ht := by decide },
  { original := ⟨67627, by norm_num⟩, p := 852233, hp := Block67584.hp852233, r := 583396, t := 1666, hrt := by decide, hc1 := Block67584.hc1852233, hpExp := Block67584.hpExp852233, ht := by decide },
  { original := ⟨67628, by norm_num⟩, p := 852233, hp := Block67584.hp852233, r := 779880, t := 846988, hrt := by decide, hc1 := Block67584.hc1852233, hpExp := Block67584.hpExp852233, ht := by decide },
  { original := ⟨67629, by norm_num⟩, p := 852259, hp := Block67584.hp852259, r := 116075, t := 491815, hrt := by decide, hc1 := Block67584.hc1852259, hpExp := Block67584.hpExp852259, ht := by decide },
  { original := ⟨67630, by norm_num⟩, p := 852263, hp := Block67584.hp852263, r := 615495, t := 812444, hrt := by decide, hc1 := Block67584.hc1852263, hpExp := Block67584.hpExp852263, ht := by decide },
  { original := ⟨67631, by norm_num⟩, p := 852287, hp := Block67584.hp852287, r := 89736, t := 762987, hrt := by decide, hc1 := Block67584.hc1852287, hpExp := Block67584.hpExp852287, ht := by decide },
  { original := ⟨67632, by norm_num⟩, p := 852287, hp := Block67584.hp852287, r := 569170, t := 748248, hrt := by decide, hc1 := Block67584.hc1852287, hpExp := Block67584.hpExp852287, ht := by decide },
  { original := ⟨67633, by norm_num⟩, p := 852287, hp := Block67584.hp852287, r := 678113, t := 193339, hrt := by decide, hc1 := Block67584.hc1852287, hpExp := Block67584.hpExp852287, ht := by decide },
  { original := ⟨67634, by norm_num⟩, p := 852289, hp := Block67584.hp852289, r := 633078, t := 150567, hrt := by decide, hc1 := Block67584.hc1852289, hpExp := Block67584.hpExp852289, ht := by decide },
  { original := ⟨67635, by norm_num⟩, p := 852301, hp := Block67584.hp852301, r := 192448, t := 298594, hrt := by decide, hc1 := Block67584.hc1852301, hpExp := Block67584.hpExp852301, ht := by decide },
  { original := ⟨67636, by norm_num⟩, p := 852323, hp := Block67584.hp852323, r := 204357, t := 596404, hrt := by decide, hc1 := Block67584.hc1852323, hpExp := Block67584.hpExp852323, ht := by decide },
  { original := ⟨67637, by norm_num⟩, p := 852391, hp := Block67584.hp852391, r := 741819, t := 597411, hrt := by decide, hc1 := Block67584.hc1852391, hpExp := Block67584.hpExp852391, ht := by decide },
  { original := ⟨67638, by norm_num⟩, p := 852409, hp := Block67584.hp852409, r := 111221, t := 813409, hrt := by decide, hc1 := Block67584.hc1852409, hpExp := Block67584.hpExp852409, ht := by decide },
  { original := ⟨67639, by norm_num⟩, p := 852409, hp := Block67584.hp852409, r := 390772, t := 616756, hrt := by decide, hc1 := Block67584.hc1852409, hpExp := Block67584.hpExp852409, ht := by decide },
  { original := ⟨67640, by norm_num⟩, p := 852409, hp := Block67584.hp852409, r := 707340, t := 274653, hrt := by decide, hc1 := Block67584.hc1852409, hpExp := Block67584.hpExp852409, ht := by decide },
  { original := ⟨67641, by norm_num⟩, p := 852457, hp := Block67584.hp852457, r := 488690, t := 630699, hrt := by decide, hc1 := Block67584.hc1852457, hpExp := Block67584.hpExp852457, ht := by decide },
  { original := ⟨67642, by norm_num⟩, p := 852463, hp := Block67584.hp852463, r := 739104, t := 106375, hrt := by decide, hc1 := Block67584.hc1852463, hpExp := Block67584.hpExp852463, ht := by decide },
  { original := ⟨67643, by norm_num⟩, p := 852559, hp := Block67584.hp852559, r := 691685, t := 668303, hrt := by decide, hc1 := Block67584.hc1852559, hpExp := Block67584.hpExp852559, ht := by decide },
  { original := ⟨67644, by norm_num⟩, p := 852569, hp := Block67584.hp852569, r := 12434, t := 87600, hrt := by decide, hc1 := Block67584.hc1852569, hpExp := Block67584.hpExp852569, ht := by decide },
  { original := ⟨67645, by norm_num⟩, p := 852569, hp := Block67584.hp852569, r := 650235, t := 486154, hrt := by decide, hc1 := Block67584.hc1852569, hpExp := Block67584.hpExp852569, ht := by decide },
  { original := ⟨67646, by norm_num⟩, p := 852569, hp := Block67584.hp852569, r := 742189, t := 278815, hrt := by decide, hc1 := Block67584.hc1852569, hpExp := Block67584.hpExp852569, ht := by decide },
  { original := ⟨67647, by norm_num⟩, p := 852581, hp := Block67584.hp852581, r := 157414, t := 536159, hrt := by decide, hc1 := Block67584.hc1852581, hpExp := Block67584.hpExp852581, ht := by decide },
  { original := ⟨67648, by norm_num⟩, p := 852581, hp := Block67584.hp852581, r := 399373, t := 843780, hrt := by decide, hc1 := Block67584.hc1852581, hpExp := Block67584.hpExp852581, ht := by decide },
  { original := ⟨67649, by norm_num⟩, p := 852581, hp := Block67584.hp852581, r := 616369, t := 325223, hrt := by decide, hc1 := Block67584.hc1852581, hpExp := Block67584.hpExp852581, ht := by decide },
  { original := ⟨67650, by norm_num⟩, p := 852583, hp := Block67584.hp852583, r := 533554, t := 21679, hrt := by decide, hc1 := Block67584.hc1852583, hpExp := Block67584.hpExp852583, ht := by decide },
  { original := ⟨67651, by norm_num⟩, p := 852613, hp := Block67584.hp852613, r := 608512, t := 596162, hrt := by decide, hc1 := Block67584.hc1852613, hpExp := Block67584.hpExp852613, ht := by decide },
  { original := ⟨67652, by norm_num⟩, p := 852617, hp := Block67584.hp852617, r := 657120, t := 65728, hrt := by decide, hc1 := Block67584.hc1852617, hpExp := Block67584.hpExp852617, ht := by decide },
  { original := ⟨67653, by norm_num⟩, p := 852689, hp := Block67584.hp852689, r := 499497, t := 58416, hrt := by decide, hc1 := Block67584.hc1852689, hpExp := Block67584.hpExp852689, ht := by decide },
  { original := ⟨67654, by norm_num⟩, p := 852749, hp := Block67584.hp852749, r := 216589, t := 552066, hrt := by decide, hc1 := Block67584.hc1852749, hpExp := Block67584.hpExp852749, ht := by decide },
  { original := ⟨67655, by norm_num⟩, p := 852751, hp := Block67584.hp852751, r := 160875, t := 708527, hrt := by decide, hc1 := Block67584.hc1852751, hpExp := Block67584.hpExp852751, ht := by decide },
  { original := ⟨67656, by norm_num⟩, p := 852763, hp := Block67584.hp852763, r := 256551, t := 441559, hrt := by decide, hc1 := Block67584.hc1852763, hpExp := Block67584.hpExp852763, ht := by decide },
  { original := ⟨67657, by norm_num⟩, p := 852769, hp := Block67584.hp852769, r := 477178, t := 433387, hrt := by decide, hc1 := Block67584.hc1852769, hpExp := Block67584.hpExp852769, ht := by decide },
  { original := ⟨67658, by norm_num⟩, p := 852769, hp := Block67584.hp852769, r := 537942, t := 296925, hrt := by decide, hc1 := Block67584.hc1852769, hpExp := Block67584.hpExp852769, ht := by decide },
  { original := ⟨67659, by norm_num⟩, p := 852769, hp := Block67584.hp852769, r := 708229, t := 122457, hrt := by decide, hc1 := Block67584.hc1852769, hpExp := Block67584.hpExp852769, ht := by decide },
  { original := ⟨67660, by norm_num⟩, p := 852809, hp := Block67584.hp852809, r := 816825, t := 436015, hrt := by decide, hc1 := Block67584.hc1852809, hpExp := Block67584.hpExp852809, ht := by decide },
  { original := ⟨67661, by norm_num⟩, p := 852847, hp := Block67584.hp852847, r := 49964, t := 620767, hrt := by decide, hc1 := Block67584.hc1852847, hpExp := Block67584.hpExp852847, ht := by decide },
  { original := ⟨67662, by norm_num⟩, p := 852847, hp := Block67584.hp852847, r := 603672, t := 253198, hrt := by decide, hc1 := Block67584.hc1852847, hpExp := Block67584.hpExp852847, ht := by decide },
  { original := ⟨67663, by norm_num⟩, p := 852847, hp := Block67584.hp852847, r := 649561, t := 831729, hrt := by decide, hc1 := Block67584.hc1852847, hpExp := Block67584.hpExp852847, ht := by decide },
  { original := ⟨67664, by norm_num⟩, p := 852851, hp := Block67584.hp852851, r := 157838, t := 560623, hrt := by decide, hc1 := Block67584.hc1852851, hpExp := Block67584.hpExp852851, ht := by decide },
  { original := ⟨67665, by norm_num⟩, p := 852851, hp := Block67584.hp852851, r := 226763, t := 570170, hrt := by decide, hc1 := Block67584.hc1852851, hpExp := Block67584.hpExp852851, ht := by decide },
  { original := ⟨67666, by norm_num⟩, p := 852851, hp := Block67584.hp852851, r := 682980, t := 574909, hrt := by decide, hc1 := Block67584.hc1852851, hpExp := Block67584.hpExp852851, ht := by decide },
  { original := ⟨67667, by norm_num⟩, p := 852871, hp := Block67584.hp852871, r := 344474, t := 555879, hrt := by decide, hc1 := Block67584.hc1852871, hpExp := Block67584.hpExp852871, ht := by decide },
  { original := ⟨67668, by norm_num⟩, p := 852871, hp := Block67584.hp852871, r := 637039, t := 433962, hrt := by decide, hc1 := Block67584.hc1852871, hpExp := Block67584.hpExp852871, ht := by decide },
  { original := ⟨67669, by norm_num⟩, p := 852871, hp := Block67584.hp852871, r := 689127, t := 715901, hrt := by decide, hc1 := Block67584.hc1852871, hpExp := Block67584.hpExp852871, ht := by decide },
  { original := ⟨67670, by norm_num⟩, p := 852881, hp := Block67584.hp852881, r := 47361, t := 476354, hrt := by decide, hc1 := Block67584.hc1852881, hpExp := Block67584.hpExp852881, ht := by decide },
  { original := ⟨67671, by norm_num⟩, p := 852893, hp := Block67584.hp852893, r := 405367, t := 276725, hrt := by decide, hc1 := Block67584.hc1852893, hpExp := Block67584.hpExp852893, ht := by decide },
  { original := ⟨67672, by norm_num⟩, p := 852913, hp := Block67584.hp852913, r := 410530, t := 365486, hrt := by decide, hc1 := Block67584.hc1852913, hpExp := Block67584.hpExp852913, ht := by decide },
  { original := ⟨67673, by norm_num⟩, p := 852937, hp := Block67584.hp852937, r := 602679, t := 723923, hrt := by decide, hc1 := Block67584.hc1852937, hpExp := Block67584.hpExp852937, ht := by decide },
  { original := ⟨67674, by norm_num⟩, p := 852953, hp := Block67584.hp852953, r := 176519, t := 595783, hrt := by decide, hc1 := Block67584.hc1852953, hpExp := Block67584.hpExp852953, ht := by decide },
  { original := ⟨67675, by norm_num⟩, p := 852959, hp := Block67584.hp852959, r := 636616, t := 305065, hrt := by decide, hc1 := Block67584.hc1852959, hpExp := Block67584.hpExp852959, ht := by decide },
  { original := ⟨67676, by norm_num⟩, p := 852997, hp := Block67584.hp852997, r := 171025, t := 389812, hrt := by decide, hc1 := Block67584.hc1852997, hpExp := Block67584.hpExp852997, ht := by decide },
  { original := ⟨67677, by norm_num⟩, p := 852997, hp := Block67584.hp852997, r := 700858, t := 494401, hrt := by decide, hc1 := Block67584.hc1852997, hpExp := Block67584.hpExp852997, ht := by decide },
  { original := ⟨67678, by norm_num⟩, p := 852997, hp := Block67584.hp852997, r := 719557, t := 821781, hrt := by decide, hc1 := Block67584.hc1852997, hpExp := Block67584.hpExp852997, ht := by decide },
  { original := ⟨67679, by norm_num⟩, p := 853031, hp := Block67584.hp853031, r := 681080, t := 852523, hrt := by decide, hc1 := Block67584.hc1853031, hpExp := Block67584.hpExp853031, ht := by decide },
  { original := ⟨67680, by norm_num⟩, p := 853031, hp := Block67584.hp853031, r := 782237, t := 649126, hrt := by decide, hc1 := Block67584.hc1853031, hpExp := Block67584.hpExp853031, ht := by decide },
  { original := ⟨67681, by norm_num⟩, p := 853031, hp := Block67584.hp853031, r := 836135, t := 204413, hrt := by decide, hc1 := Block67584.hc1853031, hpExp := Block67584.hpExp853031, ht := by decide },
  { original := ⟨67682, by norm_num⟩, p := 853049, hp := Block67584.hp853049, r := 200075, t := 325150, hrt := by decide, hc1 := Block67584.hc1853049, hpExp := Block67584.hpExp853049, ht := by decide },
  { original := ⟨67683, by norm_num⟩, p := 853079, hp := Block67584.hp853079, r := 423082, t := 596117, hrt := by decide, hc1 := Block67584.hc1853079, hpExp := Block67584.hpExp853079, ht := by decide },
  { original := ⟨67684, by norm_num⟩, p := 853091, hp := Block67584.hp853091, r := 461820, t := 492088, hrt := by decide, hc1 := Block67584.hc1853091, hpExp := Block67584.hpExp853091, ht := by decide },
  { original := ⟨67685, by norm_num⟩, p := 853133, hp := Block67584.hp853133, r := 7490, t := 145798, hrt := by decide, hc1 := Block67584.hc1853133, hpExp := Block67584.hpExp853133, ht := by decide },
  { original := ⟨67686, by norm_num⟩, p := 853159, hp := Block67584.hp853159, r := 32169, t := 710159, hrt := by decide, hc1 := Block67584.hc1853159, hpExp := Block67584.hpExp853159, ht := by decide },
  { original := ⟨67687, by norm_num⟩, p := 853189, hp := Block67584.hp853189, r := 305760, t := 68892, hrt := by decide, hc1 := Block67584.hc1853189, hpExp := Block67584.hpExp853189, ht := by decide },
  { original := ⟨67688, by norm_num⟩, p := 853211, hp := Block67584.hp853211, r := 646092, t := 18673, hrt := by decide, hc1 := Block67584.hc1853211, hpExp := Block67584.hpExp853211, ht := by decide },
  { original := ⟨67689, by norm_num⟩, p := 853241, hp := Block67584.hp853241, r := 560011, t := 773845, hrt := by decide, hc1 := Block67584.hc1853241, hpExp := Block67584.hpExp853241, ht := by decide },
  { original := ⟨67690, by norm_num⟩, p := 853289, hp := Block67584.hp853289, r := 538778, t := 229805, hrt := by decide, hc1 := Block67584.hc1853289, hpExp := Block67584.hpExp853289, ht := by decide },
  { original := ⟨67691, by norm_num⟩, p := 853319, hp := Block67584.hp853319, r := 89744, t := 725085, hrt := by decide, hc1 := Block67584.hc1853319, hpExp := Block67584.hpExp853319, ht := by decide },
  { original := ⟨67692, by norm_num⟩, p := 853319, hp := Block67584.hp853319, r := 636926, t := 60133, hrt := by decide, hc1 := Block67584.hc1853319, hpExp := Block67584.hpExp853319, ht := by decide },
  { original := ⟨67693, by norm_num⟩, p := 853319, hp := Block67584.hp853319, r := 851586, t := 68101, hrt := by decide, hc1 := Block67584.hc1853319, hpExp := Block67584.hpExp853319, ht := by decide },
  { original := ⟨67694, by norm_num⟩, p := 853357, hp := Block67584.hp853357, r := 159299, t := 745172, hrt := by decide, hc1 := Block67584.hc1853357, hpExp := Block67584.hpExp853357, ht := by decide },
  { original := ⟨67695, by norm_num⟩, p := 853439, hp := Block67584.hp853439, r := 566896, t := 695239, hrt := by decide, hc1 := Block67584.hc1853439, hpExp := Block67584.hpExp853439, ht := by decide },
  { original := ⟨67696, by norm_num⟩, p := 853481, hp := Block67584.hp853481, r := 601949, t := 846460, hrt := by decide, hc1 := Block67584.hc1853481, hpExp := Block67584.hpExp853481, ht := by decide },
  { original := ⟨67697, by norm_num⟩, p := 853493, hp := Block67584.hp853493, r := 497122, t := 246160, hrt := by decide, hc1 := Block67584.hc1853493, hpExp := Block67584.hpExp853493, ht := by decide },
  { original := ⟨67698, by norm_num⟩, p := 853529, hp := Block67584.hp853529, r := 644084, t := 358701, hrt := by decide, hc1 := Block67584.hc1853529, hpExp := Block67584.hpExp853529, ht := by decide },
  { original := ⟨67699, by norm_num⟩, p := 853547, hp := Block67584.hp853547, r := 147030, t := 435644, hrt := by decide, hc1 := Block67584.hc1853547, hpExp := Block67584.hpExp853547, ht := by decide },
  { original := ⟨67700, by norm_num⟩, p := 853547, hp := Block67584.hp853547, r := 169101, t := 727920, hrt := by decide, hc1 := Block67584.hc1853547, hpExp := Block67584.hpExp853547, ht := by decide },
  { original := ⟨67701, by norm_num⟩, p := 853547, hp := Block67584.hp853547, r := 329726, t := 543530, hrt := by decide, hc1 := Block67584.hc1853547, hpExp := Block67584.hpExp853547, ht := by decide },
  { original := ⟨67702, by norm_num⟩, p := 853571, hp := Block67584.hp853571, r := 180601, t := 845607, hrt := by decide, hc1 := Block67584.hc1853571, hpExp := Block67584.hpExp853571, ht := by decide },
  { original := ⟨67703, by norm_num⟩, p := 853637, hp := Block67584.hp853637, r := 198075, t := 697014, hrt := by decide, hc1 := Block67584.hc1853637, hpExp := Block67584.hpExp853637, ht := by decide },
  { original := ⟨67704, by norm_num⟩, p := 853637, hp := Block67584.hp853637, r := 257735, t := 791483, hrt := by decide, hc1 := Block67584.hc1853637, hpExp := Block67584.hpExp853637, ht := by decide },
  { original := ⟨67705, by norm_num⟩, p := 853637, hp := Block67584.hp853637, r := 649977, t := 218777, hrt := by decide, hc1 := Block67584.hc1853637, hpExp := Block67584.hpExp853637, ht := by decide },
  { original := ⟨67706, by norm_num⟩, p := 853669, hp := Block67584.hp853669, r := 556014, t := 444067, hrt := by decide, hc1 := Block67584.hc1853669, hpExp := Block67584.hpExp853669, ht := by decide },
  { original := ⟨67707, by norm_num⟩, p := 853717, hp := Block67584.hp853717, r := 615589, t := 679777, hrt := by decide, hc1 := Block67584.hc1853717, hpExp := Block67584.hpExp853717, ht := by decide },
  { original := ⟨67708, by norm_num⟩, p := 853733, hp := Block67584.hp853733, r := 566422, t := 155409, hrt := by decide, hc1 := Block67584.hc1853733, hpExp := Block67584.hpExp853733, ht := by decide },
  { original := ⟨67709, by norm_num⟩, p := 853739, hp := Block67584.hp853739, r := 12541, t := 64756, hrt := by decide, hc1 := Block67584.hc1853739, hpExp := Block67584.hpExp853739, ht := by decide },
  { original := ⟨67710, by norm_num⟩, p := 853739, hp := Block67584.hp853739, r := 458689, t := 834437, hrt := by decide, hc1 := Block67584.hc1853739, hpExp := Block67584.hpExp853739, ht := by decide },
  { original := ⟨67711, by norm_num⟩, p := 853739, hp := Block67584.hp853739, r := 637206, t := 808285, hrt := by decide, hc1 := Block67584.hc1853739, hpExp := Block67584.hpExp853739, ht := by decide },
  { original := ⟨67712, by norm_num⟩, p := 853763, hp := Block67584.hp853763, r := 595603, t := 633708, hrt := by decide, hc1 := Block67584.hc1853763, hpExp := Block67584.hpExp853763, ht := by decide },
  { original := ⟨67713, by norm_num⟩, p := 853793, hp := Block67584.hp853793, r := 26115, t := 472343, hrt := by decide, hc1 := Block67584.hc1853793, hpExp := Block67584.hpExp853793, ht := by decide },
  { original := ⟨67714, by norm_num⟩, p := 853807, hp := Block67584.hp853807, r := 444562, t := 272218, hrt := by decide, hc1 := Block67584.hc1853807, hpExp := Block67584.hpExp853807, ht := by decide },
  { original := ⟨67715, by norm_num⟩, p := 853813, hp := Block67584.hp853813, r := 229868, t := 293551, hrt := by decide, hc1 := Block67584.hc1853813, hpExp := Block67584.hpExp853813, ht := by decide },
  { original := ⟨67716, by norm_num⟩, p := 853823, hp := Block67584.hp853823, r := 387195, t := 494018, hrt := by decide, hc1 := Block67584.hc1853823, hpExp := Block67584.hpExp853823, ht := by decide },
  { original := ⟨67717, by norm_num⟩, p := 853843, hp := Block67584.hp853843, r := 27334, t := 6568, hrt := by decide, hc1 := Block67584.hc1853843, hpExp := Block67584.hpExp853843, ht := by decide },
  { original := ⟨67718, by norm_num⟩, p := 853873, hp := Block67584.hp853873, r := 373377, t := 409762, hrt := by decide, hc1 := Block67584.hc1853873, hpExp := Block67584.hpExp853873, ht := by decide },
  { original := ⟨67719, by norm_num⟩, p := 853901, hp := Block67584.hp853901, r := 324739, t := 435641, hrt := by decide, hc1 := Block67584.hc1853901, hpExp := Block67584.hpExp853901, ht := by decide },
  { original := ⟨67720, by norm_num⟩, p := 853901, hp := Block67584.hp853901, r := 354067, t := 37410, hrt := by decide, hc1 := Block67584.hc1853901, hpExp := Block67584.hpExp853901, ht := by decide },
  { original := ⟨67721, by norm_num⟩, p := 853901, hp := Block67584.hp853901, r := 746201, t := 380850, hrt := by decide, hc1 := Block67584.hc1853901, hpExp := Block67584.hpExp853901, ht := by decide },
  { original := ⟨67722, by norm_num⟩, p := 853903, hp := Block67584.hp853903, r := 173002, t := 607392, hrt := by decide, hc1 := Block67584.hc1853903, hpExp := Block67584.hpExp853903, ht := by decide },
  { original := ⟨67723, by norm_num⟩, p := 853903, hp := Block67584.hp853903, r := 177457, t := 125374, hrt := by decide, hc1 := Block67584.hc1853903, hpExp := Block67584.hpExp853903, ht := by decide },
  { original := ⟨67724, by norm_num⟩, p := 853903, hp := Block67584.hp853903, r := 280377, t := 121137, hrt := by decide, hc1 := Block67584.hc1853903, hpExp := Block67584.hpExp853903, ht := by decide },
  { original := ⟨67725, by norm_num⟩, p := 853933, hp := Block67584.hp853933, r := 597689, t := 418946, hrt := by decide, hc1 := Block67584.hc1853933, hpExp := Block67584.hpExp853933, ht := by decide },
  { original := ⟨67726, by norm_num⟩, p := 853969, hp := Block67584.hp853969, r := 69945, t := 469117, hrt := by decide, hc1 := Block67584.hc1853969, hpExp := Block67584.hpExp853969, ht := by decide },
  { original := ⟨67727, by norm_num⟩, p := 853981, hp := Block67584.hp853981, r := 528531, t := 632024, hrt := by decide, hc1 := Block67584.hc1853981, hpExp := Block67584.hpExp853981, ht := by decide },
  { original := ⟨67728, by norm_num⟩, p := 853999, hp := Block67584.hp853999, r := 255585, t := 6527, hrt := by decide, hc1 := Block67584.hc1853999, hpExp := Block67584.hpExp853999, ht := by decide },
  { original := ⟨67729, by norm_num⟩, p := 854041, hp := Block67584.hp854041, r := 199148, t := 169295, hrt := by decide, hc1 := Block67584.hc1854041, hpExp := Block67584.hpExp854041, ht := by decide },
  { original := ⟨67730, by norm_num⟩, p := 854053, hp := Block67584.hp854053, r := 121216, t := 791292, hrt := by decide, hc1 := Block67584.hc1854053, hpExp := Block67584.hpExp854053, ht := by decide },
  { original := ⟨67731, by norm_num⟩, p := 854053, hp := Block67584.hp854053, r := 726078, t := 263653, hrt := by decide, hc1 := Block67584.hc1854053, hpExp := Block67584.hpExp854053, ht := by decide },
  { original := ⟨67732, by norm_num⟩, p := 854053, hp := Block67584.hp854053, r := 766590, t := 653161, hrt := by decide, hc1 := Block67584.hc1854053, hpExp := Block67584.hpExp854053, ht := by decide },
  { original := ⟨67733, by norm_num⟩, p := 854083, hp := Block67584.hp854083, r := 323451, t := 138543, hrt := by decide, hc1 := Block67584.hc1854083, hpExp := Block67584.hpExp854083, ht := by decide },
  { original := ⟨67734, by norm_num⟩, p := 854089, hp := Block67584.hp854089, r := 4567, t := 577444, hrt := by decide, hc1 := Block67584.hc1854089, hpExp := Block67584.hpExp854089, ht := by decide },
  { original := ⟨67735, by norm_num⟩, p := 854089, hp := Block67584.hp854089, r := 176408, t := 460071, hrt := by decide, hc1 := Block67584.hc1854089, hpExp := Block67584.hpExp854089, ht := by decide },
  { original := ⟨67736, by norm_num⟩, p := 854089, hp := Block67584.hp854089, r := 839231, t := 670663, hrt := by decide, hc1 := Block67584.hc1854089, hpExp := Block67584.hpExp854089, ht := by decide },
  { original := ⟨67737, by norm_num⟩, p := 854099, hp := Block67584.hp854099, r := 532749, t := 187235, hrt := by decide, hc1 := Block67584.hc1854099, hpExp := Block67584.hpExp854099, ht := by decide },
  { original := ⟨67738, by norm_num⟩, p := 854111, hp := Block67584.hp854111, r := 220136, t := 501150, hrt := by decide, hc1 := Block67584.hc1854111, hpExp := Block67584.hpExp854111, ht := by decide },
  { original := ⟨67739, by norm_num⟩, p := 854111, hp := Block67584.hp854111, r := 353607, t := 78822, hrt := by decide, hc1 := Block67584.hc1854111, hpExp := Block67584.hpExp854111, ht := by decide },
  { original := ⟨67740, by norm_num⟩, p := 854111, hp := Block67584.hp854111, r := 448002, t := 274139, hrt := by decide, hc1 := Block67584.hc1854111, hpExp := Block67584.hpExp854111, ht := by decide },
  { original := ⟨67741, by norm_num⟩, p := 854123, hp := Block67584.hp854123, r := 194835, t := 1397, hrt := by decide, hc1 := Block67584.hc1854123, hpExp := Block67584.hpExp854123, ht := by decide },
  { original := ⟨67742, by norm_num⟩, p := 854123, hp := Block67584.hp854123, r := 742831, t := 801155, hrt := by decide, hc1 := Block67584.hc1854123, hpExp := Block67584.hpExp854123, ht := by decide },
  { original := ⟨67743, by norm_num⟩, p := 854123, hp := Block67584.hp854123, r := 777268, t := 51571, hrt := by decide, hc1 := Block67584.hc1854123, hpExp := Block67584.hpExp854123, ht := by decide },
  { original := ⟨67744, by norm_num⟩, p := 854129, hp := Block67584.hp854129, r := 531287, t := 391081, hrt := by decide, hc1 := Block67584.hc1854129, hpExp := Block67584.hpExp854129, ht := by decide },
  { original := ⟨67745, by norm_num⟩, p := 854141, hp := Block67584.hp854141, r := 518786, t := 348591, hrt := by decide, hc1 := Block67584.hc1854141, hpExp := Block67584.hpExp854141, ht := by decide },
  { original := ⟨67746, by norm_num⟩, p := 854149, hp := Block67584.hp854149, r := 791014, t := 667830, hrt := by decide, hc1 := Block67584.hc1854149, hpExp := Block67584.hpExp854149, ht := by decide },
  { original := ⟨67747, by norm_num⟩, p := 854171, hp := Block67584.hp854171, r := 693821, t := 600282, hrt := by decide, hc1 := Block67584.hc1854171, hpExp := Block67584.hpExp854171, ht := by decide },
  { original := ⟨67748, by norm_num⟩, p := 854263, hp := Block67584.hp854263, r := 638199, t := 381407, hrt := by decide, hc1 := Block67584.hc1854263, hpExp := Block67584.hpExp854263, ht := by decide },
  { original := ⟨67749, by norm_num⟩, p := 854299, hp := Block67584.hp854299, r := 700196, t := 240542, hrt := by decide, hc1 := Block67584.hc1854299, hpExp := Block67584.hpExp854299, ht := by decide },
  { original := ⟨67750, by norm_num⟩, p := 854303, hp := Block67584.hp854303, r := 287300, t := 796828, hrt := by decide, hc1 := Block67584.hc1854303, hpExp := Block67584.hpExp854303, ht := by decide },
  { original := ⟨67751, by norm_num⟩, p := 854303, hp := Block67584.hp854303, r := 547700, t := 349480, hrt := by decide, hc1 := Block67584.hc1854303, hpExp := Block67584.hpExp854303, ht := by decide },
  { original := ⟨67752, by norm_num⟩, p := 854303, hp := Block67584.hp854303, r := 759408, t := 562298, hrt := by decide, hc1 := Block67584.hc1854303, hpExp := Block67584.hpExp854303, ht := by decide },
  { original := ⟨67753, by norm_num⟩, p := 854323, hp := Block67584.hp854323, r := 359026, t := 671273, hrt := by decide, hc1 := Block67584.hc1854323, hpExp := Block67584.hpExp854323, ht := by decide },
  { original := ⟨67754, by norm_num⟩, p := 854327, hp := Block67584.hp854327, r := 473657, t := 355223, hrt := by decide, hc1 := Block67584.hc1854327, hpExp := Block67584.hpExp854327, ht := by decide },
  { original := ⟨67755, by norm_num⟩, p := 854333, hp := Block67584.hp854333, r := 445321, t := 407922, hrt := by decide, hc1 := Block67584.hc1854333, hpExp := Block67584.hpExp854333, ht := by decide },
  { original := ⟨67756, by norm_num⟩, p := 854351, hp := Block67584.hp854351, r := 214029, t := 467555, hrt := by decide, hc1 := Block67584.hc1854351, hpExp := Block67584.hpExp854351, ht := by decide },
  { original := ⟨67757, by norm_num⟩, p := 854383, hp := Block67584.hp854383, r := 483420, t := 722972, hrt := by decide, hc1 := Block67584.hc1854383, hpExp := Block67584.hpExp854383, ht := by decide },
  { original := ⟨67758, by norm_num⟩, p := 854407, hp := Block67584.hp854407, r := 70920, t := 744939, hrt := by decide, hc1 := Block67584.hc1854407, hpExp := Block67584.hpExp854407, ht := by decide },
  { original := ⟨67759, by norm_num⟩, p := 854407, hp := Block67584.hp854407, r := 549083, t := 278501, hrt := by decide, hc1 := Block67584.hc1854407, hpExp := Block67584.hpExp854407, ht := by decide },
  { original := ⟨67760, by norm_num⟩, p := 854407, hp := Block67584.hp854407, r := 747957, t := 685374, hrt := by decide, hc1 := Block67584.hc1854407, hpExp := Block67584.hpExp854407, ht := by decide },
  { original := ⟨67761, by norm_num⟩, p := 854423, hp := Block67584.hp854423, r := 241380, t := 227172, hrt := by decide, hc1 := Block67584.hc1854423, hpExp := Block67584.hpExp854423, ht := by decide },
  { original := ⟨67762, by norm_num⟩, p := 854423, hp := Block67584.hp854423, r := 380988, t := 522954, hrt := by decide, hc1 := Block67584.hc1854423, hpExp := Block67584.hpExp854423, ht := by decide },
  { original := ⟨67763, by norm_num⟩, p := 854423, hp := Block67584.hp854423, r := 844345, t := 104297, hrt := by decide, hc1 := Block67584.hc1854423, hpExp := Block67584.hpExp854423, ht := by decide },
  { original := ⟨67764, by norm_num⟩, p := 854459, hp := Block67584.hp854459, r := 135509, t := 655891, hrt := by decide, hc1 := Block67584.hc1854459, hpExp := Block67584.hpExp854459, ht := by decide },
  { original := ⟨67765, by norm_num⟩, p := 854461, hp := Block67584.hp854461, r := 230976, t := 259198, hrt := by decide, hc1 := Block67584.hc1854461, hpExp := Block67584.hpExp854461, ht := by decide },
  { original := ⟨67766, by norm_num⟩, p := 854467, hp := Block67584.hp854467, r := 377975, t := 190995, hrt := by decide, hc1 := Block67584.hc1854467, hpExp := Block67584.hpExp854467, ht := by decide },
  { original := ⟨67767, by norm_num⟩, p := 854527, hp := Block67584.hp854527, r := 678014, t := 691508, hrt := by decide, hc1 := Block67584.hc1854527, hpExp := Block67584.hpExp854527, ht := by decide },
  { original := ⟨67768, by norm_num⟩, p := 854587, hp := Block67584.hp854587, r := 86803, t := 367798, hrt := by decide, hc1 := Block67584.hc1854587, hpExp := Block67584.hpExp854587, ht := by decide },
  { original := ⟨67769, by norm_num⟩, p := 854593, hp := Block67584.hp854593, r := 156664, t := 84629, hrt := by decide, hc1 := Block67584.hc1854593, hpExp := Block67584.hpExp854593, ht := by decide },
  { original := ⟨67770, by norm_num⟩, p := 854617, hp := Block67584.hp854617, r := 34945, t := 343427, hrt := by decide, hc1 := Block67584.hc1854617, hpExp := Block67584.hpExp854617, ht := by decide },
  { original := ⟨67771, by norm_num⟩, p := 854617, hp := Block67584.hp854617, r := 132669, t := 36579, hrt := by decide, hc1 := Block67584.hc1854617, hpExp := Block67584.hpExp854617, ht := by decide },
  { original := ⟨67772, by norm_num⟩, p := 854617, hp := Block67584.hp854617, r := 254034, t := 474611, hrt := by decide, hc1 := Block67584.hc1854617, hpExp := Block67584.hpExp854617, ht := by decide },
  { original := ⟨67773, by norm_num⟩, p := 854621, hp := Block67584.hp854621, r := 278754, t := 492579, hrt := by decide, hc1 := Block67584.hc1854621, hpExp := Block67584.hpExp854621, ht := by decide },
  { original := ⟨67774, by norm_num⟩, p := 854621, hp := Block67584.hp854621, r := 578308, t := 700788, hrt := by decide, hc1 := Block67584.hc1854621, hpExp := Block67584.hpExp854621, ht := by decide },
  { original := ⟨67775, by norm_num⟩, p := 854621, hp := Block67584.hp854621, r := 675916, t := 515875, hrt := by decide, hc1 := Block67584.hc1854621, hpExp := Block67584.hpExp854621, ht := by decide },
  { original := ⟨67776, by norm_num⟩, p := 854629, hp := Block67584.hp854629, r := 183720, t := 677259, hrt := by decide, hc1 := Block67584.hc1854629, hpExp := Block67584.hpExp854629, ht := by decide },
  { original := ⟨67777, by norm_num⟩, p := 854647, hp := Block67584.hp854647, r := 204977, t := 246826, hrt := by decide, hc1 := Block67584.hc1854647, hpExp := Block67584.hpExp854647, ht := by decide },
  { original := ⟨67778, by norm_num⟩, p := 854713, hp := Block67584.hp854713, r := 620274, t := 374203, hrt := by decide, hc1 := Block67584.hc1854713, hpExp := Block67584.hpExp854713, ht := by decide },
  { original := ⟨67779, by norm_num⟩, p := 854729, hp := Block67584.hp854729, r := 677492, t := 533912, hrt := by decide, hc1 := Block67584.hc1854729, hpExp := Block67584.hpExp854729, ht := by decide },
  { original := ⟨67780, by norm_num⟩, p := 854747, hp := Block67584.hp854747, r := 91975, t := 608092, hrt := by decide, hc1 := Block67584.hc1854747, hpExp := Block67584.hpExp854747, ht := by decide },
  { original := ⟨67781, by norm_num⟩, p := 854771, hp := Block67584.hp854771, r := 431577, t := 527492, hrt := by decide, hc1 := Block67584.hc1854771, hpExp := Block67584.hpExp854771, ht := by decide },
  { original := ⟨67782, by norm_num⟩, p := 854801, hp := Block67584.hp854801, r := 663298, t := 175447, hrt := by decide, hc1 := Block67584.hc1854801, hpExp := Block67584.hpExp854801, ht := by decide },
  { original := ⟨67783, by norm_num⟩, p := 854807, hp := Block67584.hp854807, r := 503814, t := 611913, hrt := by decide, hc1 := Block67584.hc1854807, hpExp := Block67584.hpExp854807, ht := by decide },
  { original := ⟨67784, by norm_num⟩, p := 854849, hp := Block67584.hp854849, r := 350360, t := 657338, hrt := by decide, hc1 := Block67584.hc1854849, hpExp := Block67584.hpExp854849, ht := by decide },
  { original := ⟨67785, by norm_num⟩, p := 854869, hp := Block67584.hp854869, r := 218956, t := 828466, hrt := by decide, hc1 := Block67584.hc1854869, hpExp := Block67584.hpExp854869, ht := by decide },
  { original := ⟨67786, by norm_num⟩, p := 854881, hp := Block67584.hp854881, r := 378018, t := 443076, hrt := by decide, hc1 := Block67584.hc1854881, hpExp := Block67584.hpExp854881, ht := by decide },
  { original := ⟨67787, by norm_num⟩, p := 854899, hp := Block67584.hp854899, r := 428110, t := 561237, hrt := by decide, hc1 := Block67584.hc1854899, hpExp := Block67584.hpExp854899, ht := by decide },
  { original := ⟨67788, by norm_num⟩, p := 854921, hp := Block67584.hp854921, r := 438380, t := 23141, hrt := by decide, hc1 := Block67584.hc1854921, hpExp := Block67584.hpExp854921, ht := by decide },
  { original := ⟨67789, by norm_num⟩, p := 854923, hp := Block67584.hp854923, r := 644167, t := 189979, hrt := by decide, hc1 := Block67584.hc1854923, hpExp := Block67584.hpExp854923, ht := by decide },
  { original := ⟨67790, by norm_num⟩, p := 854927, hp := Block67584.hp854927, r := 485037, t := 147797, hrt := by decide, hc1 := Block67584.hc1854927, hpExp := Block67584.hpExp854927, ht := by decide },
  { original := ⟨67791, by norm_num⟩, p := 854957, hp := Block67584.hp854957, r := 611384, t := 333793, hrt := by decide, hc1 := Block67584.hc1854957, hpExp := Block67584.hpExp854957, ht := by decide },
  { original := ⟨67792, by norm_num⟩, p := 854963, hp := Block67584.hp854963, r := 230777, t := 446973, hrt := by decide, hc1 := Block67584.hc1854963, hpExp := Block67584.hpExp854963, ht := by decide },
  { original := ⟨67793, by norm_num⟩, p := 854993, hp := Block67584.hp854993, r := 469279, t := 556437, hrt := by decide, hc1 := Block67584.hc1854993, hpExp := Block67584.hpExp854993, ht := by decide },
  { original := ⟨67794, by norm_num⟩, p := 855059, hp := Block67584.hp855059, r := 613665, t := 286949, hrt := by decide, hc1 := Block67584.hc1855059, hpExp := Block67584.hpExp855059, ht := by decide },
  { original := ⟨67795, by norm_num⟩, p := 855061, hp := Block67584.hp855061, r := 41421, t := 804394, hrt := by decide, hc1 := Block67584.hc1855061, hpExp := Block67584.hpExp855061, ht := by decide },
  { original := ⟨67796, by norm_num⟩, p := 855079, hp := Block67584.hp855079, r := 841533, t := 320008, hrt := by decide, hc1 := Block67584.hc1855079, hpExp := Block67584.hpExp855079, ht := by decide },
  { original := ⟨67797, by norm_num⟩, p := 855089, hp := Block67584.hp855089, r := 398393, t := 844912, hrt := by decide, hc1 := Block67584.hc1855089, hpExp := Block67584.hpExp855089, ht := by decide },
  { original := ⟨67798, by norm_num⟩, p := 855119, hp := Block67584.hp855119, r := 109767, t := 26474, hrt := by decide, hc1 := Block67584.hc1855119, hpExp := Block67584.hpExp855119, ht := by decide },
  { original := ⟨67799, by norm_num⟩, p := 855131, hp := Block67584.hp855131, r := 233485, t := 98511, hrt := by decide, hc1 := Block67584.hc1855131, hpExp := Block67584.hpExp855131, ht := by decide },
  { original := ⟨67800, by norm_num⟩, p := 855143, hp := Block67584.hp855143, r := 481716, t := 362737, hrt := by decide, hc1 := Block67584.hc1855143, hpExp := Block67584.hpExp855143, ht := by decide },
  { original := ⟨67801, by norm_num⟩, p := 855191, hp := Block67584.hp855191, r := 179614, t := 615659, hrt := by decide, hc1 := Block67584.hc1855191, hpExp := Block67584.hpExp855191, ht := by decide },
  { original := ⟨67802, by norm_num⟩, p := 855191, hp := Block67584.hp855191, r := 821109, t := 706256, hrt := by decide, hc1 := Block67584.hc1855191, hpExp := Block67584.hpExp855191, ht := by decide },
  { original := ⟨67803, by norm_num⟩, p := 855191, hp := Block67584.hp855191, r := 822463, t := 388467, hrt := by decide, hc1 := Block67584.hc1855191, hpExp := Block67584.hpExp855191, ht := by decide },
  { original := ⟨67804, by norm_num⟩, p := 855203, hp := Block67584.hp855203, r := 782821, t := 410589, hrt := by decide, hc1 := Block67584.hc1855203, hpExp := Block67584.hpExp855203, ht := by decide },
  { original := ⟨67805, by norm_num⟩, p := 855221, hp := Block67584.hp855221, r := 811627, t := 792209, hrt := by decide, hc1 := Block67584.hc1855221, hpExp := Block67584.hpExp855221, ht := by decide },
  { original := ⟨67806, by norm_num⟩, p := 855229, hp := Block67584.hp855229, r := 708604, t := 832306, hrt := by decide, hc1 := Block67584.hc1855229, hpExp := Block67584.hpExp855229, ht := by decide },
  { original := ⟨67807, by norm_num⟩, p := 855241, hp := Block67584.hp855241, r := 419157, t := 357553, hrt := by decide, hc1 := Block67584.hc1855241, hpExp := Block67584.hpExp855241, ht := by decide },
  { original := ⟨67808, by norm_num⟩, p := 855269, hp := Block67584.hp855269, r := 661995, t := 118351, hrt := by decide, hc1 := Block67584.hc1855269, hpExp := Block67584.hpExp855269, ht := by decide },
  { original := ⟨67809, by norm_num⟩, p := 855277, hp := Block67584.hp855277, r := 852439, t := 689879, hrt := by decide, hc1 := Block67584.hc1855277, hpExp := Block67584.hpExp855277, ht := by decide },
  { original := ⟨67810, by norm_num⟩, p := 855293, hp := Block67584.hp855293, r := 64026, t := 522781, hrt := by decide, hc1 := Block67584.hc1855293, hpExp := Block67584.hpExp855293, ht := by decide },
  { original := ⟨67811, by norm_num⟩, p := 855293, hp := Block67584.hp855293, r := 91894, t := 219474, hrt := by decide, hc1 := Block67584.hc1855293, hpExp := Block67584.hpExp855293, ht := by decide },
  { original := ⟨67812, by norm_num⟩, p := 855293, hp := Block67584.hp855293, r := 453125, t := 113038, hrt := by decide, hc1 := Block67584.hc1855293, hpExp := Block67584.hpExp855293, ht := by decide },
  { original := ⟨67813, by norm_num⟩, p := 855307, hp := Block67584.hp855307, r := 709575, t := 382279, hrt := by decide, hc1 := Block67584.hc1855307, hpExp := Block67584.hpExp855307, ht := by decide },
  { original := ⟨67814, by norm_num⟩, p := 855311, hp := Block67584.hp855311, r := 14978, t := 349590, hrt := by decide, hc1 := Block67584.hc1855311, hpExp := Block67584.hpExp855311, ht := by decide },
  { original := ⟨67815, by norm_num⟩, p := 855317, hp := Block67584.hp855317, r := 131722, t := 560758, hrt := by decide, hc1 := Block67584.hc1855317, hpExp := Block67584.hpExp855317, ht := by decide },
  { original := ⟨67816, by norm_num⟩, p := 855317, hp := Block67584.hp855317, r := 362894, t := 358789, hrt := by decide, hc1 := Block67584.hc1855317, hpExp := Block67584.hpExp855317, ht := by decide },
  { original := ⟨67817, by norm_num⟩, p := 855317, hp := Block67584.hp855317, r := 617064, t := 791087, hrt := by decide, hc1 := Block67584.hc1855317, hpExp := Block67584.hpExp855317, ht := by decide },
  { original := ⟨67818, by norm_num⟩, p := 855331, hp := Block67584.hp855331, r := 7220, t := 311014, hrt := by decide, hc1 := Block67584.hc1855331, hpExp := Block67584.hpExp855331, ht := by decide },
  { original := ⟨67819, by norm_num⟩, p := 855359, hp := Block67584.hp855359, r := 595820, t := 204861, hrt := by decide, hc1 := Block67584.hc1855359, hpExp := Block67584.hpExp855359, ht := by decide },
  { original := ⟨67820, by norm_num⟩, p := 855373, hp := Block67584.hp855373, r := 88944, t := 694161, hrt := by decide, hc1 := Block67584.hc1855373, hpExp := Block67584.hpExp855373, ht := by decide },
  { original := ⟨67821, by norm_num⟩, p := 855377, hp := Block67584.hp855377, r := 786875, t := 705814, hrt := by decide, hc1 := Block67584.hc1855377, hpExp := Block67584.hpExp855377, ht := by decide },
  { original := ⟨67822, by norm_num⟩, p := 855391, hp := Block67584.hp855391, r := 40591, t := 785559, hrt := by decide, hc1 := Block67584.hc1855391, hpExp := Block67584.hpExp855391, ht := by decide },
  { original := ⟨67823, by norm_num⟩, p := 855391, hp := Block67584.hp855391, r := 301983, t := 174077, hrt := by decide, hc1 := Block67584.hc1855391, hpExp := Block67584.hpExp855391, ht := by decide },
  { original := ⟨67824, by norm_num⟩, p := 855391, hp := Block67584.hp855391, r := 693312, t := 751146, hrt := by decide, hc1 := Block67584.hc1855391, hpExp := Block67584.hpExp855391, ht := by decide },
  { original := ⟨67825, by norm_num⟩, p := 855397, hp := Block67584.hp855397, r := 735704, t := 592529, hrt := by decide, hc1 := Block67584.hc1855397, hpExp := Block67584.hpExp855397, ht := by decide },
  { original := ⟨67826, by norm_num⟩, p := 855401, hp := Block67584.hp855401, r := 382660, t := 329817, hrt := by decide, hc1 := Block67584.hc1855401, hpExp := Block67584.hpExp855401, ht := by decide },
  { original := ⟨67827, by norm_num⟩, p := 855419, hp := Block67584.hp855419, r := 688219, t := 567617, hrt := by decide, hc1 := Block67584.hc1855419, hpExp := Block67584.hpExp855419, ht := by decide },
  { original := ⟨67828, by norm_num⟩, p := 855427, hp := Block67584.hp855427, r := 718347, t := 493599, hrt := by decide, hc1 := Block67584.hc1855427, hpExp := Block67584.hpExp855427, ht := by decide },
  { original := ⟨67829, by norm_num⟩, p := 855431, hp := Block67584.hp855431, r := 102272, t := 34401, hrt := by decide, hc1 := Block67584.hc1855431, hpExp := Block67584.hpExp855431, ht := by decide },
  { original := ⟨67830, by norm_num⟩, p := 855461, hp := Block67584.hp855461, r := 416530, t := 664049, hrt := by decide, hc1 := Block67584.hc1855461, hpExp := Block67584.hpExp855461, ht := by decide },
  { original := ⟨67831, by norm_num⟩, p := 855467, hp := Block67584.hp855467, r := 206868, t := 753610, hrt := by decide, hc1 := Block67584.hc1855467, hpExp := Block67584.hpExp855467, ht := by decide },
  { original := ⟨67832, by norm_num⟩, p := 855499, hp := Block67584.hp855499, r := 70149, t := 229078, hrt := by decide, hc1 := Block67584.hc1855499, hpExp := Block67584.hpExp855499, ht := by decide },
  { original := ⟨67833, by norm_num⟩, p := 855499, hp := Block67584.hp855499, r := 186701, t := 474962, hrt := by decide, hc1 := Block67584.hc1855499, hpExp := Block67584.hpExp855499, ht := by decide },
  { original := ⟨67834, by norm_num⟩, p := 855499, hp := Block67584.hp855499, r := 408576, t := 151459, hrt := by decide, hc1 := Block67584.hc1855499, hpExp := Block67584.hpExp855499, ht := by decide },
  { original := ⟨67835, by norm_num⟩, p := 855511, hp := Block67584.hp855511, r := 373209, t := 253123, hrt := by decide, hc1 := Block67584.hc1855511, hpExp := Block67584.hpExp855511, ht := by decide },
  { original := ⟨67836, by norm_num⟩, p := 855521, hp := Block67584.hp855521, r := 228454, t := 547307, hrt := by decide, hc1 := Block67584.hc1855521, hpExp := Block67584.hpExp855521, ht := by decide },
  { original := ⟨67837, by norm_num⟩, p := 855521, hp := Block67584.hp855521, r := 472004, t := 13519, hrt := by decide, hc1 := Block67584.hc1855521, hpExp := Block67584.hpExp855521, ht := by decide },
  { original := ⟨67838, by norm_num⟩, p := 855521, hp := Block67584.hp855521, r := 528040, t := 294695, hrt := by decide, hc1 := Block67584.hc1855521, hpExp := Block67584.hpExp855521, ht := by decide },
  { original := ⟨67839, by norm_num⟩, p := 855527, hp := Block67584.hp855527, r := 80, t := 269638, hrt := by decide, hc1 := Block67584.hc1855527, hpExp := Block67584.hpExp855527, ht := by decide },
  { original := ⟨67840, by norm_num⟩, p := 855527, hp := Block67584.hp855527, r := 383785, t := 224115, hrt := by decide, hc1 := Block67584.hc1855527, hpExp := Block67584.hpExp855527, ht := by decide },
  { original := ⟨67841, by norm_num⟩, p := 855527, hp := Block67584.hp855527, r := 620200, t := 361774, hrt := by decide, hc1 := Block67584.hc1855527, hpExp := Block67584.hpExp855527, ht := by decide },
  { original := ⟨67842, by norm_num⟩, p := 855581, hp := Block67584.hp855581, r := 651074, t := 170445, hrt := by decide, hc1 := Block67584.hc1855581, hpExp := Block67584.hpExp855581, ht := by decide },
  { original := ⟨67843, by norm_num⟩, p := 855601, hp := Block67584.hp855601, r := 468201, t := 304123, hrt := by decide, hc1 := Block67584.hc1855601, hpExp := Block67584.hpExp855601, ht := by decide },
  { original := ⟨67844, by norm_num⟩, p := 855601, hp := Block67584.hp855601, r := 599091, t := 81872, hrt := by decide, hc1 := Block67584.hc1855601, hpExp := Block67584.hpExp855601, ht := by decide },
  { original := ⟨67845, by norm_num⟩, p := 855601, hp := Block67584.hp855601, r := 698796, t := 469606, hrt := by decide, hc1 := Block67584.hc1855601, hpExp := Block67584.hpExp855601, ht := by decide },
  { original := ⟨67846, by norm_num⟩, p := 855607, hp := Block67584.hp855607, r := 421276, t := 788329, hrt := by decide, hc1 := Block67584.hc1855607, hpExp := Block67584.hpExp855607, ht := by decide },
  { original := ⟨67847, by norm_num⟩, p := 855607, hp := Block67584.hp855607, r := 815580, t := 428417, hrt := by decide, hc1 := Block67584.hc1855607, hpExp := Block67584.hpExp855607, ht := by decide },
  { original := ⟨67848, by norm_num⟩, p := 855607, hp := Block67584.hp855607, r := 846619, t := 494468, hrt := by decide, hc1 := Block67584.hc1855607, hpExp := Block67584.hpExp855607, ht := by decide },
  { original := ⟨67849, by norm_num⟩, p := 855619, hp := Block67584.hp855619, r := 221874, t := 399271, hrt := by decide, hc1 := Block67584.hc1855619, hpExp := Block67584.hpExp855619, ht := by decide },
  { original := ⟨67850, by norm_num⟩, p := 855619, hp := Block67584.hp855619, r := 495374, t := 513287, hrt := by decide, hc1 := Block67584.hc1855619, hpExp := Block67584.hpExp855619, ht := by decide },
  { original := ⟨67851, by norm_num⟩, p := 855619, hp := Block67584.hp855619, r := 590517, t := 798680, hrt := by decide, hc1 := Block67584.hc1855619, hpExp := Block67584.hpExp855619, ht := by decide },
  { original := ⟨67852, by norm_num⟩, p := 855667, hp := Block67584.hp855667, r := 214416, t := 45672, hrt := by decide, hc1 := Block67584.hc1855667, hpExp := Block67584.hpExp855667, ht := by decide },
  { original := ⟨67853, by norm_num⟩, p := 855683, hp := Block67584.hp855683, r := 131541, t := 594349, hrt := by decide, hc1 := Block67584.hc1855683, hpExp := Block67584.hpExp855683, ht := by decide },
  { original := ⟨67854, by norm_num⟩, p := 855697, hp := Block67584.hp855697, r := 657445, t := 355383, hrt := by decide, hc1 := Block67584.hc1855697, hpExp := Block67584.hpExp855697, ht := by decide },
  { original := ⟨67855, by norm_num⟩, p := 855709, hp := Block67584.hp855709, r := 433757, t := 291864, hrt := by decide, hc1 := Block67584.hc1855709, hpExp := Block67584.hpExp855709, ht := by decide },
  { original := ⟨67856, by norm_num⟩, p := 855719, hp := Block67584.hp855719, r := 10509, t := 670892, hrt := by decide, hc1 := Block67584.hc1855719, hpExp := Block67584.hpExp855719, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime67584 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert67584 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert67584_original : CertSeq 67584 cert67584 := by intro i; fin_cases i <;> rfl

theorem cert67584_rawRoot (i : Fin 256) : rawEval (cert67584 i).p (cert67584 i).r = 0 := by
  exact cert_rawRoot (cert67584 i)

@[simp] theorem prime67584_absNorm (i : Fin 256) :
    (prime67584 i).asIdeal.absNorm = (cert67584 i).p := by
  simp [prime67584]

@[simp] theorem prime67584_inertiaDeg (i : Fin 256) :
    (prime67584 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime67584]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert67584_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert67584_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime67584_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime67584_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
