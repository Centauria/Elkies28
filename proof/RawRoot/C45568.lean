import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block45568
theorem hp554803 : Nat.Prime 554803 := by norm_num
theorem hc1554803 : (K28Cubic.c1 : ZMod 554803) ≠ 0 := by decide
theorem hpExp554803 : ¬ 554803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554849 : Nat.Prime 554849 := by norm_num
theorem hc1554849 : (K28Cubic.c1 : ZMod 554849) ≠ 0 := by decide
theorem hpExp554849 : ¬ 554849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554893 : Nat.Prime 554893 := by norm_num
theorem hc1554893 : (K28Cubic.c1 : ZMod 554893) ≠ 0 := by decide
theorem hpExp554893 : ¬ 554893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554899 : Nat.Prime 554899 := by norm_num
theorem hc1554899 : (K28Cubic.c1 : ZMod 554899) ≠ 0 := by decide
theorem hpExp554899 : ¬ 554899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554923 : Nat.Prime 554923 := by norm_num
theorem hc1554923 : (K28Cubic.c1 : ZMod 554923) ≠ 0 := by decide
theorem hpExp554923 : ¬ 554923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554927 : Nat.Prime 554927 := by norm_num
theorem hc1554927 : (K28Cubic.c1 : ZMod 554927) ≠ 0 := by decide
theorem hpExp554927 : ¬ 554927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554951 : Nat.Prime 554951 := by norm_num
theorem hc1554951 : (K28Cubic.c1 : ZMod 554951) ≠ 0 := by decide
theorem hpExp554951 : ¬ 554951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554959 : Nat.Prime 554959 := by norm_num
theorem hc1554959 : (K28Cubic.c1 : ZMod 554959) ≠ 0 := by decide
theorem hpExp554959 : ¬ 554959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp554969 : Nat.Prime 554969 := by norm_num
theorem hc1554969 : (K28Cubic.c1 : ZMod 554969) ≠ 0 := by decide
theorem hpExp554969 : ¬ 554969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 554969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555029 : Nat.Prime 555029 := by norm_num
theorem hc1555029 : (K28Cubic.c1 : ZMod 555029) ≠ 0 := by decide
theorem hpExp555029 : ¬ 555029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555041 : Nat.Prime 555041 := by norm_num
theorem hc1555041 : (K28Cubic.c1 : ZMod 555041) ≠ 0 := by decide
theorem hpExp555041 : ¬ 555041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555043 : Nat.Prime 555043 := by norm_num
theorem hc1555043 : (K28Cubic.c1 : ZMod 555043) ≠ 0 := by decide
theorem hpExp555043 : ¬ 555043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555053 : Nat.Prime 555053 := by norm_num
theorem hc1555053 : (K28Cubic.c1 : ZMod 555053) ≠ 0 := by decide
theorem hpExp555053 : ¬ 555053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555073 : Nat.Prime 555073 := by norm_num
theorem hc1555073 : (K28Cubic.c1 : ZMod 555073) ≠ 0 := by decide
theorem hpExp555073 : ¬ 555073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555077 : Nat.Prime 555077 := by norm_num
theorem hc1555077 : (K28Cubic.c1 : ZMod 555077) ≠ 0 := by decide
theorem hpExp555077 : ¬ 555077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555091 : Nat.Prime 555091 := by norm_num
theorem hc1555091 : (K28Cubic.c1 : ZMod 555091) ≠ 0 := by decide
theorem hpExp555091 : ¬ 555091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555097 : Nat.Prime 555097 := by norm_num
theorem hc1555097 : (K28Cubic.c1 : ZMod 555097) ≠ 0 := by decide
theorem hpExp555097 : ¬ 555097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555119 : Nat.Prime 555119 := by norm_num
theorem hc1555119 : (K28Cubic.c1 : ZMod 555119) ≠ 0 := by decide
theorem hpExp555119 : ¬ 555119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555167 : Nat.Prime 555167 := by norm_num
theorem hc1555167 : (K28Cubic.c1 : ZMod 555167) ≠ 0 := by decide
theorem hpExp555167 : ¬ 555167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555209 : Nat.Prime 555209 := by norm_num
theorem hc1555209 : (K28Cubic.c1 : ZMod 555209) ≠ 0 := by decide
theorem hpExp555209 : ¬ 555209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555221 : Nat.Prime 555221 := by norm_num
theorem hc1555221 : (K28Cubic.c1 : ZMod 555221) ≠ 0 := by decide
theorem hpExp555221 : ¬ 555221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555251 : Nat.Prime 555251 := by norm_num
theorem hc1555251 : (K28Cubic.c1 : ZMod 555251) ≠ 0 := by decide
theorem hpExp555251 : ¬ 555251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555257 : Nat.Prime 555257 := by norm_num
theorem hc1555257 : (K28Cubic.c1 : ZMod 555257) ≠ 0 := by decide
theorem hpExp555257 : ¬ 555257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555301 : Nat.Prime 555301 := by norm_num
theorem hc1555301 : (K28Cubic.c1 : ZMod 555301) ≠ 0 := by decide
theorem hpExp555301 : ¬ 555301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555307 : Nat.Prime 555307 := by norm_num
theorem hc1555307 : (K28Cubic.c1 : ZMod 555307) ≠ 0 := by decide
theorem hpExp555307 : ¬ 555307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555337 : Nat.Prime 555337 := by norm_num
theorem hc1555337 : (K28Cubic.c1 : ZMod 555337) ≠ 0 := by decide
theorem hpExp555337 : ¬ 555337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555349 : Nat.Prime 555349 := by norm_num
theorem hc1555349 : (K28Cubic.c1 : ZMod 555349) ≠ 0 := by decide
theorem hpExp555349 : ¬ 555349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555361 : Nat.Prime 555361 := by norm_num
theorem hc1555361 : (K28Cubic.c1 : ZMod 555361) ≠ 0 := by decide
theorem hpExp555361 : ¬ 555361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555383 : Nat.Prime 555383 := by norm_num
theorem hc1555383 : (K28Cubic.c1 : ZMod 555383) ≠ 0 := by decide
theorem hpExp555383 : ¬ 555383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555391 : Nat.Prime 555391 := by norm_num
theorem hc1555391 : (K28Cubic.c1 : ZMod 555391) ≠ 0 := by decide
theorem hpExp555391 : ¬ 555391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555439 : Nat.Prime 555439 := by norm_num
theorem hc1555439 : (K28Cubic.c1 : ZMod 555439) ≠ 0 := by decide
theorem hpExp555439 : ¬ 555439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555461 : Nat.Prime 555461 := by norm_num
theorem hc1555461 : (K28Cubic.c1 : ZMod 555461) ≠ 0 := by decide
theorem hpExp555461 : ¬ 555461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555487 : Nat.Prime 555487 := by norm_num
theorem hc1555487 : (K28Cubic.c1 : ZMod 555487) ≠ 0 := by decide
theorem hpExp555487 : ¬ 555487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555523 : Nat.Prime 555523 := by norm_num
theorem hc1555523 : (K28Cubic.c1 : ZMod 555523) ≠ 0 := by decide
theorem hpExp555523 : ¬ 555523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555557 : Nat.Prime 555557 := by norm_num
theorem hc1555557 : (K28Cubic.c1 : ZMod 555557) ≠ 0 := by decide
theorem hpExp555557 : ¬ 555557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555589 : Nat.Prime 555589 := by norm_num
theorem hc1555589 : (K28Cubic.c1 : ZMod 555589) ≠ 0 := by decide
theorem hpExp555589 : ¬ 555589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555593 : Nat.Prime 555593 := by norm_num
theorem hc1555593 : (K28Cubic.c1 : ZMod 555593) ≠ 0 := by decide
theorem hpExp555593 : ¬ 555593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555661 : Nat.Prime 555661 := by norm_num
theorem hc1555661 : (K28Cubic.c1 : ZMod 555661) ≠ 0 := by decide
theorem hpExp555661 : ¬ 555661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555671 : Nat.Prime 555671 := by norm_num
theorem hc1555671 : (K28Cubic.c1 : ZMod 555671) ≠ 0 := by decide
theorem hpExp555671 : ¬ 555671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555677 : Nat.Prime 555677 := by norm_num
theorem hc1555677 : (K28Cubic.c1 : ZMod 555677) ≠ 0 := by decide
theorem hpExp555677 : ¬ 555677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555683 : Nat.Prime 555683 := by norm_num
theorem hc1555683 : (K28Cubic.c1 : ZMod 555683) ≠ 0 := by decide
theorem hpExp555683 : ¬ 555683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555691 : Nat.Prime 555691 := by norm_num
theorem hc1555691 : (K28Cubic.c1 : ZMod 555691) ≠ 0 := by decide
theorem hpExp555691 : ¬ 555691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555697 : Nat.Prime 555697 := by norm_num
theorem hc1555697 : (K28Cubic.c1 : ZMod 555697) ≠ 0 := by decide
theorem hpExp555697 : ¬ 555697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555707 : Nat.Prime 555707 := by norm_num
theorem hc1555707 : (K28Cubic.c1 : ZMod 555707) ≠ 0 := by decide
theorem hpExp555707 : ¬ 555707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555823 : Nat.Prime 555823 := by norm_num
theorem hc1555823 : (K28Cubic.c1 : ZMod 555823) ≠ 0 := by decide
theorem hpExp555823 : ¬ 555823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555827 : Nat.Prime 555827 := by norm_num
theorem hc1555827 : (K28Cubic.c1 : ZMod 555827) ≠ 0 := by decide
theorem hpExp555827 : ¬ 555827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555829 : Nat.Prime 555829 := by norm_num
theorem hc1555829 : (K28Cubic.c1 : ZMod 555829) ≠ 0 := by decide
theorem hpExp555829 : ¬ 555829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555853 : Nat.Prime 555853 := by norm_num
theorem hc1555853 : (K28Cubic.c1 : ZMod 555853) ≠ 0 := by decide
theorem hpExp555853 : ¬ 555853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555857 : Nat.Prime 555857 := by norm_num
theorem hc1555857 : (K28Cubic.c1 : ZMod 555857) ≠ 0 := by decide
theorem hpExp555857 : ¬ 555857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555931 : Nat.Prime 555931 := by norm_num
theorem hc1555931 : (K28Cubic.c1 : ZMod 555931) ≠ 0 := by decide
theorem hpExp555931 : ¬ 555931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555941 : Nat.Prime 555941 := by norm_num
theorem hc1555941 : (K28Cubic.c1 : ZMod 555941) ≠ 0 := by decide
theorem hpExp555941 : ¬ 555941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp555967 : Nat.Prime 555967 := by norm_num
theorem hc1555967 : (K28Cubic.c1 : ZMod 555967) ≠ 0 := by decide
theorem hpExp555967 : ¬ 555967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 555967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556043 : Nat.Prime 556043 := by norm_num
theorem hc1556043 : (K28Cubic.c1 : ZMod 556043) ≠ 0 := by decide
theorem hpExp556043 : ¬ 556043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556067 : Nat.Prime 556067 := by norm_num
theorem hc1556067 : (K28Cubic.c1 : ZMod 556067) ≠ 0 := by decide
theorem hpExp556067 : ¬ 556067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556069 : Nat.Prime 556069 := by norm_num
theorem hc1556069 : (K28Cubic.c1 : ZMod 556069) ≠ 0 := by decide
theorem hpExp556069 : ¬ 556069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556093 : Nat.Prime 556093 := by norm_num
theorem hc1556093 : (K28Cubic.c1 : ZMod 556093) ≠ 0 := by decide
theorem hpExp556093 : ¬ 556093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556103 : Nat.Prime 556103 := by norm_num
theorem hc1556103 : (K28Cubic.c1 : ZMod 556103) ≠ 0 := by decide
theorem hpExp556103 : ¬ 556103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556159 : Nat.Prime 556159 := by norm_num
theorem hc1556159 : (K28Cubic.c1 : ZMod 556159) ≠ 0 := by decide
theorem hpExp556159 : ¬ 556159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556219 : Nat.Prime 556219 := by norm_num
theorem hc1556219 : (K28Cubic.c1 : ZMod 556219) ≠ 0 := by decide
theorem hpExp556219 : ¬ 556219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556229 : Nat.Prime 556229 := by norm_num
theorem hc1556229 : (K28Cubic.c1 : ZMod 556229) ≠ 0 := by decide
theorem hpExp556229 : ¬ 556229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556243 : Nat.Prime 556243 := by norm_num
theorem hc1556243 : (K28Cubic.c1 : ZMod 556243) ≠ 0 := by decide
theorem hpExp556243 : ¬ 556243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556261 : Nat.Prime 556261 := by norm_num
theorem hc1556261 : (K28Cubic.c1 : ZMod 556261) ≠ 0 := by decide
theorem hpExp556261 : ¬ 556261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556267 : Nat.Prime 556267 := by norm_num
theorem hc1556267 : (K28Cubic.c1 : ZMod 556267) ≠ 0 := by decide
theorem hpExp556267 : ¬ 556267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556271 : Nat.Prime 556271 := by norm_num
theorem hc1556271 : (K28Cubic.c1 : ZMod 556271) ≠ 0 := by decide
theorem hpExp556271 : ¬ 556271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556273 : Nat.Prime 556273 := by norm_num
theorem hc1556273 : (K28Cubic.c1 : ZMod 556273) ≠ 0 := by decide
theorem hpExp556273 : ¬ 556273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556279 : Nat.Prime 556279 := by norm_num
theorem hc1556279 : (K28Cubic.c1 : ZMod 556279) ≠ 0 := by decide
theorem hpExp556279 : ¬ 556279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556327 : Nat.Prime 556327 := by norm_num
theorem hc1556327 : (K28Cubic.c1 : ZMod 556327) ≠ 0 := by decide
theorem hpExp556327 : ¬ 556327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556343 : Nat.Prime 556343 := by norm_num
theorem hc1556343 : (K28Cubic.c1 : ZMod 556343) ≠ 0 := by decide
theorem hpExp556343 : ¬ 556343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556351 : Nat.Prime 556351 := by norm_num
theorem hc1556351 : (K28Cubic.c1 : ZMod 556351) ≠ 0 := by decide
theorem hpExp556351 : ¬ 556351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556373 : Nat.Prime 556373 := by norm_num
theorem hc1556373 : (K28Cubic.c1 : ZMod 556373) ≠ 0 := by decide
theorem hpExp556373 : ¬ 556373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556403 : Nat.Prime 556403 := by norm_num
theorem hc1556403 : (K28Cubic.c1 : ZMod 556403) ≠ 0 := by decide
theorem hpExp556403 : ¬ 556403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556441 : Nat.Prime 556441 := by norm_num
theorem hc1556441 : (K28Cubic.c1 : ZMod 556441) ≠ 0 := by decide
theorem hpExp556441 : ¬ 556441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556459 : Nat.Prime 556459 := by norm_num
theorem hc1556459 : (K28Cubic.c1 : ZMod 556459) ≠ 0 := by decide
theorem hpExp556459 : ¬ 556459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556477 : Nat.Prime 556477 := by norm_num
theorem hc1556477 : (K28Cubic.c1 : ZMod 556477) ≠ 0 := by decide
theorem hpExp556477 : ¬ 556477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556487 : Nat.Prime 556487 := by norm_num
theorem hc1556487 : (K28Cubic.c1 : ZMod 556487) ≠ 0 := by decide
theorem hpExp556487 : ¬ 556487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556513 : Nat.Prime 556513 := by norm_num
theorem hc1556513 : (K28Cubic.c1 : ZMod 556513) ≠ 0 := by decide
theorem hpExp556513 : ¬ 556513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556559 : Nat.Prime 556559 := by norm_num
theorem hc1556559 : (K28Cubic.c1 : ZMod 556559) ≠ 0 := by decide
theorem hpExp556559 : ¬ 556559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556583 : Nat.Prime 556583 := by norm_num
theorem hc1556583 : (K28Cubic.c1 : ZMod 556583) ≠ 0 := by decide
theorem hpExp556583 : ¬ 556583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556601 : Nat.Prime 556601 := by norm_num
theorem hc1556601 : (K28Cubic.c1 : ZMod 556601) ≠ 0 := by decide
theorem hpExp556601 : ¬ 556601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556607 : Nat.Prime 556607 := by norm_num
theorem hc1556607 : (K28Cubic.c1 : ZMod 556607) ≠ 0 := by decide
theorem hpExp556607 : ¬ 556607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556609 : Nat.Prime 556609 := by norm_num
theorem hc1556609 : (K28Cubic.c1 : ZMod 556609) ≠ 0 := by decide
theorem hpExp556609 : ¬ 556609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556627 : Nat.Prime 556627 := by norm_num
theorem hc1556627 : (K28Cubic.c1 : ZMod 556627) ≠ 0 := by decide
theorem hpExp556627 : ¬ 556627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556639 : Nat.Prime 556639 := by norm_num
theorem hc1556639 : (K28Cubic.c1 : ZMod 556639) ≠ 0 := by decide
theorem hpExp556639 : ¬ 556639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556651 : Nat.Prime 556651 := by norm_num
theorem hc1556651 : (K28Cubic.c1 : ZMod 556651) ≠ 0 := by decide
theorem hpExp556651 : ¬ 556651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556687 : Nat.Prime 556687 := by norm_num
theorem hc1556687 : (K28Cubic.c1 : ZMod 556687) ≠ 0 := by decide
theorem hpExp556687 : ¬ 556687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556693 : Nat.Prime 556693 := by norm_num
theorem hc1556693 : (K28Cubic.c1 : ZMod 556693) ≠ 0 := by decide
theorem hpExp556693 : ¬ 556693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556697 : Nat.Prime 556697 := by norm_num
theorem hc1556697 : (K28Cubic.c1 : ZMod 556697) ≠ 0 := by decide
theorem hpExp556697 : ¬ 556697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556709 : Nat.Prime 556709 := by norm_num
theorem hc1556709 : (K28Cubic.c1 : ZMod 556709) ≠ 0 := by decide
theorem hpExp556709 : ¬ 556709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556727 : Nat.Prime 556727 := by norm_num
theorem hc1556727 : (K28Cubic.c1 : ZMod 556727) ≠ 0 := by decide
theorem hpExp556727 : ¬ 556727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556741 : Nat.Prime 556741 := by norm_num
theorem hc1556741 : (K28Cubic.c1 : ZMod 556741) ≠ 0 := by decide
theorem hpExp556741 : ¬ 556741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556769 : Nat.Prime 556769 := by norm_num
theorem hc1556769 : (K28Cubic.c1 : ZMod 556769) ≠ 0 := by decide
theorem hpExp556769 : ¬ 556769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556781 : Nat.Prime 556781 := by norm_num
theorem hc1556781 : (K28Cubic.c1 : ZMod 556781) ≠ 0 := by decide
theorem hpExp556781 : ¬ 556781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556793 : Nat.Prime 556793 := by norm_num
theorem hc1556793 : (K28Cubic.c1 : ZMod 556793) ≠ 0 := by decide
theorem hpExp556793 : ¬ 556793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556799 : Nat.Prime 556799 := by norm_num
theorem hc1556799 : (K28Cubic.c1 : ZMod 556799) ≠ 0 := by decide
theorem hpExp556799 : ¬ 556799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556817 : Nat.Prime 556817 := by norm_num
theorem hc1556817 : (K28Cubic.c1 : ZMod 556817) ≠ 0 := by decide
theorem hpExp556817 : ¬ 556817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556841 : Nat.Prime 556841 := by norm_num
theorem hc1556841 : (K28Cubic.c1 : ZMod 556841) ≠ 0 := by decide
theorem hpExp556841 : ¬ 556841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556849 : Nat.Prime 556849 := by norm_num
theorem hc1556849 : (K28Cubic.c1 : ZMod 556849) ≠ 0 := by decide
theorem hpExp556849 : ¬ 556849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556867 : Nat.Prime 556867 := by norm_num
theorem hc1556867 : (K28Cubic.c1 : ZMod 556867) ≠ 0 := by decide
theorem hpExp556867 : ¬ 556867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556891 : Nat.Prime 556891 := by norm_num
theorem hc1556891 : (K28Cubic.c1 : ZMod 556891) ≠ 0 := by decide
theorem hpExp556891 : ¬ 556891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556931 : Nat.Prime 556931 := by norm_num
theorem hc1556931 : (K28Cubic.c1 : ZMod 556931) ≠ 0 := by decide
theorem hpExp556931 : ¬ 556931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556939 : Nat.Prime 556939 := by norm_num
theorem hc1556939 : (K28Cubic.c1 : ZMod 556939) ≠ 0 := by decide
theorem hpExp556939 : ¬ 556939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556943 : Nat.Prime 556943 := by norm_num
theorem hc1556943 : (K28Cubic.c1 : ZMod 556943) ≠ 0 := by decide
theorem hpExp556943 : ¬ 556943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556957 : Nat.Prime 556957 := by norm_num
theorem hc1556957 : (K28Cubic.c1 : ZMod 556957) ≠ 0 := by decide
theorem hpExp556957 : ¬ 556957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556967 : Nat.Prime 556967 := by norm_num
theorem hc1556967 : (K28Cubic.c1 : ZMod 556967) ≠ 0 := by decide
theorem hpExp556967 : ¬ 556967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556981 : Nat.Prime 556981 := by norm_num
theorem hc1556981 : (K28Cubic.c1 : ZMod 556981) ≠ 0 := by decide
theorem hpExp556981 : ¬ 556981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp556987 : Nat.Prime 556987 := by norm_num
theorem hc1556987 : (K28Cubic.c1 : ZMod 556987) ≠ 0 := by decide
theorem hpExp556987 : ¬ 556987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 556987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557017 : Nat.Prime 557017 := by norm_num
theorem hc1557017 : (K28Cubic.c1 : ZMod 557017) ≠ 0 := by decide
theorem hpExp557017 : ¬ 557017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557021 : Nat.Prime 557021 := by norm_num
theorem hc1557021 : (K28Cubic.c1 : ZMod 557021) ≠ 0 := by decide
theorem hpExp557021 : ¬ 557021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557027 : Nat.Prime 557027 := by norm_num
theorem hc1557027 : (K28Cubic.c1 : ZMod 557027) ≠ 0 := by decide
theorem hpExp557027 : ¬ 557027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557033 : Nat.Prime 557033 := by norm_num
theorem hc1557033 : (K28Cubic.c1 : ZMod 557033) ≠ 0 := by decide
theorem hpExp557033 : ¬ 557033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557041 : Nat.Prime 557041 := by norm_num
theorem hc1557041 : (K28Cubic.c1 : ZMod 557041) ≠ 0 := by decide
theorem hpExp557041 : ¬ 557041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557059 : Nat.Prime 557059 := by norm_num
theorem hc1557059 : (K28Cubic.c1 : ZMod 557059) ≠ 0 := by decide
theorem hpExp557059 : ¬ 557059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557069 : Nat.Prime 557069 := by norm_num
theorem hc1557069 : (K28Cubic.c1 : ZMod 557069) ≠ 0 := by decide
theorem hpExp557069 : ¬ 557069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557087 : Nat.Prime 557087 := by norm_num
theorem hc1557087 : (K28Cubic.c1 : ZMod 557087) ≠ 0 := by decide
theorem hpExp557087 : ¬ 557087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557093 : Nat.Prime 557093 := by norm_num
theorem hc1557093 : (K28Cubic.c1 : ZMod 557093) ≠ 0 := by decide
theorem hpExp557093 : ¬ 557093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557153 : Nat.Prime 557153 := by norm_num
theorem hc1557153 : (K28Cubic.c1 : ZMod 557153) ≠ 0 := by decide
theorem hpExp557153 : ¬ 557153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557159 : Nat.Prime 557159 := by norm_num
theorem hc1557159 : (K28Cubic.c1 : ZMod 557159) ≠ 0 := by decide
theorem hpExp557159 : ¬ 557159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557197 : Nat.Prime 557197 := by norm_num
theorem hc1557197 : (K28Cubic.c1 : ZMod 557197) ≠ 0 := by decide
theorem hpExp557197 : ¬ 557197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557201 : Nat.Prime 557201 := by norm_num
theorem hc1557201 : (K28Cubic.c1 : ZMod 557201) ≠ 0 := by decide
theorem hpExp557201 : ¬ 557201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557261 : Nat.Prime 557261 := by norm_num
theorem hc1557261 : (K28Cubic.c1 : ZMod 557261) ≠ 0 := by decide
theorem hpExp557261 : ¬ 557261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557269 : Nat.Prime 557269 := by norm_num
theorem hc1557269 : (K28Cubic.c1 : ZMod 557269) ≠ 0 := by decide
theorem hpExp557269 : ¬ 557269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557273 : Nat.Prime 557273 := by norm_num
theorem hc1557273 : (K28Cubic.c1 : ZMod 557273) ≠ 0 := by decide
theorem hpExp557273 : ¬ 557273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557281 : Nat.Prime 557281 := by norm_num
theorem hc1557281 : (K28Cubic.c1 : ZMod 557281) ≠ 0 := by decide
theorem hpExp557281 : ¬ 557281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557303 : Nat.Prime 557303 := by norm_num
theorem hc1557303 : (K28Cubic.c1 : ZMod 557303) ≠ 0 := by decide
theorem hpExp557303 : ¬ 557303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557309 : Nat.Prime 557309 := by norm_num
theorem hc1557309 : (K28Cubic.c1 : ZMod 557309) ≠ 0 := by decide
theorem hpExp557309 : ¬ 557309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557321 : Nat.Prime 557321 := by norm_num
theorem hc1557321 : (K28Cubic.c1 : ZMod 557321) ≠ 0 := by decide
theorem hpExp557321 : ¬ 557321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557339 : Nat.Prime 557339 := by norm_num
theorem hc1557339 : (K28Cubic.c1 : ZMod 557339) ≠ 0 := by decide
theorem hpExp557339 : ¬ 557339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557371 : Nat.Prime 557371 := by norm_num
theorem hc1557371 : (K28Cubic.c1 : ZMod 557371) ≠ 0 := by decide
theorem hpExp557371 : ¬ 557371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557377 : Nat.Prime 557377 := by norm_num
theorem hc1557377 : (K28Cubic.c1 : ZMod 557377) ≠ 0 := by decide
theorem hpExp557377 : ¬ 557377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557423 : Nat.Prime 557423 := by norm_num
theorem hc1557423 : (K28Cubic.c1 : ZMod 557423) ≠ 0 := by decide
theorem hpExp557423 : ¬ 557423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557461 : Nat.Prime 557461 := by norm_num
theorem hc1557461 : (K28Cubic.c1 : ZMod 557461) ≠ 0 := by decide
theorem hpExp557461 : ¬ 557461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557483 : Nat.Prime 557483 := by norm_num
theorem hc1557483 : (K28Cubic.c1 : ZMod 557483) ≠ 0 := by decide
theorem hpExp557483 : ¬ 557483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557489 : Nat.Prime 557489 := by norm_num
theorem hc1557489 : (K28Cubic.c1 : ZMod 557489) ≠ 0 := by decide
theorem hpExp557489 : ¬ 557489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557519 : Nat.Prime 557519 := by norm_num
theorem hc1557519 : (K28Cubic.c1 : ZMod 557519) ≠ 0 := by decide
theorem hpExp557519 : ¬ 557519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557533 : Nat.Prime 557533 := by norm_num
theorem hc1557533 : (K28Cubic.c1 : ZMod 557533) ≠ 0 := by decide
theorem hpExp557533 : ¬ 557533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557537 : Nat.Prime 557537 := by norm_num
theorem hc1557537 : (K28Cubic.c1 : ZMod 557537) ≠ 0 := by decide
theorem hpExp557537 : ¬ 557537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557551 : Nat.Prime 557551 := by norm_num
theorem hc1557551 : (K28Cubic.c1 : ZMod 557551) ≠ 0 := by decide
theorem hpExp557551 : ¬ 557551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557573 : Nat.Prime 557573 := by norm_num
theorem hc1557573 : (K28Cubic.c1 : ZMod 557573) ≠ 0 := by decide
theorem hpExp557573 : ¬ 557573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557591 : Nat.Prime 557591 := by norm_num
theorem hc1557591 : (K28Cubic.c1 : ZMod 557591) ≠ 0 := by decide
theorem hpExp557591 : ¬ 557591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557633 : Nat.Prime 557633 := by norm_num
theorem hc1557633 : (K28Cubic.c1 : ZMod 557633) ≠ 0 := by decide
theorem hpExp557633 : ¬ 557633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557639 : Nat.Prime 557639 := by norm_num
theorem hc1557639 : (K28Cubic.c1 : ZMod 557639) ≠ 0 := by decide
theorem hpExp557639 : ¬ 557639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557671 : Nat.Prime 557671 := by norm_num
theorem hc1557671 : (K28Cubic.c1 : ZMod 557671) ≠ 0 := by decide
theorem hpExp557671 : ¬ 557671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557693 : Nat.Prime 557693 := by norm_num
theorem hc1557693 : (K28Cubic.c1 : ZMod 557693) ≠ 0 := by decide
theorem hpExp557693 : ¬ 557693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557729 : Nat.Prime 557729 := by norm_num
theorem hc1557729 : (K28Cubic.c1 : ZMod 557729) ≠ 0 := by decide
theorem hpExp557729 : ¬ 557729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557741 : Nat.Prime 557741 := by norm_num
theorem hc1557741 : (K28Cubic.c1 : ZMod 557741) ≠ 0 := by decide
theorem hpExp557741 : ¬ 557741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557743 : Nat.Prime 557743 := by norm_num
theorem hc1557743 : (K28Cubic.c1 : ZMod 557743) ≠ 0 := by decide
theorem hpExp557743 : ¬ 557743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557747 : Nat.Prime 557747 := by norm_num
theorem hc1557747 : (K28Cubic.c1 : ZMod 557747) ≠ 0 := by decide
theorem hpExp557747 : ¬ 557747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557759 : Nat.Prime 557759 := by norm_num
theorem hc1557759 : (K28Cubic.c1 : ZMod 557759) ≠ 0 := by decide
theorem hpExp557759 : ¬ 557759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557779 : Nat.Prime 557779 := by norm_num
theorem hc1557779 : (K28Cubic.c1 : ZMod 557779) ≠ 0 := by decide
theorem hpExp557779 : ¬ 557779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557801 : Nat.Prime 557801 := by norm_num
theorem hc1557801 : (K28Cubic.c1 : ZMod 557801) ≠ 0 := by decide
theorem hpExp557801 : ¬ 557801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557803 : Nat.Prime 557803 := by norm_num
theorem hc1557803 : (K28Cubic.c1 : ZMod 557803) ≠ 0 := by decide
theorem hpExp557803 : ¬ 557803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557831 : Nat.Prime 557831 := by norm_num
theorem hc1557831 : (K28Cubic.c1 : ZMod 557831) ≠ 0 := by decide
theorem hpExp557831 : ¬ 557831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557857 : Nat.Prime 557857 := by norm_num
theorem hc1557857 : (K28Cubic.c1 : ZMod 557857) ≠ 0 := by decide
theorem hpExp557857 : ¬ 557857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557861 : Nat.Prime 557861 := by norm_num
theorem hc1557861 : (K28Cubic.c1 : ZMod 557861) ≠ 0 := by decide
theorem hpExp557861 : ¬ 557861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557863 : Nat.Prime 557863 := by norm_num
theorem hc1557863 : (K28Cubic.c1 : ZMod 557863) ≠ 0 := by decide
theorem hpExp557863 : ¬ 557863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557899 : Nat.Prime 557899 := by norm_num
theorem hc1557899 : (K28Cubic.c1 : ZMod 557899) ≠ 0 := by decide
theorem hpExp557899 : ¬ 557899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557927 : Nat.Prime 557927 := by norm_num
theorem hc1557927 : (K28Cubic.c1 : ZMod 557927) ≠ 0 := by decide
theorem hpExp557927 : ¬ 557927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp557981 : Nat.Prime 557981 := by norm_num
theorem hc1557981 : (K28Cubic.c1 : ZMod 557981) ≠ 0 := by decide
theorem hpExp557981 : ¬ 557981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 557981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558007 : Nat.Prime 558007 := by norm_num
theorem hc1558007 : (K28Cubic.c1 : ZMod 558007) ≠ 0 := by decide
theorem hpExp558007 : ¬ 558007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558017 : Nat.Prime 558017 := by norm_num
theorem hc1558017 : (K28Cubic.c1 : ZMod 558017) ≠ 0 := by decide
theorem hpExp558017 : ¬ 558017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558067 : Nat.Prime 558067 := by norm_num
theorem hc1558067 : (K28Cubic.c1 : ZMod 558067) ≠ 0 := by decide
theorem hpExp558067 : ¬ 558067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558083 : Nat.Prime 558083 := by norm_num
theorem hc1558083 : (K28Cubic.c1 : ZMod 558083) ≠ 0 := by decide
theorem hpExp558083 : ¬ 558083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558091 : Nat.Prime 558091 := by norm_num
theorem hc1558091 : (K28Cubic.c1 : ZMod 558091) ≠ 0 := by decide
theorem hpExp558091 : ¬ 558091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558113 : Nat.Prime 558113 := by norm_num
theorem hc1558113 : (K28Cubic.c1 : ZMod 558113) ≠ 0 := by decide
theorem hpExp558113 : ¬ 558113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558121 : Nat.Prime 558121 := by norm_num
theorem hc1558121 : (K28Cubic.c1 : ZMod 558121) ≠ 0 := by decide
theorem hpExp558121 : ¬ 558121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558167 : Nat.Prime 558167 := by norm_num
theorem hc1558167 : (K28Cubic.c1 : ZMod 558167) ≠ 0 := by decide
theorem hpExp558167 : ¬ 558167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558179 : Nat.Prime 558179 := by norm_num
theorem hc1558179 : (K28Cubic.c1 : ZMod 558179) ≠ 0 := by decide
theorem hpExp558179 : ¬ 558179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558197 : Nat.Prime 558197 := by norm_num
theorem hc1558197 : (K28Cubic.c1 : ZMod 558197) ≠ 0 := by decide
theorem hpExp558197 : ¬ 558197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558203 : Nat.Prime 558203 := by norm_num
theorem hc1558203 : (K28Cubic.c1 : ZMod 558203) ≠ 0 := by decide
theorem hpExp558203 : ¬ 558203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558223 : Nat.Prime 558223 := by norm_num
theorem hc1558223 : (K28Cubic.c1 : ZMod 558223) ≠ 0 := by decide
theorem hpExp558223 : ¬ 558223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558251 : Nat.Prime 558251 := by norm_num
theorem hc1558251 : (K28Cubic.c1 : ZMod 558251) ≠ 0 := by decide
theorem hpExp558251 : ¬ 558251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558287 : Nat.Prime 558287 := by norm_num
theorem hc1558287 : (K28Cubic.c1 : ZMod 558287) ≠ 0 := by decide
theorem hpExp558287 : ¬ 558287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558401 : Nat.Prime 558401 := by norm_num
theorem hc1558401 : (K28Cubic.c1 : ZMod 558401) ≠ 0 := by decide
theorem hpExp558401 : ¬ 558401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558421 : Nat.Prime 558421 := by norm_num
theorem hc1558421 : (K28Cubic.c1 : ZMod 558421) ≠ 0 := by decide
theorem hpExp558421 : ¬ 558421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558457 : Nat.Prime 558457 := by norm_num
theorem hc1558457 : (K28Cubic.c1 : ZMod 558457) ≠ 0 := by decide
theorem hpExp558457 : ¬ 558457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558469 : Nat.Prime 558469 := by norm_num
theorem hc1558469 : (K28Cubic.c1 : ZMod 558469) ≠ 0 := by decide
theorem hpExp558469 : ¬ 558469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp558473 : Nat.Prime 558473 := by norm_num
theorem hc1558473 : (K28Cubic.c1 : ZMod 558473) ≠ 0 := by decide
theorem hpExp558473 : ¬ 558473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 558473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block45568

/-- Raw-root certificates 45568 through 45823; original columns are stored explicitly. -/
def cert45568 : Fin 256 → RootCert := ![
  { original := ⟨45585, by norm_num⟩, p := 554803, hp := Block45568.hp554803, r := 23003, t := 550471, hrt := by decide, hc1 := Block45568.hc1554803, hpExp := Block45568.hpExp554803, ht := by decide },
  { original := ⟨45586, by norm_num⟩, p := 554849, hp := Block45568.hp554849, r := 514609, t := 413802, hrt := by decide, hc1 := Block45568.hc1554849, hpExp := Block45568.hpExp554849, ht := by decide },
  { original := ⟨45587, by norm_num⟩, p := 554893, hp := Block45568.hp554893, r := 542156, t := 192016, hrt := by decide, hc1 := Block45568.hc1554893, hpExp := Block45568.hpExp554893, ht := by decide },
  { original := ⟨45588, by norm_num⟩, p := 554899, hp := Block45568.hp554899, r := 276706, t := 410636, hrt := by decide, hc1 := Block45568.hc1554899, hpExp := Block45568.hpExp554899, ht := by decide },
  { original := ⟨45589, by norm_num⟩, p := 554923, hp := Block45568.hp554923, r := 27038, t := 326958, hrt := by decide, hc1 := Block45568.hc1554923, hpExp := Block45568.hpExp554923, ht := by decide },
  { original := ⟨45590, by norm_num⟩, p := 554927, hp := Block45568.hp554927, r := 424756, t := 554275, hrt := by decide, hc1 := Block45568.hc1554927, hpExp := Block45568.hpExp554927, ht := by decide },
  { original := ⟨45591, by norm_num⟩, p := 554951, hp := Block45568.hp554951, r := 91503, t := 532197, hrt := by decide, hc1 := Block45568.hc1554951, hpExp := Block45568.hpExp554951, ht := by decide },
  { original := ⟨45592, by norm_num⟩, p := 554959, hp := Block45568.hp554959, r := 219889, t := 342423, hrt := by decide, hc1 := Block45568.hc1554959, hpExp := Block45568.hpExp554959, ht := by decide },
  { original := ⟨45593, by norm_num⟩, p := 554969, hp := Block45568.hp554969, r := 433953, t := 302818, hrt := by decide, hc1 := Block45568.hc1554969, hpExp := Block45568.hpExp554969, ht := by decide },
  { original := ⟨45594, by norm_num⟩, p := 555029, hp := Block45568.hp555029, r := 217678, t := 313393, hrt := by decide, hc1 := Block45568.hc1555029, hpExp := Block45568.hpExp555029, ht := by decide },
  { original := ⟨45595, by norm_num⟩, p := 555041, hp := Block45568.hp555041, r := 5870, t := 404761, hrt := by decide, hc1 := Block45568.hc1555041, hpExp := Block45568.hpExp555041, ht := by decide },
  { original := ⟨45596, by norm_num⟩, p := 555043, hp := Block45568.hp555043, r := 61531, t := 516090, hrt := by decide, hc1 := Block45568.hc1555043, hpExp := Block45568.hpExp555043, ht := by decide },
  { original := ⟨45597, by norm_num⟩, p := 555053, hp := Block45568.hp555053, r := 247122, t := 482981, hrt := by decide, hc1 := Block45568.hc1555053, hpExp := Block45568.hpExp555053, ht := by decide },
  { original := ⟨45598, by norm_num⟩, p := 555073, hp := Block45568.hp555073, r := 525687, t := 3124, hrt := by decide, hc1 := Block45568.hc1555073, hpExp := Block45568.hpExp555073, ht := by decide },
  { original := ⟨45599, by norm_num⟩, p := 555077, hp := Block45568.hp555077, r := 333878, t := 13488, hrt := by decide, hc1 := Block45568.hc1555077, hpExp := Block45568.hpExp555077, ht := by decide },
  { original := ⟨45600, by norm_num⟩, p := 555091, hp := Block45568.hp555091, r := 256756, t := 223513, hrt := by decide, hc1 := Block45568.hc1555091, hpExp := Block45568.hpExp555091, ht := by decide },
  { original := ⟨45601, by norm_num⟩, p := 555097, hp := Block45568.hp555097, r := 332122, t := 382415, hrt := by decide, hc1 := Block45568.hc1555097, hpExp := Block45568.hpExp555097, ht := by decide },
  { original := ⟨45602, by norm_num⟩, p := 555119, hp := Block45568.hp555119, r := 121513, t := 56391, hrt := by decide, hc1 := Block45568.hc1555119, hpExp := Block45568.hpExp555119, ht := by decide },
  { original := ⟨45603, by norm_num⟩, p := 555119, hp := Block45568.hp555119, r := 377171, t := 184056, hrt := by decide, hc1 := Block45568.hc1555119, hpExp := Block45568.hpExp555119, ht := by decide },
  { original := ⟨45604, by norm_num⟩, p := 555119, hp := Block45568.hp555119, r := 379183, t := 314672, hrt := by decide, hc1 := Block45568.hc1555119, hpExp := Block45568.hpExp555119, ht := by decide },
  { original := ⟨45605, by norm_num⟩, p := 555167, hp := Block45568.hp555167, r := 318820, t := 93935, hrt := by decide, hc1 := Block45568.hc1555167, hpExp := Block45568.hpExp555167, ht := by decide },
  { original := ⟨45606, by norm_num⟩, p := 555167, hp := Block45568.hp555167, r := 445256, t := 385534, hrt := by decide, hc1 := Block45568.hc1555167, hpExp := Block45568.hpExp555167, ht := by decide },
  { original := ⟨45607, by norm_num⟩, p := 555167, hp := Block45568.hp555167, r := 538448, t := 75698, hrt := by decide, hc1 := Block45568.hc1555167, hpExp := Block45568.hpExp555167, ht := by decide },
  { original := ⟨45608, by norm_num⟩, p := 555209, hp := Block45568.hp555209, r := 193987, t := 521825, hrt := by decide, hc1 := Block45568.hc1555209, hpExp := Block45568.hpExp555209, ht := by decide },
  { original := ⟨45609, by norm_num⟩, p := 555221, hp := Block45568.hp555221, r := 120301, t := 388698, hrt := by decide, hc1 := Block45568.hc1555221, hpExp := Block45568.hpExp555221, ht := by decide },
  { original := ⟨45610, by norm_num⟩, p := 555251, hp := Block45568.hp555251, r := 422110, t := 438308, hrt := by decide, hc1 := Block45568.hc1555251, hpExp := Block45568.hpExp555251, ht := by decide },
  { original := ⟨45611, by norm_num⟩, p := 555257, hp := Block45568.hp555257, r := 162823, t := 187140, hrt := by decide, hc1 := Block45568.hc1555257, hpExp := Block45568.hpExp555257, ht := by decide },
  { original := ⟨45612, by norm_num⟩, p := 555301, hp := Block45568.hp555301, r := 299616, t := 419893, hrt := by decide, hc1 := Block45568.hc1555301, hpExp := Block45568.hpExp555301, ht := by decide },
  { original := ⟨45613, by norm_num⟩, p := 555307, hp := Block45568.hp555307, r := 162155, t := 69506, hrt := by decide, hc1 := Block45568.hc1555307, hpExp := Block45568.hpExp555307, ht := by decide },
  { original := ⟨45614, by norm_num⟩, p := 555337, hp := Block45568.hp555337, r := 135675, t := 320008, hrt := by decide, hc1 := Block45568.hc1555337, hpExp := Block45568.hpExp555337, ht := by decide },
  { original := ⟨45615, by norm_num⟩, p := 555349, hp := Block45568.hp555349, r := 24401, t := 263111, hrt := by decide, hc1 := Block45568.hc1555349, hpExp := Block45568.hpExp555349, ht := by decide },
  { original := ⟨45616, by norm_num⟩, p := 555361, hp := Block45568.hp555361, r := 525848, t := 166543, hrt := by decide, hc1 := Block45568.hc1555361, hpExp := Block45568.hpExp555361, ht := by decide },
  { original := ⟨45617, by norm_num⟩, p := 555383, hp := Block45568.hp555383, r := 221014, t := 188144, hrt := by decide, hc1 := Block45568.hc1555383, hpExp := Block45568.hpExp555383, ht := by decide },
  { original := ⟨45618, by norm_num⟩, p := 555391, hp := Block45568.hp555391, r := 232644, t := 534722, hrt := by decide, hc1 := Block45568.hc1555391, hpExp := Block45568.hpExp555391, ht := by decide },
  { original := ⟨45619, by norm_num⟩, p := 555391, hp := Block45568.hp555391, r := 349133, t := 517624, hrt := by decide, hc1 := Block45568.hc1555391, hpExp := Block45568.hpExp555391, ht := by decide },
  { original := ⟨45620, by norm_num⟩, p := 555391, hp := Block45568.hp555391, r := 425960, t := 58436, hrt := by decide, hc1 := Block45568.hc1555391, hpExp := Block45568.hpExp555391, ht := by decide },
  { original := ⟨45621, by norm_num⟩, p := 555439, hp := Block45568.hp555439, r := 543181, t := 544899, hrt := by decide, hc1 := Block45568.hc1555439, hpExp := Block45568.hpExp555439, ht := by decide },
  { original := ⟨45622, by norm_num⟩, p := 555461, hp := Block45568.hp555461, r := 235150, t := 511765, hrt := by decide, hc1 := Block45568.hc1555461, hpExp := Block45568.hpExp555461, ht := by decide },
  { original := ⟨45623, by norm_num⟩, p := 555461, hp := Block45568.hp555461, r := 271875, t := 27175, hrt := by decide, hc1 := Block45568.hc1555461, hpExp := Block45568.hpExp555461, ht := by decide },
  { original := ⟨45624, by norm_num⟩, p := 555461, hp := Block45568.hp555461, r := 385737, t := 16521, hrt := by decide, hc1 := Block45568.hc1555461, hpExp := Block45568.hpExp555461, ht := by decide },
  { original := ⟨45625, by norm_num⟩, p := 555487, hp := Block45568.hp555487, r := 542747, t := 235827, hrt := by decide, hc1 := Block45568.hc1555487, hpExp := Block45568.hpExp555487, ht := by decide },
  { original := ⟨45626, by norm_num⟩, p := 555523, hp := Block45568.hp555523, r := 285024, t := 14290, hrt := by decide, hc1 := Block45568.hc1555523, hpExp := Block45568.hpExp555523, ht := by decide },
  { original := ⟨45627, by norm_num⟩, p := 555523, hp := Block45568.hp555523, r := 440011, t := 62324, hrt := by decide, hc1 := Block45568.hc1555523, hpExp := Block45568.hpExp555523, ht := by decide },
  { original := ⟨45628, by norm_num⟩, p := 555523, hp := Block45568.hp555523, r := 545778, t := 478909, hrt := by decide, hc1 := Block45568.hc1555523, hpExp := Block45568.hpExp555523, ht := by decide },
  { original := ⟨45629, by norm_num⟩, p := 555557, hp := Block45568.hp555557, r := 221007, t := 523292, hrt := by decide, hc1 := Block45568.hc1555557, hpExp := Block45568.hpExp555557, ht := by decide },
  { original := ⟨45630, by norm_num⟩, p := 555589, hp := Block45568.hp555589, r := 117208, t := 88080, hrt := by decide, hc1 := Block45568.hc1555589, hpExp := Block45568.hpExp555589, ht := by decide },
  { original := ⟨45631, by norm_num⟩, p := 555593, hp := Block45568.hp555593, r := 242294, t := 178514, hrt := by decide, hc1 := Block45568.hc1555593, hpExp := Block45568.hpExp555593, ht := by decide },
  { original := ⟨45632, by norm_num⟩, p := 555661, hp := Block45568.hp555661, r := 323976, t := 243008, hrt := by decide, hc1 := Block45568.hc1555661, hpExp := Block45568.hpExp555661, ht := by decide },
  { original := ⟨45633, by norm_num⟩, p := 555671, hp := Block45568.hp555671, r := 369196, t := 497757, hrt := by decide, hc1 := Block45568.hc1555671, hpExp := Block45568.hpExp555671, ht := by decide },
  { original := ⟨45634, by norm_num⟩, p := 555677, hp := Block45568.hp555677, r := 112935, t := 255938, hrt := by decide, hc1 := Block45568.hc1555677, hpExp := Block45568.hpExp555677, ht := by decide },
  { original := ⟨45635, by norm_num⟩, p := 555677, hp := Block45568.hp555677, r := 122058, t := 376825, hrt := by decide, hc1 := Block45568.hc1555677, hpExp := Block45568.hpExp555677, ht := by decide },
  { original := ⟨45636, by norm_num⟩, p := 555677, hp := Block45568.hp555677, r := 538216, t := 478591, hrt := by decide, hc1 := Block45568.hc1555677, hpExp := Block45568.hpExp555677, ht := by decide },
  { original := ⟨45637, by norm_num⟩, p := 555683, hp := Block45568.hp555683, r := 317680, t := 512856, hrt := by decide, hc1 := Block45568.hc1555683, hpExp := Block45568.hpExp555683, ht := by decide },
  { original := ⟨45638, by norm_num⟩, p := 555691, hp := Block45568.hp555691, r := 400194, t := 441285, hrt := by decide, hc1 := Block45568.hc1555691, hpExp := Block45568.hpExp555691, ht := by decide },
  { original := ⟨45639, by norm_num⟩, p := 555697, hp := Block45568.hp555697, r := 73560, t := 500399, hrt := by decide, hc1 := Block45568.hc1555697, hpExp := Block45568.hpExp555697, ht := by decide },
  { original := ⟨45640, by norm_num⟩, p := 555707, hp := Block45568.hp555707, r := 149597, t := 234220, hrt := by decide, hc1 := Block45568.hc1555707, hpExp := Block45568.hpExp555707, ht := by decide },
  { original := ⟨45641, by norm_num⟩, p := 555823, hp := Block45568.hp555823, r := 545032, t := 106273, hrt := by decide, hc1 := Block45568.hc1555823, hpExp := Block45568.hpExp555823, ht := by decide },
  { original := ⟨45642, by norm_num⟩, p := 555827, hp := Block45568.hp555827, r := 381551, t := 384453, hrt := by decide, hc1 := Block45568.hc1555827, hpExp := Block45568.hpExp555827, ht := by decide },
  { original := ⟨45643, by norm_num⟩, p := 555827, hp := Block45568.hp555827, r := 404235, t := 543468, hrt := by decide, hc1 := Block45568.hc1555827, hpExp := Block45568.hpExp555827, ht := by decide },
  { original := ⟨45644, by norm_num⟩, p := 555827, hp := Block45568.hp555827, r := 430027, t := 183733, hrt := by decide, hc1 := Block45568.hc1555827, hpExp := Block45568.hpExp555827, ht := by decide },
  { original := ⟨45645, by norm_num⟩, p := 555829, hp := Block45568.hp555829, r := 171414, t := 113799, hrt := by decide, hc1 := Block45568.hc1555829, hpExp := Block45568.hpExp555829, ht := by decide },
  { original := ⟨45646, by norm_num⟩, p := 555829, hp := Block45568.hp555829, r := 253419, t := 358753, hrt := by decide, hc1 := Block45568.hc1555829, hpExp := Block45568.hpExp555829, ht := by decide },
  { original := ⟨45647, by norm_num⟩, p := 555829, hp := Block45568.hp555829, r := 337538, t := 83277, hrt := by decide, hc1 := Block45568.hc1555829, hpExp := Block45568.hpExp555829, ht := by decide },
  { original := ⟨45648, by norm_num⟩, p := 555853, hp := Block45568.hp555853, r := 335959, t := 262808, hrt := by decide, hc1 := Block45568.hc1555853, hpExp := Block45568.hpExp555853, ht := by decide },
  { original := ⟨45649, by norm_num⟩, p := 555857, hp := Block45568.hp555857, r := 422206, t := 108671, hrt := by decide, hc1 := Block45568.hc1555857, hpExp := Block45568.hpExp555857, ht := by decide },
  { original := ⟨45650, by norm_num⟩, p := 555931, hp := Block45568.hp555931, r := 68607, t := 352172, hrt := by decide, hc1 := Block45568.hc1555931, hpExp := Block45568.hpExp555931, ht := by decide },
  { original := ⟨45651, by norm_num⟩, p := 555941, hp := Block45568.hp555941, r := 198230, t := 17325, hrt := by decide, hc1 := Block45568.hc1555941, hpExp := Block45568.hpExp555941, ht := by decide },
  { original := ⟨45652, by norm_num⟩, p := 555967, hp := Block45568.hp555967, r := 26408, t := 416942, hrt := by decide, hc1 := Block45568.hc1555967, hpExp := Block45568.hpExp555967, ht := by decide },
  { original := ⟨45653, by norm_num⟩, p := 555967, hp := Block45568.hp555967, r := 129626, t := 78093, hrt := by decide, hc1 := Block45568.hc1555967, hpExp := Block45568.hpExp555967, ht := by decide },
  { original := ⟨45654, by norm_num⟩, p := 555967, hp := Block45568.hp555967, r := 175129, t := 60932, hrt := by decide, hc1 := Block45568.hc1555967, hpExp := Block45568.hpExp555967, ht := by decide },
  { original := ⟨45655, by norm_num⟩, p := 556043, hp := Block45568.hp556043, r := 390917, t := 335235, hrt := by decide, hc1 := Block45568.hc1556043, hpExp := Block45568.hpExp556043, ht := by decide },
  { original := ⟨45656, by norm_num⟩, p := 556067, hp := Block45568.hp556067, r := 21855, t := 400083, hrt := by decide, hc1 := Block45568.hc1556067, hpExp := Block45568.hpExp556067, ht := by decide },
  { original := ⟨45657, by norm_num⟩, p := 556067, hp := Block45568.hp556067, r := 455644, t := 407207, hrt := by decide, hc1 := Block45568.hc1556067, hpExp := Block45568.hpExp556067, ht := by decide },
  { original := ⟨45658, by norm_num⟩, p := 556067, hp := Block45568.hp556067, r := 542396, t := 304844, hrt := by decide, hc1 := Block45568.hc1556067, hpExp := Block45568.hpExp556067, ht := by decide },
  { original := ⟨45659, by norm_num⟩, p := 556069, hp := Block45568.hp556069, r := 101482, t := 514282, hrt := by decide, hc1 := Block45568.hc1556069, hpExp := Block45568.hpExp556069, ht := by decide },
  { original := ⟨45660, by norm_num⟩, p := 556069, hp := Block45568.hp556069, r := 244270, t := 302776, hrt := by decide, hc1 := Block45568.hc1556069, hpExp := Block45568.hpExp556069, ht := by decide },
  { original := ⟨45661, by norm_num⟩, p := 556069, hp := Block45568.hp556069, r := 506654, t := 295080, hrt := by decide, hc1 := Block45568.hc1556069, hpExp := Block45568.hpExp556069, ht := by decide },
  { original := ⟨45662, by norm_num⟩, p := 556093, hp := Block45568.hp556093, r := 19574, t := 22581, hrt := by decide, hc1 := Block45568.hc1556093, hpExp := Block45568.hpExp556093, ht := by decide },
  { original := ⟨45663, by norm_num⟩, p := 556093, hp := Block45568.hp556093, r := 204641, t := 369191, hrt := by decide, hc1 := Block45568.hc1556093, hpExp := Block45568.hpExp556093, ht := by decide },
  { original := ⟨45664, by norm_num⟩, p := 556093, hp := Block45568.hp556093, r := 306085, t := 164321, hrt := by decide, hc1 := Block45568.hc1556093, hpExp := Block45568.hpExp556093, ht := by decide },
  { original := ⟨45665, by norm_num⟩, p := 556103, hp := Block45568.hp556103, r := 262354, t := 360804, hrt := by decide, hc1 := Block45568.hc1556103, hpExp := Block45568.hpExp556103, ht := by decide },
  { original := ⟨45666, by norm_num⟩, p := 556159, hp := Block45568.hp556159, r := 183280, t := 295016, hrt := by decide, hc1 := Block45568.hc1556159, hpExp := Block45568.hpExp556159, ht := by decide },
  { original := ⟨45667, by norm_num⟩, p := 556219, hp := Block45568.hp556219, r := 97579, t := 485600, hrt := by decide, hc1 := Block45568.hc1556219, hpExp := Block45568.hpExp556219, ht := by decide },
  { original := ⟨45668, by norm_num⟩, p := 556229, hp := Block45568.hp556229, r := 510059, t := 321399, hrt := by decide, hc1 := Block45568.hc1556229, hpExp := Block45568.hpExp556229, ht := by decide },
  { original := ⟨45669, by norm_num⟩, p := 556243, hp := Block45568.hp556243, r := 192318, t := 438637, hrt := by decide, hc1 := Block45568.hc1556243, hpExp := Block45568.hpExp556243, ht := by decide },
  { original := ⟨45670, by norm_num⟩, p := 556261, hp := Block45568.hp556261, r := 158431, t := 160606, hrt := by decide, hc1 := Block45568.hc1556261, hpExp := Block45568.hpExp556261, ht := by decide },
  { original := ⟨45671, by norm_num⟩, p := 556267, hp := Block45568.hp556267, r := 4865, t := 22612, hrt := by decide, hc1 := Block45568.hc1556267, hpExp := Block45568.hpExp556267, ht := by decide },
  { original := ⟨45672, by norm_num⟩, p := 556271, hp := Block45568.hp556271, r := 544158, t := 221689, hrt := by decide, hc1 := Block45568.hc1556271, hpExp := Block45568.hpExp556271, ht := by decide },
  { original := ⟨45673, by norm_num⟩, p := 556273, hp := Block45568.hp556273, r := 258731, t := 128528, hrt := by decide, hc1 := Block45568.hc1556273, hpExp := Block45568.hpExp556273, ht := by decide },
  { original := ⟨45674, by norm_num⟩, p := 556279, hp := Block45568.hp556279, r := 237799, t := 114988, hrt := by decide, hc1 := Block45568.hc1556279, hpExp := Block45568.hpExp556279, ht := by decide },
  { original := ⟨45675, by norm_num⟩, p := 556327, hp := Block45568.hp556327, r := 234754, t := 193220, hrt := by decide, hc1 := Block45568.hc1556327, hpExp := Block45568.hpExp556327, ht := by decide },
  { original := ⟨45676, by norm_num⟩, p := 556343, hp := Block45568.hp556343, r := 534055, t := 346757, hrt := by decide, hc1 := Block45568.hc1556343, hpExp := Block45568.hpExp556343, ht := by decide },
  { original := ⟨45677, by norm_num⟩, p := 556351, hp := Block45568.hp556351, r := 129403, t := 360173, hrt := by decide, hc1 := Block45568.hc1556351, hpExp := Block45568.hpExp556351, ht := by decide },
  { original := ⟨45678, by norm_num⟩, p := 556351, hp := Block45568.hp556351, r := 444420, t := 497179, hrt := by decide, hc1 := Block45568.hc1556351, hpExp := Block45568.hpExp556351, ht := by decide },
  { original := ⟨45679, by norm_num⟩, p := 556351, hp := Block45568.hp556351, r := 508063, t := 255350, hrt := by decide, hc1 := Block45568.hc1556351, hpExp := Block45568.hpExp556351, ht := by decide },
  { original := ⟨45680, by norm_num⟩, p := 556373, hp := Block45568.hp556373, r := 355792, t := 239084, hrt := by decide, hc1 := Block45568.hc1556373, hpExp := Block45568.hpExp556373, ht := by decide },
  { original := ⟨45681, by norm_num⟩, p := 556403, hp := Block45568.hp556403, r := 226599, t := 433187, hrt := by decide, hc1 := Block45568.hc1556403, hpExp := Block45568.hpExp556403, ht := by decide },
  { original := ⟨45682, by norm_num⟩, p := 556403, hp := Block45568.hp556403, r := 403607, t := 418843, hrt := by decide, hc1 := Block45568.hc1556403, hpExp := Block45568.hpExp556403, ht := by decide },
  { original := ⟨45683, by norm_num⟩, p := 556403, hp := Block45568.hp556403, r := 450687, t := 260776, hrt := by decide, hc1 := Block45568.hc1556403, hpExp := Block45568.hpExp556403, ht := by decide },
  { original := ⟨45684, by norm_num⟩, p := 556441, hp := Block45568.hp556441, r := 477584, t := 541795, hrt := by decide, hc1 := Block45568.hc1556441, hpExp := Block45568.hpExp556441, ht := by decide },
  { original := ⟨45685, by norm_num⟩, p := 556459, hp := Block45568.hp556459, r := 421470, t := 293873, hrt := by decide, hc1 := Block45568.hc1556459, hpExp := Block45568.hpExp556459, ht := by decide },
  { original := ⟨45686, by norm_num⟩, p := 556477, hp := Block45568.hp556477, r := 96377, t := 83572, hrt := by decide, hc1 := Block45568.hc1556477, hpExp := Block45568.hpExp556477, ht := by decide },
  { original := ⟨45687, by norm_num⟩, p := 556477, hp := Block45568.hp556477, r := 296741, t := 119394, hrt := by decide, hc1 := Block45568.hc1556477, hpExp := Block45568.hpExp556477, ht := by decide },
  { original := ⟨45688, by norm_num⟩, p := 556477, hp := Block45568.hp556477, r := 521241, t := 353511, hrt := by decide, hc1 := Block45568.hc1556477, hpExp := Block45568.hpExp556477, ht := by decide },
  { original := ⟨45689, by norm_num⟩, p := 556487, hp := Block45568.hp556487, r := 303486, t := 326748, hrt := by decide, hc1 := Block45568.hc1556487, hpExp := Block45568.hpExp556487, ht := by decide },
  { original := ⟨45690, by norm_num⟩, p := 556513, hp := Block45568.hp556513, r := 196639, t := 437912, hrt := by decide, hc1 := Block45568.hc1556513, hpExp := Block45568.hpExp556513, ht := by decide },
  { original := ⟨45691, by norm_num⟩, p := 556513, hp := Block45568.hp556513, r := 220158, t := 118138, hrt := by decide, hc1 := Block45568.hc1556513, hpExp := Block45568.hpExp556513, ht := by decide },
  { original := ⟨45692, by norm_num⟩, p := 556513, hp := Block45568.hp556513, r := 550247, t := 463, hrt := by decide, hc1 := Block45568.hc1556513, hpExp := Block45568.hpExp556513, ht := by decide },
  { original := ⟨45693, by norm_num⟩, p := 556559, hp := Block45568.hp556559, r := 409896, t := 367030, hrt := by decide, hc1 := Block45568.hc1556559, hpExp := Block45568.hpExp556559, ht := by decide },
  { original := ⟨45694, by norm_num⟩, p := 556583, hp := Block45568.hp556583, r := 69768, t := 300168, hrt := by decide, hc1 := Block45568.hc1556583, hpExp := Block45568.hpExp556583, ht := by decide },
  { original := ⟨45695, by norm_num⟩, p := 556583, hp := Block45568.hp556583, r := 386791, t := 168678, hrt := by decide, hc1 := Block45568.hc1556583, hpExp := Block45568.hpExp556583, ht := by decide },
  { original := ⟨45696, by norm_num⟩, p := 556583, hp := Block45568.hp556583, r := 424176, t := 87737, hrt := by decide, hc1 := Block45568.hc1556583, hpExp := Block45568.hpExp556583, ht := by decide },
  { original := ⟨45697, by norm_num⟩, p := 556601, hp := Block45568.hp556601, r := 288365, t := 373145, hrt := by decide, hc1 := Block45568.hc1556601, hpExp := Block45568.hpExp556601, ht := by decide },
  { original := ⟨45698, by norm_num⟩, p := 556607, hp := Block45568.hp556607, r := 243209, t := 157268, hrt := by decide, hc1 := Block45568.hc1556607, hpExp := Block45568.hpExp556607, ht := by decide },
  { original := ⟨45699, by norm_num⟩, p := 556609, hp := Block45568.hp556609, r := 385852, t := 34379, hrt := by decide, hc1 := Block45568.hc1556609, hpExp := Block45568.hpExp556609, ht := by decide },
  { original := ⟨45700, by norm_num⟩, p := 556627, hp := Block45568.hp556627, r := 46189, t := 111557, hrt := by decide, hc1 := Block45568.hc1556627, hpExp := Block45568.hpExp556627, ht := by decide },
  { original := ⟨45701, by norm_num⟩, p := 556627, hp := Block45568.hp556627, r := 179091, t := 245156, hrt := by decide, hc1 := Block45568.hc1556627, hpExp := Block45568.hpExp556627, ht := by decide },
  { original := ⟨45702, by norm_num⟩, p := 556627, hp := Block45568.hp556627, r := 442957, t := 199914, hrt := by decide, hc1 := Block45568.hc1556627, hpExp := Block45568.hpExp556627, ht := by decide },
  { original := ⟨45703, by norm_num⟩, p := 556639, hp := Block45568.hp556639, r := 348559, t := 403014, hrt := by decide, hc1 := Block45568.hc1556639, hpExp := Block45568.hpExp556639, ht := by decide },
  { original := ⟨45704, by norm_num⟩, p := 556651, hp := Block45568.hp556651, r := 57495, t := 161459, hrt := by decide, hc1 := Block45568.hc1556651, hpExp := Block45568.hpExp556651, ht := by decide },
  { original := ⟨45705, by norm_num⟩, p := 556651, hp := Block45568.hp556651, r := 75396, t := 437781, hrt := by decide, hc1 := Block45568.hc1556651, hpExp := Block45568.hpExp556651, ht := by decide },
  { original := ⟨45706, by norm_num⟩, p := 556651, hp := Block45568.hp556651, r := 337100, t := 514062, hrt := by decide, hc1 := Block45568.hc1556651, hpExp := Block45568.hpExp556651, ht := by decide },
  { original := ⟨45707, by norm_num⟩, p := 556687, hp := Block45568.hp556687, r := 317770, t := 63306, hrt := by decide, hc1 := Block45568.hc1556687, hpExp := Block45568.hpExp556687, ht := by decide },
  { original := ⟨45708, by norm_num⟩, p := 556693, hp := Block45568.hp556693, r := 364934, t := 172204, hrt := by decide, hc1 := Block45568.hc1556693, hpExp := Block45568.hpExp556693, ht := by decide },
  { original := ⟨45709, by norm_num⟩, p := 556697, hp := Block45568.hp556697, r := 534775, t := 104104, hrt := by decide, hc1 := Block45568.hc1556697, hpExp := Block45568.hpExp556697, ht := by decide },
  { original := ⟨45710, by norm_num⟩, p := 556709, hp := Block45568.hp556709, r := 373659, t := 218054, hrt := by decide, hc1 := Block45568.hc1556709, hpExp := Block45568.hpExp556709, ht := by decide },
  { original := ⟨45711, by norm_num⟩, p := 556727, hp := Block45568.hp556727, r := 33904, t := 511201, hrt := by decide, hc1 := Block45568.hc1556727, hpExp := Block45568.hpExp556727, ht := by decide },
  { original := ⟨45712, by norm_num⟩, p := 556741, hp := Block45568.hp556741, r := 152289, t := 187719, hrt := by decide, hc1 := Block45568.hc1556741, hpExp := Block45568.hpExp556741, ht := by decide },
  { original := ⟨45713, by norm_num⟩, p := 556769, hp := Block45568.hp556769, r := 447608, t := 173812, hrt := by decide, hc1 := Block45568.hc1556769, hpExp := Block45568.hpExp556769, ht := by decide },
  { original := ⟨45714, by norm_num⟩, p := 556781, hp := Block45568.hp556781, r := 26401, t := 24602, hrt := by decide, hc1 := Block45568.hc1556781, hpExp := Block45568.hpExp556781, ht := by decide },
  { original := ⟨45715, by norm_num⟩, p := 556781, hp := Block45568.hp556781, r := 225839, t := 541842, hrt := by decide, hc1 := Block45568.hc1556781, hpExp := Block45568.hpExp556781, ht := by decide },
  { original := ⟨45716, by norm_num⟩, p := 556781, hp := Block45568.hp556781, r := 318889, t := 547118, hrt := by decide, hc1 := Block45568.hc1556781, hpExp := Block45568.hpExp556781, ht := by decide },
  { original := ⟨45717, by norm_num⟩, p := 556793, hp := Block45568.hp556793, r := 443542, t := 243858, hrt := by decide, hc1 := Block45568.hc1556793, hpExp := Block45568.hpExp556793, ht := by decide },
  { original := ⟨45718, by norm_num⟩, p := 556799, hp := Block45568.hp556799, r := 47957, t := 526474, hrt := by decide, hc1 := Block45568.hc1556799, hpExp := Block45568.hpExp556799, ht := by decide },
  { original := ⟨45719, by norm_num⟩, p := 556817, hp := Block45568.hp556817, r := 457853, t := 503199, hrt := by decide, hc1 := Block45568.hc1556817, hpExp := Block45568.hpExp556817, ht := by decide },
  { original := ⟨45720, by norm_num⟩, p := 556841, hp := Block45568.hp556841, r := 415261, t := 385662, hrt := by decide, hc1 := Block45568.hc1556841, hpExp := Block45568.hpExp556841, ht := by decide },
  { original := ⟨45721, by norm_num⟩, p := 556849, hp := Block45568.hp556849, r := 43589, t := 100422, hrt := by decide, hc1 := Block45568.hc1556849, hpExp := Block45568.hpExp556849, ht := by decide },
  { original := ⟨45722, by norm_num⟩, p := 556867, hp := Block45568.hp556867, r := 22888, t := 192648, hrt := by decide, hc1 := Block45568.hc1556867, hpExp := Block45568.hpExp556867, ht := by decide },
  { original := ⟨45723, by norm_num⟩, p := 556867, hp := Block45568.hp556867, r := 81344, t := 32191, hrt := by decide, hc1 := Block45568.hc1556867, hpExp := Block45568.hpExp556867, ht := by decide },
  { original := ⟨45724, by norm_num⟩, p := 556867, hp := Block45568.hp556867, r := 248932, t := 332028, hrt := by decide, hc1 := Block45568.hc1556867, hpExp := Block45568.hpExp556867, ht := by decide },
  { original := ⟨45725, by norm_num⟩, p := 556891, hp := Block45568.hp556891, r := 19251, t := 232410, hrt := by decide, hc1 := Block45568.hc1556891, hpExp := Block45568.hpExp556891, ht := by decide },
  { original := ⟨45726, by norm_num⟩, p := 556891, hp := Block45568.hp556891, r := 50403, t := 265104, hrt := by decide, hc1 := Block45568.hc1556891, hpExp := Block45568.hpExp556891, ht := by decide },
  { original := ⟨45727, by norm_num⟩, p := 556891, hp := Block45568.hp556891, r := 405138, t := 59377, hrt := by decide, hc1 := Block45568.hc1556891, hpExp := Block45568.hpExp556891, ht := by decide },
  { original := ⟨45728, by norm_num⟩, p := 556931, hp := Block45568.hp556931, r := 87319, t := 252150, hrt := by decide, hc1 := Block45568.hc1556931, hpExp := Block45568.hpExp556931, ht := by decide },
  { original := ⟨45729, by norm_num⟩, p := 556931, hp := Block45568.hp556931, r := 381979, t := 372456, hrt := by decide, hc1 := Block45568.hc1556931, hpExp := Block45568.hpExp556931, ht := by decide },
  { original := ⟨45730, by norm_num⟩, p := 556931, hp := Block45568.hp556931, r := 398183, t := 489256, hrt := by decide, hc1 := Block45568.hc1556931, hpExp := Block45568.hpExp556931, ht := by decide },
  { original := ⟨45731, by norm_num⟩, p := 556939, hp := Block45568.hp556939, r := 367962, t := 470589, hrt := by decide, hc1 := Block45568.hc1556939, hpExp := Block45568.hpExp556939, ht := by decide },
  { original := ⟨45732, by norm_num⟩, p := 556943, hp := Block45568.hp556943, r := 417730, t := 201634, hrt := by decide, hc1 := Block45568.hc1556943, hpExp := Block45568.hpExp556943, ht := by decide },
  { original := ⟨45733, by norm_num⟩, p := 556957, hp := Block45568.hp556957, r := 439174, t := 414764, hrt := by decide, hc1 := Block45568.hc1556957, hpExp := Block45568.hpExp556957, ht := by decide },
  { original := ⟨45734, by norm_num⟩, p := 556967, hp := Block45568.hp556967, r := 33325, t := 414570, hrt := by decide, hc1 := Block45568.hc1556967, hpExp := Block45568.hpExp556967, ht := by decide },
  { original := ⟨45735, by norm_num⟩, p := 556967, hp := Block45568.hp556967, r := 405659, t := 391450, hrt := by decide, hc1 := Block45568.hc1556967, hpExp := Block45568.hpExp556967, ht := by decide },
  { original := ⟨45736, by norm_num⟩, p := 556967, hp := Block45568.hp556967, r := 433894, t := 307914, hrt := by decide, hc1 := Block45568.hc1556967, hpExp := Block45568.hpExp556967, ht := by decide },
  { original := ⟨45737, by norm_num⟩, p := 556981, hp := Block45568.hp556981, r := 23252, t := 439633, hrt := by decide, hc1 := Block45568.hc1556981, hpExp := Block45568.hpExp556981, ht := by decide },
  { original := ⟨45738, by norm_num⟩, p := 556987, hp := Block45568.hp556987, r := 336315, t := 231225, hrt := by decide, hc1 := Block45568.hc1556987, hpExp := Block45568.hpExp556987, ht := by decide },
  { original := ⟨45739, by norm_num⟩, p := 557017, hp := Block45568.hp557017, r := 446839, t := 184825, hrt := by decide, hc1 := Block45568.hc1557017, hpExp := Block45568.hpExp557017, ht := by decide },
  { original := ⟨45740, by norm_num⟩, p := 557021, hp := Block45568.hp557021, r := 86675, t := 65390, hrt := by decide, hc1 := Block45568.hc1557021, hpExp := Block45568.hpExp557021, ht := by decide },
  { original := ⟨45741, by norm_num⟩, p := 557027, hp := Block45568.hp557027, r := 433435, t := 345451, hrt := by decide, hc1 := Block45568.hc1557027, hpExp := Block45568.hpExp557027, ht := by decide },
  { original := ⟨45742, by norm_num⟩, p := 557027, hp := Block45568.hp557027, r := 466283, t := 220374, hrt := by decide, hc1 := Block45568.hc1557027, hpExp := Block45568.hpExp557027, ht := by decide },
  { original := ⟨45743, by norm_num⟩, p := 557027, hp := Block45568.hp557027, r := 525814, t := 548229, hrt := by decide, hc1 := Block45568.hc1557027, hpExp := Block45568.hpExp557027, ht := by decide },
  { original := ⟨45744, by norm_num⟩, p := 557033, hp := Block45568.hp557033, r := 40880, t := 295722, hrt := by decide, hc1 := Block45568.hc1557033, hpExp := Block45568.hpExp557033, ht := by decide },
  { original := ⟨45745, by norm_num⟩, p := 557041, hp := Block45568.hp557041, r := 81582, t := 295575, hrt := by decide, hc1 := Block45568.hc1557041, hpExp := Block45568.hpExp557041, ht := by decide },
  { original := ⟨45746, by norm_num⟩, p := 557059, hp := Block45568.hp557059, r := 531732, t := 494517, hrt := by decide, hc1 := Block45568.hc1557059, hpExp := Block45568.hpExp557059, ht := by decide },
  { original := ⟨45747, by norm_num⟩, p := 557069, hp := Block45568.hp557069, r := 381471, t := 476934, hrt := by decide, hc1 := Block45568.hc1557069, hpExp := Block45568.hpExp557069, ht := by decide },
  { original := ⟨45748, by norm_num⟩, p := 557087, hp := Block45568.hp557087, r := 350926, t := 428430, hrt := by decide, hc1 := Block45568.hc1557087, hpExp := Block45568.hpExp557087, ht := by decide },
  { original := ⟨45749, by norm_num⟩, p := 557087, hp := Block45568.hp557087, r := 425543, t := 547626, hrt := by decide, hc1 := Block45568.hc1557087, hpExp := Block45568.hpExp557087, ht := by decide },
  { original := ⟨45750, by norm_num⟩, p := 557087, hp := Block45568.hp557087, r := 545928, t := 138118, hrt := by decide, hc1 := Block45568.hc1557087, hpExp := Block45568.hpExp557087, ht := by decide },
  { original := ⟨45751, by norm_num⟩, p := 557093, hp := Block45568.hp557093, r := 365105, t := 395349, hrt := by decide, hc1 := Block45568.hc1557093, hpExp := Block45568.hpExp557093, ht := by decide },
  { original := ⟨45752, by norm_num⟩, p := 557153, hp := Block45568.hp557153, r := 367275, t := 302901, hrt := by decide, hc1 := Block45568.hc1557153, hpExp := Block45568.hpExp557153, ht := by decide },
  { original := ⟨45753, by norm_num⟩, p := 557159, hp := Block45568.hp557159, r := 70662, t := 291505, hrt := by decide, hc1 := Block45568.hc1557159, hpExp := Block45568.hpExp557159, ht := by decide },
  { original := ⟨45754, by norm_num⟩, p := 557159, hp := Block45568.hp557159, r := 124413, t := 154938, hrt := by decide, hc1 := Block45568.hc1557159, hpExp := Block45568.hpExp557159, ht := by decide },
  { original := ⟨45755, by norm_num⟩, p := 557159, hp := Block45568.hp557159, r := 321576, t := 110716, hrt := by decide, hc1 := Block45568.hc1557159, hpExp := Block45568.hpExp557159, ht := by decide },
  { original := ⟨45756, by norm_num⟩, p := 557197, hp := Block45568.hp557197, r := 139409, t := 396492, hrt := by decide, hc1 := Block45568.hc1557197, hpExp := Block45568.hpExp557197, ht := by decide },
  { original := ⟨45757, by norm_num⟩, p := 557197, hp := Block45568.hp557197, r := 363778, t := 417289, hrt := by decide, hc1 := Block45568.hc1557197, hpExp := Block45568.hpExp557197, ht := by decide },
  { original := ⟨45758, by norm_num⟩, p := 557197, hp := Block45568.hp557197, r := 388013, t := 300613, hrt := by decide, hc1 := Block45568.hc1557197, hpExp := Block45568.hpExp557197, ht := by decide },
  { original := ⟨45759, by norm_num⟩, p := 557201, hp := Block45568.hp557201, r := 299680, t := 457264, hrt := by decide, hc1 := Block45568.hc1557201, hpExp := Block45568.hpExp557201, ht := by decide },
  { original := ⟨45760, by norm_num⟩, p := 557261, hp := Block45568.hp557261, r := 316994, t := 384025, hrt := by decide, hc1 := Block45568.hc1557261, hpExp := Block45568.hpExp557261, ht := by decide },
  { original := ⟨45761, by norm_num⟩, p := 557269, hp := Block45568.hp557269, r := 46949, t := 106393, hrt := by decide, hc1 := Block45568.hc1557269, hpExp := Block45568.hpExp557269, ht := by decide },
  { original := ⟨45762, by norm_num⟩, p := 557273, hp := Block45568.hp557273, r := 546630, t := 201619, hrt := by decide, hc1 := Block45568.hc1557273, hpExp := Block45568.hpExp557273, ht := by decide },
  { original := ⟨45763, by norm_num⟩, p := 557281, hp := Block45568.hp557281, r := 77812, t := 522436, hrt := by decide, hc1 := Block45568.hc1557281, hpExp := Block45568.hpExp557281, ht := by decide },
  { original := ⟨45764, by norm_num⟩, p := 557303, hp := Block45568.hp557303, r := 66372, t := 47182, hrt := by decide, hc1 := Block45568.hc1557303, hpExp := Block45568.hpExp557303, ht := by decide },
  { original := ⟨45765, by norm_num⟩, p := 557309, hp := Block45568.hp557309, r := 233802, t := 365232, hrt := by decide, hc1 := Block45568.hc1557309, hpExp := Block45568.hpExp557309, ht := by decide },
  { original := ⟨45766, by norm_num⟩, p := 557309, hp := Block45568.hp557309, r := 235640, t := 507997, hrt := by decide, hc1 := Block45568.hc1557309, hpExp := Block45568.hpExp557309, ht := by decide },
  { original := ⟨45767, by norm_num⟩, p := 557309, hp := Block45568.hp557309, r := 306967, t := 241389, hrt := by decide, hc1 := Block45568.hc1557309, hpExp := Block45568.hpExp557309, ht := by decide },
  { original := ⟨45768, by norm_num⟩, p := 557321, hp := Block45568.hp557321, r := 399679, t := 118691, hrt := by decide, hc1 := Block45568.hc1557321, hpExp := Block45568.hpExp557321, ht := by decide },
  { original := ⟨45769, by norm_num⟩, p := 557339, hp := Block45568.hp557339, r := 60191, t := 230762, hrt := by decide, hc1 := Block45568.hc1557339, hpExp := Block45568.hpExp557339, ht := by decide },
  { original := ⟨45770, by norm_num⟩, p := 557371, hp := Block45568.hp557371, r := 264509, t := 118950, hrt := by decide, hc1 := Block45568.hc1557371, hpExp := Block45568.hpExp557371, ht := by decide },
  { original := ⟨45771, by norm_num⟩, p := 557371, hp := Block45568.hp557371, r := 360323, t := 410764, hrt := by decide, hc1 := Block45568.hc1557371, hpExp := Block45568.hpExp557371, ht := by decide },
  { original := ⟨45772, by norm_num⟩, p := 557371, hp := Block45568.hp557371, r := 489029, t := 27657, hrt := by decide, hc1 := Block45568.hc1557371, hpExp := Block45568.hpExp557371, ht := by decide },
  { original := ⟨45773, by norm_num⟩, p := 557377, hp := Block45568.hp557377, r := 53927, t := 298255, hrt := by decide, hc1 := Block45568.hc1557377, hpExp := Block45568.hpExp557377, ht := by decide },
  { original := ⟨45774, by norm_num⟩, p := 557377, hp := Block45568.hp557377, r := 166140, t := 11886, hrt := by decide, hc1 := Block45568.hc1557377, hpExp := Block45568.hpExp557377, ht := by decide },
  { original := ⟨45775, by norm_num⟩, p := 557377, hp := Block45568.hp557377, r := 512994, t := 247236, hrt := by decide, hc1 := Block45568.hc1557377, hpExp := Block45568.hpExp557377, ht := by decide },
  { original := ⟨45776, by norm_num⟩, p := 557423, hp := Block45568.hp557423, r := 462407, t := 259084, hrt := by decide, hc1 := Block45568.hc1557423, hpExp := Block45568.hpExp557423, ht := by decide },
  { original := ⟨45777, by norm_num⟩, p := 557461, hp := Block45568.hp557461, r := 147458, t := 315218, hrt := by decide, hc1 := Block45568.hc1557461, hpExp := Block45568.hpExp557461, ht := by decide },
  { original := ⟨45778, by norm_num⟩, p := 557483, hp := Block45568.hp557483, r := 287604, t := 63457, hrt := by decide, hc1 := Block45568.hc1557483, hpExp := Block45568.hpExp557483, ht := by decide },
  { original := ⟨45779, by norm_num⟩, p := 557483, hp := Block45568.hp557483, r := 334816, t := 497304, hrt := by decide, hc1 := Block45568.hc1557483, hpExp := Block45568.hpExp557483, ht := by decide },
  { original := ⟨45780, by norm_num⟩, p := 557483, hp := Block45568.hp557483, r := 515184, t := 554205, hrt := by decide, hc1 := Block45568.hc1557483, hpExp := Block45568.hpExp557483, ht := by decide },
  { original := ⟨45781, by norm_num⟩, p := 557489, hp := Block45568.hp557489, r := 112393, t := 429907, hrt := by decide, hc1 := Block45568.hc1557489, hpExp := Block45568.hpExp557489, ht := by decide },
  { original := ⟨45782, by norm_num⟩, p := 557519, hp := Block45568.hp557519, r := 115666, t := 518756, hrt := by decide, hc1 := Block45568.hc1557519, hpExp := Block45568.hpExp557519, ht := by decide },
  { original := ⟨45783, by norm_num⟩, p := 557519, hp := Block45568.hp557519, r := 229283, t := 545795, hrt := by decide, hc1 := Block45568.hc1557519, hpExp := Block45568.hpExp557519, ht := by decide },
  { original := ⟨45784, by norm_num⟩, p := 557519, hp := Block45568.hp557519, r := 321574, t := 50487, hrt := by decide, hc1 := Block45568.hc1557519, hpExp := Block45568.hpExp557519, ht := by decide },
  { original := ⟨45785, by norm_num⟩, p := 557533, hp := Block45568.hp557533, r := 442275, t := 53230, hrt := by decide, hc1 := Block45568.hc1557533, hpExp := Block45568.hpExp557533, ht := by decide },
  { original := ⟨45786, by norm_num⟩, p := 557537, hp := Block45568.hp557537, r := 242119, t := 204848, hrt := by decide, hc1 := Block45568.hc1557537, hpExp := Block45568.hpExp557537, ht := by decide },
  { original := ⟨45787, by norm_num⟩, p := 557537, hp := Block45568.hp557537, r := 243305, t := 234435, hrt := by decide, hc1 := Block45568.hc1557537, hpExp := Block45568.hpExp557537, ht := by decide },
  { original := ⟨45788, by norm_num⟩, p := 557537, hp := Block45568.hp557537, r := 489499, t := 118254, hrt := by decide, hc1 := Block45568.hc1557537, hpExp := Block45568.hpExp557537, ht := by decide },
  { original := ⟨45789, by norm_num⟩, p := 557551, hp := Block45568.hp557551, r := 365802, t := 540404, hrt := by decide, hc1 := Block45568.hc1557551, hpExp := Block45568.hpExp557551, ht := by decide },
  { original := ⟨45790, by norm_num⟩, p := 557573, hp := Block45568.hp557573, r := 466082, t := 403741, hrt := by decide, hc1 := Block45568.hc1557573, hpExp := Block45568.hpExp557573, ht := by decide },
  { original := ⟨45791, by norm_num⟩, p := 557591, hp := Block45568.hp557591, r := 425701, t := 297533, hrt := by decide, hc1 := Block45568.hc1557591, hpExp := Block45568.hpExp557591, ht := by decide },
  { original := ⟨45792, by norm_num⟩, p := 557633, hp := Block45568.hp557633, r := 320709, t := 390528, hrt := by decide, hc1 := Block45568.hc1557633, hpExp := Block45568.hpExp557633, ht := by decide },
  { original := ⟨45793, by norm_num⟩, p := 557639, hp := Block45568.hp557639, r := 310827, t := 41775, hrt := by decide, hc1 := Block45568.hc1557639, hpExp := Block45568.hpExp557639, ht := by decide },
  { original := ⟨45794, by norm_num⟩, p := 557671, hp := Block45568.hp557671, r := 476325, t := 403793, hrt := by decide, hc1 := Block45568.hc1557671, hpExp := Block45568.hpExp557671, ht := by decide },
  { original := ⟨45795, by norm_num⟩, p := 557693, hp := Block45568.hp557693, r := 382767, t := 386809, hrt := by decide, hc1 := Block45568.hc1557693, hpExp := Block45568.hpExp557693, ht := by decide },
  { original := ⟨45796, by norm_num⟩, p := 557729, hp := Block45568.hp557729, r := 124683, t := 221817, hrt := by decide, hc1 := Block45568.hc1557729, hpExp := Block45568.hpExp557729, ht := by decide },
  { original := ⟨45797, by norm_num⟩, p := 557729, hp := Block45568.hp557729, r := 213685, t := 50505, hrt := by decide, hc1 := Block45568.hc1557729, hpExp := Block45568.hpExp557729, ht := by decide },
  { original := ⟨45798, by norm_num⟩, p := 557729, hp := Block45568.hp557729, r := 416467, t := 285407, hrt := by decide, hc1 := Block45568.hc1557729, hpExp := Block45568.hpExp557729, ht := by decide },
  { original := ⟨45799, by norm_num⟩, p := 557741, hp := Block45568.hp557741, r := 407288, t := 22909, hrt := by decide, hc1 := Block45568.hc1557741, hpExp := Block45568.hpExp557741, ht := by decide },
  { original := ⟨45800, by norm_num⟩, p := 557743, hp := Block45568.hp557743, r := 406459, t := 547658, hrt := by decide, hc1 := Block45568.hc1557743, hpExp := Block45568.hpExp557743, ht := by decide },
  { original := ⟨45801, by norm_num⟩, p := 557747, hp := Block45568.hp557747, r := 103348, t := 314579, hrt := by decide, hc1 := Block45568.hc1557747, hpExp := Block45568.hpExp557747, ht := by decide },
  { original := ⟨45802, by norm_num⟩, p := 557759, hp := Block45568.hp557759, r := 34294, t := 525503, hrt := by decide, hc1 := Block45568.hc1557759, hpExp := Block45568.hpExp557759, ht := by decide },
  { original := ⟨45803, by norm_num⟩, p := 557779, hp := Block45568.hp557779, r := 382915, t := 351992, hrt := by decide, hc1 := Block45568.hc1557779, hpExp := Block45568.hpExp557779, ht := by decide },
  { original := ⟨45804, by norm_num⟩, p := 557801, hp := Block45568.hp557801, r := 487350, t := 142987, hrt := by decide, hc1 := Block45568.hc1557801, hpExp := Block45568.hpExp557801, ht := by decide },
  { original := ⟨45805, by norm_num⟩, p := 557803, hp := Block45568.hp557803, r := 34910, t := 433302, hrt := by decide, hc1 := Block45568.hc1557803, hpExp := Block45568.hpExp557803, ht := by decide },
  { original := ⟨45806, by norm_num⟩, p := 557831, hp := Block45568.hp557831, r := 557743, t := 336780, hrt := by decide, hc1 := Block45568.hc1557831, hpExp := Block45568.hpExp557831, ht := by decide },
  { original := ⟨45807, by norm_num⟩, p := 557857, hp := Block45568.hp557857, r := 533982, t := 147730, hrt := by decide, hc1 := Block45568.hc1557857, hpExp := Block45568.hpExp557857, ht := by decide },
  { original := ⟨45808, by norm_num⟩, p := 557861, hp := Block45568.hp557861, r := 373397, t := 438531, hrt := by decide, hc1 := Block45568.hc1557861, hpExp := Block45568.hpExp557861, ht := by decide },
  { original := ⟨45809, by norm_num⟩, p := 557861, hp := Block45568.hp557861, r := 413292, t := 3676, hrt := by decide, hc1 := Block45568.hc1557861, hpExp := Block45568.hpExp557861, ht := by decide },
  { original := ⟨45810, by norm_num⟩, p := 557861, hp := Block45568.hp557861, r := 515353, t := 115654, hrt := by decide, hc1 := Block45568.hc1557861, hpExp := Block45568.hpExp557861, ht := by decide },
  { original := ⟨45811, by norm_num⟩, p := 557863, hp := Block45568.hp557863, r := 230566, t := 369938, hrt := by decide, hc1 := Block45568.hc1557863, hpExp := Block45568.hpExp557863, ht := by decide },
  { original := ⟨45812, by norm_num⟩, p := 557899, hp := Block45568.hp557899, r := 182682, t := 358946, hrt := by decide, hc1 := Block45568.hc1557899, hpExp := Block45568.hpExp557899, ht := by decide },
  { original := ⟨45813, by norm_num⟩, p := 557927, hp := Block45568.hp557927, r := 170638, t := 527492, hrt := by decide, hc1 := Block45568.hc1557927, hpExp := Block45568.hpExp557927, ht := by decide },
  { original := ⟨45814, by norm_num⟩, p := 557981, hp := Block45568.hp557981, r := 128262, t := 458450, hrt := by decide, hc1 := Block45568.hc1557981, hpExp := Block45568.hpExp557981, ht := by decide },
  { original := ⟨45815, by norm_num⟩, p := 558007, hp := Block45568.hp558007, r := 410957, t := 506303, hrt := by decide, hc1 := Block45568.hc1558007, hpExp := Block45568.hpExp558007, ht := by decide },
  { original := ⟨45816, by norm_num⟩, p := 558017, hp := Block45568.hp558017, r := 346955, t := 324741, hrt := by decide, hc1 := Block45568.hc1558017, hpExp := Block45568.hpExp558017, ht := by decide },
  { original := ⟨45817, by norm_num⟩, p := 558067, hp := Block45568.hp558067, r := 57574, t := 442565, hrt := by decide, hc1 := Block45568.hc1558067, hpExp := Block45568.hpExp558067, ht := by decide },
  { original := ⟨45818, by norm_num⟩, p := 558083, hp := Block45568.hp558083, r := 114956, t := 198849, hrt := by decide, hc1 := Block45568.hc1558083, hpExp := Block45568.hpExp558083, ht := by decide },
  { original := ⟨45819, by norm_num⟩, p := 558091, hp := Block45568.hp558091, r := 119591, t := 226589, hrt := by decide, hc1 := Block45568.hc1558091, hpExp := Block45568.hpExp558091, ht := by decide },
  { original := ⟨45820, by norm_num⟩, p := 558113, hp := Block45568.hp558113, r := 184189, t := 231891, hrt := by decide, hc1 := Block45568.hc1558113, hpExp := Block45568.hpExp558113, ht := by decide },
  { original := ⟨45821, by norm_num⟩, p := 558121, hp := Block45568.hp558121, r := 367448, t := 370557, hrt := by decide, hc1 := Block45568.hc1558121, hpExp := Block45568.hpExp558121, ht := by decide },
  { original := ⟨45822, by norm_num⟩, p := 558167, hp := Block45568.hp558167, r := 520492, t := 405566, hrt := by decide, hc1 := Block45568.hc1558167, hpExp := Block45568.hpExp558167, ht := by decide },
  { original := ⟨45823, by norm_num⟩, p := 558179, hp := Block45568.hp558179, r := 86682, t := 62661, hrt := by decide, hc1 := Block45568.hc1558179, hpExp := Block45568.hpExp558179, ht := by decide },
  { original := ⟨45824, by norm_num⟩, p := 558179, hp := Block45568.hp558179, r := 259720, t := 386759, hrt := by decide, hc1 := Block45568.hc1558179, hpExp := Block45568.hpExp558179, ht := by decide },
  { original := ⟨45825, by norm_num⟩, p := 558179, hp := Block45568.hp558179, r := 535027, t := 108759, hrt := by decide, hc1 := Block45568.hc1558179, hpExp := Block45568.hpExp558179, ht := by decide },
  { original := ⟨45826, by norm_num⟩, p := 558197, hp := Block45568.hp558197, r := 24666, t := 382918, hrt := by decide, hc1 := Block45568.hc1558197, hpExp := Block45568.hpExp558197, ht := by decide },
  { original := ⟨45827, by norm_num⟩, p := 558197, hp := Block45568.hp558197, r := 98517, t := 103738, hrt := by decide, hc1 := Block45568.hc1558197, hpExp := Block45568.hpExp558197, ht := by decide },
  { original := ⟨45828, by norm_num⟩, p := 558197, hp := Block45568.hp558197, r := 381052, t := 71541, hrt := by decide, hc1 := Block45568.hc1558197, hpExp := Block45568.hpExp558197, ht := by decide },
  { original := ⟨45829, by norm_num⟩, p := 558203, hp := Block45568.hp558203, r := 493266, t := 537417, hrt := by decide, hc1 := Block45568.hc1558203, hpExp := Block45568.hpExp558203, ht := by decide },
  { original := ⟨45830, by norm_num⟩, p := 558223, hp := Block45568.hp558223, r := 212734, t := 363775, hrt := by decide, hc1 := Block45568.hc1558223, hpExp := Block45568.hpExp558223, ht := by decide },
  { original := ⟨45831, by norm_num⟩, p := 558251, hp := Block45568.hp558251, r := 554590, t := 284532, hrt := by decide, hc1 := Block45568.hc1558251, hpExp := Block45568.hpExp558251, ht := by decide },
  { original := ⟨45832, by norm_num⟩, p := 558287, hp := Block45568.hp558287, r := 139575, t := 369008, hrt := by decide, hc1 := Block45568.hc1558287, hpExp := Block45568.hpExp558287, ht := by decide },
  { original := ⟨45833, by norm_num⟩, p := 558401, hp := Block45568.hp558401, r := 534003, t := 99846, hrt := by decide, hc1 := Block45568.hc1558401, hpExp := Block45568.hpExp558401, ht := by decide },
  { original := ⟨45834, by norm_num⟩, p := 558421, hp := Block45568.hp558421, r := 140918, t := 296101, hrt := by decide, hc1 := Block45568.hc1558421, hpExp := Block45568.hpExp558421, ht := by decide },
  { original := ⟨45835, by norm_num⟩, p := 558457, hp := Block45568.hp558457, r := 367264, t := 17790, hrt := by decide, hc1 := Block45568.hc1558457, hpExp := Block45568.hpExp558457, ht := by decide },
  { original := ⟨45836, by norm_num⟩, p := 558457, hp := Block45568.hp558457, r := 373311, t := 254936, hrt := by decide, hc1 := Block45568.hc1558457, hpExp := Block45568.hpExp558457, ht := by decide },
  { original := ⟨45837, by norm_num⟩, p := 558457, hp := Block45568.hp558457, r := 499667, t := 285731, hrt := by decide, hc1 := Block45568.hc1558457, hpExp := Block45568.hpExp558457, ht := by decide },
  { original := ⟨45838, by norm_num⟩, p := 558469, hp := Block45568.hp558469, r := 389136, t := 194060, hrt := by decide, hc1 := Block45568.hc1558469, hpExp := Block45568.hpExp558469, ht := by decide },
  { original := ⟨45839, by norm_num⟩, p := 558473, hp := Block45568.hp558473, r := 121701, t := 411322, hrt := by decide, hc1 := Block45568.hc1558473, hpExp := Block45568.hpExp558473, ht := by decide },
  { original := ⟨45840, by norm_num⟩, p := 558473, hp := Block45568.hp558473, r := 326843, t := 438129, hrt := by decide, hc1 := Block45568.hc1558473, hpExp := Block45568.hpExp558473, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime45568 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert45568 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert45568_original : CertSeq 45568 cert45568 := by intro i; fin_cases i <;> rfl

theorem cert45568_rawRoot (i : Fin 256) : rawEval (cert45568 i).p (cert45568 i).r = 0 := by
  exact cert_rawRoot (cert45568 i)

@[simp] theorem prime45568_absNorm (i : Fin 256) :
    (prime45568 i).asIdeal.absNorm = (cert45568 i).p := by
  simp [prime45568]

@[simp] theorem prime45568_inertiaDeg (i : Fin 256) :
    (prime45568 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime45568]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert45568_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert45568_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime45568_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime45568_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
