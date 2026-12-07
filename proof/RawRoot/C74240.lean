import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block74240
theorem hp941771 : Nat.Prime 941771 := by norm_num
theorem hc1941771 : (K28Cubic.c1 : ZMod 941771) ≠ 0 := by decide
theorem hpExp941771 : ¬ 941771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941791 : Nat.Prime 941791 := by norm_num
theorem hc1941791 : (K28Cubic.c1 : ZMod 941791) ≠ 0 := by decide
theorem hpExp941791 : ¬ 941791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941813 : Nat.Prime 941813 := by norm_num
theorem hc1941813 : (K28Cubic.c1 : ZMod 941813) ≠ 0 := by decide
theorem hpExp941813 : ¬ 941813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941839 : Nat.Prime 941839 := by norm_num
theorem hc1941839 : (K28Cubic.c1 : ZMod 941839) ≠ 0 := by decide
theorem hpExp941839 : ¬ 941839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941861 : Nat.Prime 941861 := by norm_num
theorem hc1941861 : (K28Cubic.c1 : ZMod 941861) ≠ 0 := by decide
theorem hpExp941861 : ¬ 941861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941903 : Nat.Prime 941903 := by norm_num
theorem hc1941903 : (K28Cubic.c1 : ZMod 941903) ≠ 0 := by decide
theorem hpExp941903 : ¬ 941903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941911 : Nat.Prime 941911 := by norm_num
theorem hc1941911 : (K28Cubic.c1 : ZMod 941911) ≠ 0 := by decide
theorem hpExp941911 : ¬ 941911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941933 : Nat.Prime 941933 := by norm_num
theorem hc1941933 : (K28Cubic.c1 : ZMod 941933) ≠ 0 := by decide
theorem hpExp941933 : ¬ 941933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941971 : Nat.Prime 941971 := by norm_num
theorem hc1941971 : (K28Cubic.c1 : ZMod 941971) ≠ 0 := by decide
theorem hpExp941971 : ¬ 941971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp941981 : Nat.Prime 941981 := by norm_num
theorem hc1941981 : (K28Cubic.c1 : ZMod 941981) ≠ 0 := by decide
theorem hpExp941981 : ¬ 941981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 941981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942017 : Nat.Prime 942017 := by norm_num
theorem hc1942017 : (K28Cubic.c1 : ZMod 942017) ≠ 0 := by decide
theorem hpExp942017 : ¬ 942017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942031 : Nat.Prime 942031 := by norm_num
theorem hc1942031 : (K28Cubic.c1 : ZMod 942031) ≠ 0 := by decide
theorem hpExp942031 : ¬ 942031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942037 : Nat.Prime 942037 := by norm_num
theorem hc1942037 : (K28Cubic.c1 : ZMod 942037) ≠ 0 := by decide
theorem hpExp942037 : ¬ 942037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942043 : Nat.Prime 942043 := by norm_num
theorem hc1942043 : (K28Cubic.c1 : ZMod 942043) ≠ 0 := by decide
theorem hpExp942043 : ¬ 942043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942049 : Nat.Prime 942049 := by norm_num
theorem hc1942049 : (K28Cubic.c1 : ZMod 942049) ≠ 0 := by decide
theorem hpExp942049 : ¬ 942049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942061 : Nat.Prime 942061 := by norm_num
theorem hc1942061 : (K28Cubic.c1 : ZMod 942061) ≠ 0 := by decide
theorem hpExp942061 : ¬ 942061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942079 : Nat.Prime 942079 := by norm_num
theorem hc1942079 : (K28Cubic.c1 : ZMod 942079) ≠ 0 := by decide
theorem hpExp942079 : ¬ 942079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942101 : Nat.Prime 942101 := by norm_num
theorem hc1942101 : (K28Cubic.c1 : ZMod 942101) ≠ 0 := by decide
theorem hpExp942101 : ¬ 942101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942143 : Nat.Prime 942143 := by norm_num
theorem hc1942143 : (K28Cubic.c1 : ZMod 942143) ≠ 0 := by decide
theorem hpExp942143 : ¬ 942143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942169 : Nat.Prime 942169 := by norm_num
theorem hc1942169 : (K28Cubic.c1 : ZMod 942169) ≠ 0 := by decide
theorem hpExp942169 : ¬ 942169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942187 : Nat.Prime 942187 := by norm_num
theorem hc1942187 : (K28Cubic.c1 : ZMod 942187) ≠ 0 := by decide
theorem hpExp942187 : ¬ 942187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942199 : Nat.Prime 942199 := by norm_num
theorem hc1942199 : (K28Cubic.c1 : ZMod 942199) ≠ 0 := by decide
theorem hpExp942199 : ¬ 942199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942217 : Nat.Prime 942217 := by norm_num
theorem hc1942217 : (K28Cubic.c1 : ZMod 942217) ≠ 0 := by decide
theorem hpExp942217 : ¬ 942217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942247 : Nat.Prime 942247 := by norm_num
theorem hc1942247 : (K28Cubic.c1 : ZMod 942247) ≠ 0 := by decide
theorem hpExp942247 : ¬ 942247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942257 : Nat.Prime 942257 := by norm_num
theorem hc1942257 : (K28Cubic.c1 : ZMod 942257) ≠ 0 := by decide
theorem hpExp942257 : ¬ 942257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942301 : Nat.Prime 942301 := by norm_num
theorem hc1942301 : (K28Cubic.c1 : ZMod 942301) ≠ 0 := by decide
theorem hpExp942301 : ¬ 942301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942311 : Nat.Prime 942311 := by norm_num
theorem hc1942311 : (K28Cubic.c1 : ZMod 942311) ≠ 0 := by decide
theorem hpExp942311 : ¬ 942311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942313 : Nat.Prime 942313 := by norm_num
theorem hc1942313 : (K28Cubic.c1 : ZMod 942313) ≠ 0 := by decide
theorem hpExp942313 : ¬ 942313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942317 : Nat.Prime 942317 := by norm_num
theorem hc1942317 : (K28Cubic.c1 : ZMod 942317) ≠ 0 := by decide
theorem hpExp942317 : ¬ 942317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942367 : Nat.Prime 942367 := by norm_num
theorem hc1942367 : (K28Cubic.c1 : ZMod 942367) ≠ 0 := by decide
theorem hpExp942367 : ¬ 942367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942371 : Nat.Prime 942371 := by norm_num
theorem hc1942371 : (K28Cubic.c1 : ZMod 942371) ≠ 0 := by decide
theorem hpExp942371 : ¬ 942371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942401 : Nat.Prime 942401 := by norm_num
theorem hc1942401 : (K28Cubic.c1 : ZMod 942401) ≠ 0 := by decide
theorem hpExp942401 : ¬ 942401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942433 : Nat.Prime 942433 := by norm_num
theorem hc1942433 : (K28Cubic.c1 : ZMod 942433) ≠ 0 := by decide
theorem hpExp942433 : ¬ 942433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942437 : Nat.Prime 942437 := by norm_num
theorem hc1942437 : (K28Cubic.c1 : ZMod 942437) ≠ 0 := by decide
theorem hpExp942437 : ¬ 942437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942439 : Nat.Prime 942439 := by norm_num
theorem hc1942439 : (K28Cubic.c1 : ZMod 942439) ≠ 0 := by decide
theorem hpExp942439 : ¬ 942439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942479 : Nat.Prime 942479 := by norm_num
theorem hc1942479 : (K28Cubic.c1 : ZMod 942479) ≠ 0 := by decide
theorem hpExp942479 : ¬ 942479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942509 : Nat.Prime 942509 := by norm_num
theorem hc1942509 : (K28Cubic.c1 : ZMod 942509) ≠ 0 := by decide
theorem hpExp942509 : ¬ 942509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942527 : Nat.Prime 942527 := by norm_num
theorem hc1942527 : (K28Cubic.c1 : ZMod 942527) ≠ 0 := by decide
theorem hpExp942527 : ¬ 942527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942577 : Nat.Prime 942577 := by norm_num
theorem hc1942577 : (K28Cubic.c1 : ZMod 942577) ≠ 0 := by decide
theorem hpExp942577 : ¬ 942577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942607 : Nat.Prime 942607 := by norm_num
theorem hc1942607 : (K28Cubic.c1 : ZMod 942607) ≠ 0 := by decide
theorem hpExp942607 : ¬ 942607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942661 : Nat.Prime 942661 := by norm_num
theorem hc1942661 : (K28Cubic.c1 : ZMod 942661) ≠ 0 := by decide
theorem hpExp942661 : ¬ 942661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942691 : Nat.Prime 942691 := by norm_num
theorem hc1942691 : (K28Cubic.c1 : ZMod 942691) ≠ 0 := by decide
theorem hpExp942691 : ¬ 942691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942709 : Nat.Prime 942709 := by norm_num
theorem hc1942709 : (K28Cubic.c1 : ZMod 942709) ≠ 0 := by decide
theorem hpExp942709 : ¬ 942709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942719 : Nat.Prime 942719 := by norm_num
theorem hc1942719 : (K28Cubic.c1 : ZMod 942719) ≠ 0 := by decide
theorem hpExp942719 : ¬ 942719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942727 : Nat.Prime 942727 := by norm_num
theorem hc1942727 : (K28Cubic.c1 : ZMod 942727) ≠ 0 := by decide
theorem hpExp942727 : ¬ 942727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942749 : Nat.Prime 942749 := by norm_num
theorem hc1942749 : (K28Cubic.c1 : ZMod 942749) ≠ 0 := by decide
theorem hpExp942749 : ¬ 942749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942763 : Nat.Prime 942763 := by norm_num
theorem hc1942763 : (K28Cubic.c1 : ZMod 942763) ≠ 0 := by decide
theorem hpExp942763 : ¬ 942763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942779 : Nat.Prime 942779 := by norm_num
theorem hc1942779 : (K28Cubic.c1 : ZMod 942779) ≠ 0 := by decide
theorem hpExp942779 : ¬ 942779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942787 : Nat.Prime 942787 := by norm_num
theorem hc1942787 : (K28Cubic.c1 : ZMod 942787) ≠ 0 := by decide
theorem hpExp942787 : ¬ 942787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942847 : Nat.Prime 942847 := by norm_num
theorem hc1942847 : (K28Cubic.c1 : ZMod 942847) ≠ 0 := by decide
theorem hpExp942847 : ¬ 942847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942857 : Nat.Prime 942857 := by norm_num
theorem hc1942857 : (K28Cubic.c1 : ZMod 942857) ≠ 0 := by decide
theorem hpExp942857 : ¬ 942857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942859 : Nat.Prime 942859 := by norm_num
theorem hc1942859 : (K28Cubic.c1 : ZMod 942859) ≠ 0 := by decide
theorem hpExp942859 : ¬ 942859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942899 : Nat.Prime 942899 := by norm_num
theorem hc1942899 : (K28Cubic.c1 : ZMod 942899) ≠ 0 := by decide
theorem hpExp942899 : ¬ 942899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942901 : Nat.Prime 942901 := by norm_num
theorem hc1942901 : (K28Cubic.c1 : ZMod 942901) ≠ 0 := by decide
theorem hpExp942901 : ¬ 942901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942943 : Nat.Prime 942943 := by norm_num
theorem hc1942943 : (K28Cubic.c1 : ZMod 942943) ≠ 0 := by decide
theorem hpExp942943 : ¬ 942943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp942983 : Nat.Prime 942983 := by norm_num
theorem hc1942983 : (K28Cubic.c1 : ZMod 942983) ≠ 0 := by decide
theorem hpExp942983 : ¬ 942983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 942983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943003 : Nat.Prime 943003 := by norm_num
theorem hc1943003 : (K28Cubic.c1 : ZMod 943003) ≠ 0 := by decide
theorem hpExp943003 : ¬ 943003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943009 : Nat.Prime 943009 := by norm_num
theorem hc1943009 : (K28Cubic.c1 : ZMod 943009) ≠ 0 := by decide
theorem hpExp943009 : ¬ 943009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943013 : Nat.Prime 943013 := by norm_num
theorem hc1943013 : (K28Cubic.c1 : ZMod 943013) ≠ 0 := by decide
theorem hpExp943013 : ¬ 943013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943031 : Nat.Prime 943031 := by norm_num
theorem hc1943031 : (K28Cubic.c1 : ZMod 943031) ≠ 0 := by decide
theorem hpExp943031 : ¬ 943031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943073 : Nat.Prime 943073 := by norm_num
theorem hc1943073 : (K28Cubic.c1 : ZMod 943073) ≠ 0 := by decide
theorem hpExp943073 : ¬ 943073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943079 : Nat.Prime 943079 := by norm_num
theorem hc1943079 : (K28Cubic.c1 : ZMod 943079) ≠ 0 := by decide
theorem hpExp943079 : ¬ 943079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943091 : Nat.Prime 943091 := by norm_num
theorem hc1943091 : (K28Cubic.c1 : ZMod 943091) ≠ 0 := by decide
theorem hpExp943091 : ¬ 943091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943097 : Nat.Prime 943097 := by norm_num
theorem hc1943097 : (K28Cubic.c1 : ZMod 943097) ≠ 0 := by decide
theorem hpExp943097 : ¬ 943097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943139 : Nat.Prime 943139 := by norm_num
theorem hc1943139 : (K28Cubic.c1 : ZMod 943139) ≠ 0 := by decide
theorem hpExp943139 : ¬ 943139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943183 : Nat.Prime 943183 := by norm_num
theorem hc1943183 : (K28Cubic.c1 : ZMod 943183) ≠ 0 := by decide
theorem hpExp943183 : ¬ 943183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943213 : Nat.Prime 943213 := by norm_num
theorem hc1943213 : (K28Cubic.c1 : ZMod 943213) ≠ 0 := by decide
theorem hpExp943213 : ¬ 943213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943219 : Nat.Prime 943219 := by norm_num
theorem hc1943219 : (K28Cubic.c1 : ZMod 943219) ≠ 0 := by decide
theorem hpExp943219 : ¬ 943219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943231 : Nat.Prime 943231 := by norm_num
theorem hc1943231 : (K28Cubic.c1 : ZMod 943231) ≠ 0 := by decide
theorem hpExp943231 : ¬ 943231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943249 : Nat.Prime 943249 := by norm_num
theorem hc1943249 : (K28Cubic.c1 : ZMod 943249) ≠ 0 := by decide
theorem hpExp943249 : ¬ 943249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943273 : Nat.Prime 943273 := by norm_num
theorem hc1943273 : (K28Cubic.c1 : ZMod 943273) ≠ 0 := by decide
theorem hpExp943273 : ¬ 943273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943289 : Nat.Prime 943289 := by norm_num
theorem hc1943289 : (K28Cubic.c1 : ZMod 943289) ≠ 0 := by decide
theorem hpExp943289 : ¬ 943289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943303 : Nat.Prime 943303 := by norm_num
theorem hc1943303 : (K28Cubic.c1 : ZMod 943303) ≠ 0 := by decide
theorem hpExp943303 : ¬ 943303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943307 : Nat.Prime 943307 := by norm_num
theorem hc1943307 : (K28Cubic.c1 : ZMod 943307) ≠ 0 := by decide
theorem hpExp943307 : ¬ 943307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943321 : Nat.Prime 943321 := by norm_num
theorem hc1943321 : (K28Cubic.c1 : ZMod 943321) ≠ 0 := by decide
theorem hpExp943321 : ¬ 943321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943343 : Nat.Prime 943343 := by norm_num
theorem hc1943343 : (K28Cubic.c1 : ZMod 943343) ≠ 0 := by decide
theorem hpExp943343 : ¬ 943343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943363 : Nat.Prime 943363 := by norm_num
theorem hc1943363 : (K28Cubic.c1 : ZMod 943363) ≠ 0 := by decide
theorem hpExp943363 : ¬ 943363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943367 : Nat.Prime 943367 := by norm_num
theorem hc1943367 : (K28Cubic.c1 : ZMod 943367) ≠ 0 := by decide
theorem hpExp943367 : ¬ 943367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943373 : Nat.Prime 943373 := by norm_num
theorem hc1943373 : (K28Cubic.c1 : ZMod 943373) ≠ 0 := by decide
theorem hpExp943373 : ¬ 943373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943387 : Nat.Prime 943387 := by norm_num
theorem hc1943387 : (K28Cubic.c1 : ZMod 943387) ≠ 0 := by decide
theorem hpExp943387 : ¬ 943387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943403 : Nat.Prime 943403 := by norm_num
theorem hc1943403 : (K28Cubic.c1 : ZMod 943403) ≠ 0 := by decide
theorem hpExp943403 : ¬ 943403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943409 : Nat.Prime 943409 := by norm_num
theorem hc1943409 : (K28Cubic.c1 : ZMod 943409) ≠ 0 := by decide
theorem hpExp943409 : ¬ 943409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943429 : Nat.Prime 943429 := by norm_num
theorem hc1943429 : (K28Cubic.c1 : ZMod 943429) ≠ 0 := by decide
theorem hpExp943429 : ¬ 943429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943477 : Nat.Prime 943477 := by norm_num
theorem hc1943477 : (K28Cubic.c1 : ZMod 943477) ≠ 0 := by decide
theorem hpExp943477 : ¬ 943477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943543 : Nat.Prime 943543 := by norm_num
theorem hc1943543 : (K28Cubic.c1 : ZMod 943543) ≠ 0 := by decide
theorem hpExp943543 : ¬ 943543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943571 : Nat.Prime 943571 := by norm_num
theorem hc1943571 : (K28Cubic.c1 : ZMod 943571) ≠ 0 := by decide
theorem hpExp943571 : ¬ 943571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943589 : Nat.Prime 943589 := by norm_num
theorem hc1943589 : (K28Cubic.c1 : ZMod 943589) ≠ 0 := by decide
theorem hpExp943589 : ¬ 943589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943601 : Nat.Prime 943601 := by norm_num
theorem hc1943601 : (K28Cubic.c1 : ZMod 943601) ≠ 0 := by decide
theorem hpExp943601 : ¬ 943601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943603 : Nat.Prime 943603 := by norm_num
theorem hc1943603 : (K28Cubic.c1 : ZMod 943603) ≠ 0 := by decide
theorem hpExp943603 : ¬ 943603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943651 : Nat.Prime 943651 := by norm_num
theorem hc1943651 : (K28Cubic.c1 : ZMod 943651) ≠ 0 := by decide
theorem hpExp943651 : ¬ 943651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943729 : Nat.Prime 943729 := by norm_num
theorem hc1943729 : (K28Cubic.c1 : ZMod 943729) ≠ 0 := by decide
theorem hpExp943729 : ¬ 943729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943741 : Nat.Prime 943741 := by norm_num
theorem hc1943741 : (K28Cubic.c1 : ZMod 943741) ≠ 0 := by decide
theorem hpExp943741 : ¬ 943741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943763 : Nat.Prime 943763 := by norm_num
theorem hc1943763 : (K28Cubic.c1 : ZMod 943763) ≠ 0 := by decide
theorem hpExp943763 : ¬ 943763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943769 : Nat.Prime 943769 := by norm_num
theorem hc1943769 : (K28Cubic.c1 : ZMod 943769) ≠ 0 := by decide
theorem hpExp943769 : ¬ 943769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943777 : Nat.Prime 943777 := by norm_num
theorem hc1943777 : (K28Cubic.c1 : ZMod 943777) ≠ 0 := by decide
theorem hpExp943777 : ¬ 943777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943781 : Nat.Prime 943781 := by norm_num
theorem hc1943781 : (K28Cubic.c1 : ZMod 943781) ≠ 0 := by decide
theorem hpExp943781 : ¬ 943781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943783 : Nat.Prime 943783 := by norm_num
theorem hc1943783 : (K28Cubic.c1 : ZMod 943783) ≠ 0 := by decide
theorem hpExp943783 : ¬ 943783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943819 : Nat.Prime 943819 := by norm_num
theorem hc1943819 : (K28Cubic.c1 : ZMod 943819) ≠ 0 := by decide
theorem hpExp943819 : ¬ 943819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943837 : Nat.Prime 943837 := by norm_num
theorem hc1943837 : (K28Cubic.c1 : ZMod 943837) ≠ 0 := by decide
theorem hpExp943837 : ¬ 943837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943841 : Nat.Prime 943841 := by norm_num
theorem hc1943841 : (K28Cubic.c1 : ZMod 943841) ≠ 0 := by decide
theorem hpExp943841 : ¬ 943841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943843 : Nat.Prime 943843 := by norm_num
theorem hc1943843 : (K28Cubic.c1 : ZMod 943843) ≠ 0 := by decide
theorem hpExp943843 : ¬ 943843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943871 : Nat.Prime 943871 := by norm_num
theorem hc1943871 : (K28Cubic.c1 : ZMod 943871) ≠ 0 := by decide
theorem hpExp943871 : ¬ 943871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943903 : Nat.Prime 943903 := by norm_num
theorem hc1943903 : (K28Cubic.c1 : ZMod 943903) ≠ 0 := by decide
theorem hpExp943903 : ¬ 943903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943909 : Nat.Prime 943909 := by norm_num
theorem hc1943909 : (K28Cubic.c1 : ZMod 943909) ≠ 0 := by decide
theorem hpExp943909 : ¬ 943909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943931 : Nat.Prime 943931 := by norm_num
theorem hc1943931 : (K28Cubic.c1 : ZMod 943931) ≠ 0 := by decide
theorem hpExp943931 : ¬ 943931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943951 : Nat.Prime 943951 := by norm_num
theorem hc1943951 : (K28Cubic.c1 : ZMod 943951) ≠ 0 := by decide
theorem hpExp943951 : ¬ 943951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp943967 : Nat.Prime 943967 := by norm_num
theorem hc1943967 : (K28Cubic.c1 : ZMod 943967) ≠ 0 := by decide
theorem hpExp943967 : ¬ 943967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 943967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944039 : Nat.Prime 944039 := by norm_num
theorem hc1944039 : (K28Cubic.c1 : ZMod 944039) ≠ 0 := by decide
theorem hpExp944039 : ¬ 944039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944077 : Nat.Prime 944077 := by norm_num
theorem hc1944077 : (K28Cubic.c1 : ZMod 944077) ≠ 0 := by decide
theorem hpExp944077 : ¬ 944077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944137 : Nat.Prime 944137 := by norm_num
theorem hc1944137 : (K28Cubic.c1 : ZMod 944137) ≠ 0 := by decide
theorem hpExp944137 : ¬ 944137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944143 : Nat.Prime 944143 := by norm_num
theorem hc1944143 : (K28Cubic.c1 : ZMod 944143) ≠ 0 := by decide
theorem hpExp944143 : ¬ 944143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944147 : Nat.Prime 944147 := by norm_num
theorem hc1944147 : (K28Cubic.c1 : ZMod 944147) ≠ 0 := by decide
theorem hpExp944147 : ¬ 944147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944149 : Nat.Prime 944149 := by norm_num
theorem hc1944149 : (K28Cubic.c1 : ZMod 944149) ≠ 0 := by decide
theorem hpExp944149 : ¬ 944149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944179 : Nat.Prime 944179 := by norm_num
theorem hc1944179 : (K28Cubic.c1 : ZMod 944179) ≠ 0 := by decide
theorem hpExp944179 : ¬ 944179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944191 : Nat.Prime 944191 := by norm_num
theorem hc1944191 : (K28Cubic.c1 : ZMod 944191) ≠ 0 := by decide
theorem hpExp944191 : ¬ 944191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944233 : Nat.Prime 944233 := by norm_num
theorem hc1944233 : (K28Cubic.c1 : ZMod 944233) ≠ 0 := by decide
theorem hpExp944233 : ¬ 944233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944257 : Nat.Prime 944257 := by norm_num
theorem hc1944257 : (K28Cubic.c1 : ZMod 944257) ≠ 0 := by decide
theorem hpExp944257 : ¬ 944257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944261 : Nat.Prime 944261 := by norm_num
theorem hc1944261 : (K28Cubic.c1 : ZMod 944261) ≠ 0 := by decide
theorem hpExp944261 : ¬ 944261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944263 : Nat.Prime 944263 := by norm_num
theorem hc1944263 : (K28Cubic.c1 : ZMod 944263) ≠ 0 := by decide
theorem hpExp944263 : ¬ 944263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944309 : Nat.Prime 944309 := by norm_num
theorem hc1944309 : (K28Cubic.c1 : ZMod 944309) ≠ 0 := by decide
theorem hpExp944309 : ¬ 944309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944329 : Nat.Prime 944329 := by norm_num
theorem hc1944329 : (K28Cubic.c1 : ZMod 944329) ≠ 0 := by decide
theorem hpExp944329 : ¬ 944329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944369 : Nat.Prime 944369 := by norm_num
theorem hc1944369 : (K28Cubic.c1 : ZMod 944369) ≠ 0 := by decide
theorem hpExp944369 : ¬ 944369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944399 : Nat.Prime 944399 := by norm_num
theorem hc1944399 : (K28Cubic.c1 : ZMod 944399) ≠ 0 := by decide
theorem hpExp944399 : ¬ 944399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944429 : Nat.Prime 944429 := by norm_num
theorem hc1944429 : (K28Cubic.c1 : ZMod 944429) ≠ 0 := by decide
theorem hpExp944429 : ¬ 944429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944431 : Nat.Prime 944431 := by norm_num
theorem hc1944431 : (K28Cubic.c1 : ZMod 944431) ≠ 0 := by decide
theorem hpExp944431 : ¬ 944431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944453 : Nat.Prime 944453 := by norm_num
theorem hc1944453 : (K28Cubic.c1 : ZMod 944453) ≠ 0 := by decide
theorem hpExp944453 : ¬ 944453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944467 : Nat.Prime 944467 := by norm_num
theorem hc1944467 : (K28Cubic.c1 : ZMod 944467) ≠ 0 := by decide
theorem hpExp944467 : ¬ 944467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944473 : Nat.Prime 944473 := by norm_num
theorem hc1944473 : (K28Cubic.c1 : ZMod 944473) ≠ 0 := by decide
theorem hpExp944473 : ¬ 944473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944491 : Nat.Prime 944491 := by norm_num
theorem hc1944491 : (K28Cubic.c1 : ZMod 944491) ≠ 0 := by decide
theorem hpExp944491 : ¬ 944491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944519 : Nat.Prime 944519 := by norm_num
theorem hc1944519 : (K28Cubic.c1 : ZMod 944519) ≠ 0 := by decide
theorem hpExp944519 : ¬ 944519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944521 : Nat.Prime 944521 := by norm_num
theorem hc1944521 : (K28Cubic.c1 : ZMod 944521) ≠ 0 := by decide
theorem hpExp944521 : ¬ 944521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944543 : Nat.Prime 944543 := by norm_num
theorem hc1944543 : (K28Cubic.c1 : ZMod 944543) ≠ 0 := by decide
theorem hpExp944543 : ¬ 944543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944551 : Nat.Prime 944551 := by norm_num
theorem hc1944551 : (K28Cubic.c1 : ZMod 944551) ≠ 0 := by decide
theorem hpExp944551 : ¬ 944551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944561 : Nat.Prime 944561 := by norm_num
theorem hc1944561 : (K28Cubic.c1 : ZMod 944561) ≠ 0 := by decide
theorem hpExp944561 : ¬ 944561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944591 : Nat.Prime 944591 := by norm_num
theorem hc1944591 : (K28Cubic.c1 : ZMod 944591) ≠ 0 := by decide
theorem hpExp944591 : ¬ 944591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944651 : Nat.Prime 944651 := by norm_num
theorem hc1944651 : (K28Cubic.c1 : ZMod 944651) ≠ 0 := by decide
theorem hpExp944651 : ¬ 944651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944677 : Nat.Prime 944677 := by norm_num
theorem hc1944677 : (K28Cubic.c1 : ZMod 944677) ≠ 0 := by decide
theorem hpExp944677 : ¬ 944677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944687 : Nat.Prime 944687 := by norm_num
theorem hc1944687 : (K28Cubic.c1 : ZMod 944687) ≠ 0 := by decide
theorem hpExp944687 : ¬ 944687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944689 : Nat.Prime 944689 := by norm_num
theorem hc1944689 : (K28Cubic.c1 : ZMod 944689) ≠ 0 := by decide
theorem hpExp944689 : ¬ 944689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944711 : Nat.Prime 944711 := by norm_num
theorem hc1944711 : (K28Cubic.c1 : ZMod 944711) ≠ 0 := by decide
theorem hpExp944711 : ¬ 944711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944717 : Nat.Prime 944717 := by norm_num
theorem hc1944717 : (K28Cubic.c1 : ZMod 944717) ≠ 0 := by decide
theorem hpExp944717 : ¬ 944717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944729 : Nat.Prime 944729 := by norm_num
theorem hc1944729 : (K28Cubic.c1 : ZMod 944729) ≠ 0 := by decide
theorem hpExp944729 : ¬ 944729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944731 : Nat.Prime 944731 := by norm_num
theorem hc1944731 : (K28Cubic.c1 : ZMod 944731) ≠ 0 := by decide
theorem hpExp944731 : ¬ 944731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944803 : Nat.Prime 944803 := by norm_num
theorem hc1944803 : (K28Cubic.c1 : ZMod 944803) ≠ 0 := by decide
theorem hpExp944803 : ¬ 944803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944821 : Nat.Prime 944821 := by norm_num
theorem hc1944821 : (K28Cubic.c1 : ZMod 944821) ≠ 0 := by decide
theorem hpExp944821 : ¬ 944821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944833 : Nat.Prime 944833 := by norm_num
theorem hc1944833 : (K28Cubic.c1 : ZMod 944833) ≠ 0 := by decide
theorem hpExp944833 : ¬ 944833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944857 : Nat.Prime 944857 := by norm_num
theorem hc1944857 : (K28Cubic.c1 : ZMod 944857) ≠ 0 := by decide
theorem hpExp944857 : ¬ 944857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944873 : Nat.Prime 944873 := by norm_num
theorem hc1944873 : (K28Cubic.c1 : ZMod 944873) ≠ 0 := by decide
theorem hpExp944873 : ¬ 944873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944893 : Nat.Prime 944893 := by norm_num
theorem hc1944893 : (K28Cubic.c1 : ZMod 944893) ≠ 0 := by decide
theorem hpExp944893 : ¬ 944893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944897 : Nat.Prime 944897 := by norm_num
theorem hc1944897 : (K28Cubic.c1 : ZMod 944897) ≠ 0 := by decide
theorem hpExp944897 : ¬ 944897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944899 : Nat.Prime 944899 := by norm_num
theorem hc1944899 : (K28Cubic.c1 : ZMod 944899) ≠ 0 := by decide
theorem hpExp944899 : ¬ 944899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944929 : Nat.Prime 944929 := by norm_num
theorem hc1944929 : (K28Cubic.c1 : ZMod 944929) ≠ 0 := by decide
theorem hpExp944929 : ¬ 944929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944953 : Nat.Prime 944953 := by norm_num
theorem hc1944953 : (K28Cubic.c1 : ZMod 944953) ≠ 0 := by decide
theorem hpExp944953 : ¬ 944953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944963 : Nat.Prime 944963 := by norm_num
theorem hc1944963 : (K28Cubic.c1 : ZMod 944963) ≠ 0 := by decide
theorem hpExp944963 : ¬ 944963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp944987 : Nat.Prime 944987 := by norm_num
theorem hc1944987 : (K28Cubic.c1 : ZMod 944987) ≠ 0 := by decide
theorem hpExp944987 : ¬ 944987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 944987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945089 : Nat.Prime 945089 := by norm_num
theorem hc1945089 : (K28Cubic.c1 : ZMod 945089) ≠ 0 := by decide
theorem hpExp945089 : ¬ 945089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945103 : Nat.Prime 945103 := by norm_num
theorem hc1945103 : (K28Cubic.c1 : ZMod 945103) ≠ 0 := by decide
theorem hpExp945103 : ¬ 945103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945151 : Nat.Prime 945151 := by norm_num
theorem hc1945151 : (K28Cubic.c1 : ZMod 945151) ≠ 0 := by decide
theorem hpExp945151 : ¬ 945151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945211 : Nat.Prime 945211 := by norm_num
theorem hc1945211 : (K28Cubic.c1 : ZMod 945211) ≠ 0 := by decide
theorem hpExp945211 : ¬ 945211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945227 : Nat.Prime 945227 := by norm_num
theorem hc1945227 : (K28Cubic.c1 : ZMod 945227) ≠ 0 := by decide
theorem hpExp945227 : ¬ 945227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945233 : Nat.Prime 945233 := by norm_num
theorem hc1945233 : (K28Cubic.c1 : ZMod 945233) ≠ 0 := by decide
theorem hpExp945233 : ¬ 945233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945289 : Nat.Prime 945289 := by norm_num
theorem hc1945289 : (K28Cubic.c1 : ZMod 945289) ≠ 0 := by decide
theorem hpExp945289 : ¬ 945289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945293 : Nat.Prime 945293 := by norm_num
theorem hc1945293 : (K28Cubic.c1 : ZMod 945293) ≠ 0 := by decide
theorem hpExp945293 : ¬ 945293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945331 : Nat.Prime 945331 := by norm_num
theorem hc1945331 : (K28Cubic.c1 : ZMod 945331) ≠ 0 := by decide
theorem hpExp945331 : ¬ 945331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945359 : Nat.Prime 945359 := by norm_num
theorem hc1945359 : (K28Cubic.c1 : ZMod 945359) ≠ 0 := by decide
theorem hpExp945359 : ¬ 945359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945377 : Nat.Prime 945377 := by norm_num
theorem hc1945377 : (K28Cubic.c1 : ZMod 945377) ≠ 0 := by decide
theorem hpExp945377 : ¬ 945377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945389 : Nat.Prime 945389 := by norm_num
theorem hc1945389 : (K28Cubic.c1 : ZMod 945389) ≠ 0 := by decide
theorem hpExp945389 : ¬ 945389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945391 : Nat.Prime 945391 := by norm_num
theorem hc1945391 : (K28Cubic.c1 : ZMod 945391) ≠ 0 := by decide
theorem hpExp945391 : ¬ 945391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945397 : Nat.Prime 945397 := by norm_num
theorem hc1945397 : (K28Cubic.c1 : ZMod 945397) ≠ 0 := by decide
theorem hpExp945397 : ¬ 945397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945409 : Nat.Prime 945409 := by norm_num
theorem hc1945409 : (K28Cubic.c1 : ZMod 945409) ≠ 0 := by decide
theorem hpExp945409 : ¬ 945409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp945473 : Nat.Prime 945473 := by norm_num
theorem hc1945473 : (K28Cubic.c1 : ZMod 945473) ≠ 0 := by decide
theorem hpExp945473 : ¬ 945473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 945473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block74240

/-- Raw-root certificates 74240 through 74495; original columns are stored explicitly. -/
def cert74240 : Fin 256 → RootCert := ![
  { original := ⟨74257, by norm_num⟩, p := 941771, hp := Block74240.hp941771, r := 719317, t := 601828, hrt := by decide, hc1 := Block74240.hc1941771, hpExp := Block74240.hpExp941771, ht := by decide },
  { original := ⟨74258, by norm_num⟩, p := 941791, hp := Block74240.hp941791, r := 401271, t := 41512, hrt := by decide, hc1 := Block74240.hc1941791, hpExp := Block74240.hpExp941791, ht := by decide },
  { original := ⟨74259, by norm_num⟩, p := 941813, hp := Block74240.hp941813, r := 549411, t := 805865, hrt := by decide, hc1 := Block74240.hc1941813, hpExp := Block74240.hpExp941813, ht := by decide },
  { original := ⟨74260, by norm_num⟩, p := 941813, hp := Block74240.hp941813, r := 559141, t := 305109, hrt := by decide, hc1 := Block74240.hc1941813, hpExp := Block74240.hpExp941813, ht := by decide },
  { original := ⟨74261, by norm_num⟩, p := 941813, hp := Block74240.hp941813, r := 845042, t := 772652, hrt := by decide, hc1 := Block74240.hc1941813, hpExp := Block74240.hpExp941813, ht := by decide },
  { original := ⟨74262, by norm_num⟩, p := 941839, hp := Block74240.hp941839, r := 74483, t := 193815, hrt := by decide, hc1 := Block74240.hc1941839, hpExp := Block74240.hpExp941839, ht := by decide },
  { original := ⟨74263, by norm_num⟩, p := 941839, hp := Block74240.hp941839, r := 302307, t := 136081, hrt := by decide, hc1 := Block74240.hc1941839, hpExp := Block74240.hpExp941839, ht := by decide },
  { original := ⟨74264, by norm_num⟩, p := 941839, hp := Block74240.hp941839, r := 756382, t := 611943, hrt := by decide, hc1 := Block74240.hc1941839, hpExp := Block74240.hpExp941839, ht := by decide },
  { original := ⟨74265, by norm_num⟩, p := 941861, hp := Block74240.hp941861, r := 502115, t := 418325, hrt := by decide, hc1 := Block74240.hc1941861, hpExp := Block74240.hpExp941861, ht := by decide },
  { original := ⟨74266, by norm_num⟩, p := 941903, hp := Block74240.hp941903, r := 479966, t := 545378, hrt := by decide, hc1 := Block74240.hc1941903, hpExp := Block74240.hpExp941903, ht := by decide },
  { original := ⟨74267, by norm_num⟩, p := 941911, hp := Block74240.hp941911, r := 102504, t := 501682, hrt := by decide, hc1 := Block74240.hc1941911, hpExp := Block74240.hpExp941911, ht := by decide },
  { original := ⟨74268, by norm_num⟩, p := 941933, hp := Block74240.hp941933, r := 32922, t := 453033, hrt := by decide, hc1 := Block74240.hc1941933, hpExp := Block74240.hpExp941933, ht := by decide },
  { original := ⟨74269, by norm_num⟩, p := 941971, hp := Block74240.hp941971, r := 859948, t := 464098, hrt := by decide, hc1 := Block74240.hc1941971, hpExp := Block74240.hpExp941971, ht := by decide },
  { original := ⟨74270, by norm_num⟩, p := 941981, hp := Block74240.hp941981, r := 24522, t := 188663, hrt := by decide, hc1 := Block74240.hc1941981, hpExp := Block74240.hpExp941981, ht := by decide },
  { original := ⟨74271, by norm_num⟩, p := 942017, hp := Block74240.hp942017, r := 503573, t := 876185, hrt := by decide, hc1 := Block74240.hc1942017, hpExp := Block74240.hpExp942017, ht := by decide },
  { original := ⟨74272, by norm_num⟩, p := 942031, hp := Block74240.hp942031, r := 157149, t := 589767, hrt := by decide, hc1 := Block74240.hc1942031, hpExp := Block74240.hpExp942031, ht := by decide },
  { original := ⟨74273, by norm_num⟩, p := 942037, hp := Block74240.hp942037, r := 573316, t := 85280, hrt := by decide, hc1 := Block74240.hc1942037, hpExp := Block74240.hpExp942037, ht := by decide },
  { original := ⟨74274, by norm_num⟩, p := 942037, hp := Block74240.hp942037, r := 759952, t := 824557, hrt := by decide, hc1 := Block74240.hc1942037, hpExp := Block74240.hpExp942037, ht := by decide },
  { original := ⟨74275, by norm_num⟩, p := 942037, hp := Block74240.hp942037, r := 800584, t := 32200, hrt := by decide, hc1 := Block74240.hc1942037, hpExp := Block74240.hpExp942037, ht := by decide },
  { original := ⟨74276, by norm_num⟩, p := 942043, hp := Block74240.hp942043, r := 635236, t := 611050, hrt := by decide, hc1 := Block74240.hc1942043, hpExp := Block74240.hpExp942043, ht := by decide },
  { original := ⟨74277, by norm_num⟩, p := 942049, hp := Block74240.hp942049, r := 676765, t := 735018, hrt := by decide, hc1 := Block74240.hc1942049, hpExp := Block74240.hpExp942049, ht := by decide },
  { original := ⟨74278, by norm_num⟩, p := 942061, hp := Block74240.hp942061, r := 93652, t := 804186, hrt := by decide, hc1 := Block74240.hc1942061, hpExp := Block74240.hpExp942061, ht := by decide },
  { original := ⟨74279, by norm_num⟩, p := 942061, hp := Block74240.hp942061, r := 110814, t := 463792, hrt := by decide, hc1 := Block74240.hc1942061, hpExp := Block74240.hpExp942061, ht := by decide },
  { original := ⟨74280, by norm_num⟩, p := 942061, hp := Block74240.hp942061, r := 720581, t := 616144, hrt := by decide, hc1 := Block74240.hc1942061, hpExp := Block74240.hpExp942061, ht := by decide },
  { original := ⟨74281, by norm_num⟩, p := 942079, hp := Block74240.hp942079, r := 627055, t := 650118, hrt := by decide, hc1 := Block74240.hc1942079, hpExp := Block74240.hpExp942079, ht := by decide },
  { original := ⟨74282, by norm_num⟩, p := 942101, hp := Block74240.hp942101, r := 152096, t := 572942, hrt := by decide, hc1 := Block74240.hc1942101, hpExp := Block74240.hpExp942101, ht := by decide },
  { original := ⟨74283, by norm_num⟩, p := 942143, hp := Block74240.hp942143, r := 408250, t := 662175, hrt := by decide, hc1 := Block74240.hc1942143, hpExp := Block74240.hpExp942143, ht := by decide },
  { original := ⟨74284, by norm_num⟩, p := 942169, hp := Block74240.hp942169, r := 896932, t := 603396, hrt := by decide, hc1 := Block74240.hc1942169, hpExp := Block74240.hpExp942169, ht := by decide },
  { original := ⟨74285, by norm_num⟩, p := 942187, hp := Block74240.hp942187, r := 31772, t := 356157, hrt := by decide, hc1 := Block74240.hc1942187, hpExp := Block74240.hpExp942187, ht := by decide },
  { original := ⟨74286, by norm_num⟩, p := 942199, hp := Block74240.hp942199, r := 116630, t := 871464, hrt := by decide, hc1 := Block74240.hc1942199, hpExp := Block74240.hpExp942199, ht := by decide },
  { original := ⟨74287, by norm_num⟩, p := 942199, hp := Block74240.hp942199, r := 736919, t := 781600, hrt := by decide, hc1 := Block74240.hc1942199, hpExp := Block74240.hpExp942199, ht := by decide },
  { original := ⟨74288, by norm_num⟩, p := 942199, hp := Block74240.hp942199, r := 915842, t := 231334, hrt := by decide, hc1 := Block74240.hc1942199, hpExp := Block74240.hpExp942199, ht := by decide },
  { original := ⟨74289, by norm_num⟩, p := 942217, hp := Block74240.hp942217, r := 269685, t := 617157, hrt := by decide, hc1 := Block74240.hc1942217, hpExp := Block74240.hpExp942217, ht := by decide },
  { original := ⟨74290, by norm_num⟩, p := 942217, hp := Block74240.hp942217, r := 653683, t := 284484, hrt := by decide, hc1 := Block74240.hc1942217, hpExp := Block74240.hpExp942217, ht := by decide },
  { original := ⟨74291, by norm_num⟩, p := 942217, hp := Block74240.hp942217, r := 747870, t := 40576, hrt := by decide, hc1 := Block74240.hc1942217, hpExp := Block74240.hpExp942217, ht := by decide },
  { original := ⟨74292, by norm_num⟩, p := 942247, hp := Block74240.hp942247, r := 298352, t := 889473, hrt := by decide, hc1 := Block74240.hc1942247, hpExp := Block74240.hpExp942247, ht := by decide },
  { original := ⟨74293, by norm_num⟩, p := 942257, hp := Block74240.hp942257, r := 260957, t := 467800, hrt := by decide, hc1 := Block74240.hc1942257, hpExp := Block74240.hpExp942257, ht := by decide },
  { original := ⟨74294, by norm_num⟩, p := 942257, hp := Block74240.hp942257, r := 313477, t := 361373, hrt := by decide, hc1 := Block74240.hc1942257, hpExp := Block74240.hpExp942257, ht := by decide },
  { original := ⟨74295, by norm_num⟩, p := 942257, hp := Block74240.hp942257, r := 790429, t := 113084, hrt := by decide, hc1 := Block74240.hc1942257, hpExp := Block74240.hpExp942257, ht := by decide },
  { original := ⟨74296, by norm_num⟩, p := 942301, hp := Block74240.hp942301, r := 2050, t := 804676, hrt := by decide, hc1 := Block74240.hc1942301, hpExp := Block74240.hpExp942301, ht := by decide },
  { original := ⟨74297, by norm_num⟩, p := 942301, hp := Block74240.hp942301, r := 265436, t := 224071, hrt := by decide, hc1 := Block74240.hc1942301, hpExp := Block74240.hpExp942301, ht := by decide },
  { original := ⟨74298, by norm_num⟩, p := 942301, hp := Block74240.hp942301, r := 397824, t := 855855, hrt := by decide, hc1 := Block74240.hc1942301, hpExp := Block74240.hpExp942301, ht := by decide },
  { original := ⟨74299, by norm_num⟩, p := 942311, hp := Block74240.hp942311, r := 92569, t := 595039, hrt := by decide, hc1 := Block74240.hc1942311, hpExp := Block74240.hpExp942311, ht := by decide },
  { original := ⟨74300, by norm_num⟩, p := 942313, hp := Block74240.hp942313, r := 622658, t := 727314, hrt := by decide, hc1 := Block74240.hc1942313, hpExp := Block74240.hpExp942313, ht := by decide },
  { original := ⟨74301, by norm_num⟩, p := 942317, hp := Block74240.hp942317, r := 453211, t := 505764, hrt := by decide, hc1 := Block74240.hc1942317, hpExp := Block74240.hpExp942317, ht := by decide },
  { original := ⟨74302, by norm_num⟩, p := 942367, hp := Block74240.hp942367, r := 237415, t := 942334, hrt := by decide, hc1 := Block74240.hc1942367, hpExp := Block74240.hpExp942367, ht := by decide },
  { original := ⟨74303, by norm_num⟩, p := 942371, hp := Block74240.hp942371, r := 261907, t := 869253, hrt := by decide, hc1 := Block74240.hc1942371, hpExp := Block74240.hpExp942371, ht := by decide },
  { original := ⟨74304, by norm_num⟩, p := 942371, hp := Block74240.hp942371, r := 727445, t := 889521, hrt := by decide, hc1 := Block74240.hc1942371, hpExp := Block74240.hpExp942371, ht := by decide },
  { original := ⟨74305, by norm_num⟩, p := 942371, hp := Block74240.hp942371, r := 878898, t := 125968, hrt := by decide, hc1 := Block74240.hc1942371, hpExp := Block74240.hpExp942371, ht := by decide },
  { original := ⟨74306, by norm_num⟩, p := 942401, hp := Block74240.hp942401, r := 61939, t := 303066, hrt := by decide, hc1 := Block74240.hc1942401, hpExp := Block74240.hpExp942401, ht := by decide },
  { original := ⟨74307, by norm_num⟩, p := 942433, hp := Block74240.hp942433, r := 411458, t := 543781, hrt := by decide, hc1 := Block74240.hc1942433, hpExp := Block74240.hpExp942433, ht := by decide },
  { original := ⟨74308, by norm_num⟩, p := 942437, hp := Block74240.hp942437, r := 189990, t := 808233, hrt := by decide, hc1 := Block74240.hc1942437, hpExp := Block74240.hpExp942437, ht := by decide },
  { original := ⟨74309, by norm_num⟩, p := 942439, hp := Block74240.hp942439, r := 54647, t := 611561, hrt := by decide, hc1 := Block74240.hc1942439, hpExp := Block74240.hpExp942439, ht := by decide },
  { original := ⟨74310, by norm_num⟩, p := 942479, hp := Block74240.hp942479, r := 109532, t := 352428, hrt := by decide, hc1 := Block74240.hc1942479, hpExp := Block74240.hpExp942479, ht := by decide },
  { original := ⟨74311, by norm_num⟩, p := 942479, hp := Block74240.hp942479, r := 256906, t := 559770, hrt := by decide, hc1 := Block74240.hc1942479, hpExp := Block74240.hpExp942479, ht := by decide },
  { original := ⟨74312, by norm_num⟩, p := 942479, hp := Block74240.hp942479, r := 431248, t := 30281, hrt := by decide, hc1 := Block74240.hc1942479, hpExp := Block74240.hpExp942479, ht := by decide },
  { original := ⟨74313, by norm_num⟩, p := 942509, hp := Block74240.hp942509, r := 158401, t := 12740, hrt := by decide, hc1 := Block74240.hc1942509, hpExp := Block74240.hpExp942509, ht := by decide },
  { original := ⟨74314, by norm_num⟩, p := 942509, hp := Block74240.hp942509, r := 238874, t := 277449, hrt := by decide, hc1 := Block74240.hc1942509, hpExp := Block74240.hpExp942509, ht := by decide },
  { original := ⟨74315, by norm_num⟩, p := 942509, hp := Block74240.hp942509, r := 932170, t := 652320, hrt := by decide, hc1 := Block74240.hc1942509, hpExp := Block74240.hpExp942509, ht := by decide },
  { original := ⟨74316, by norm_num⟩, p := 942527, hp := Block74240.hp942527, r := 88536, t := 25844, hrt := by decide, hc1 := Block74240.hc1942527, hpExp := Block74240.hpExp942527, ht := by decide },
  { original := ⟨74317, by norm_num⟩, p := 942577, hp := Block74240.hp942577, r := 649538, t := 715876, hrt := by decide, hc1 := Block74240.hc1942577, hpExp := Block74240.hpExp942577, ht := by decide },
  { original := ⟨74318, by norm_num⟩, p := 942607, hp := Block74240.hp942607, r := 52211, t := 264856, hrt := by decide, hc1 := Block74240.hc1942607, hpExp := Block74240.hpExp942607, ht := by decide },
  { original := ⟨74319, by norm_num⟩, p := 942661, hp := Block74240.hp942661, r := 487867, t := 927948, hrt := by decide, hc1 := Block74240.hc1942661, hpExp := Block74240.hpExp942661, ht := by decide },
  { original := ⟨74320, by norm_num⟩, p := 942661, hp := Block74240.hp942661, r := 684676, t := 433945, hrt := by decide, hc1 := Block74240.hc1942661, hpExp := Block74240.hpExp942661, ht := by decide },
  { original := ⟨74321, by norm_num⟩, p := 942661, hp := Block74240.hp942661, r := 752281, t := 523429, hrt := by decide, hc1 := Block74240.hc1942661, hpExp := Block74240.hpExp942661, ht := by decide },
  { original := ⟨74322, by norm_num⟩, p := 942691, hp := Block74240.hp942691, r := 136277, t := 65384, hrt := by decide, hc1 := Block74240.hc1942691, hpExp := Block74240.hpExp942691, ht := by decide },
  { original := ⟨74323, by norm_num⟩, p := 942691, hp := Block74240.hp942691, r := 273759, t := 287362, hrt := by decide, hc1 := Block74240.hc1942691, hpExp := Block74240.hpExp942691, ht := by decide },
  { original := ⟨74324, by norm_num⟩, p := 942691, hp := Block74240.hp942691, r := 805934, t := 589945, hrt := by decide, hc1 := Block74240.hc1942691, hpExp := Block74240.hpExp942691, ht := by decide },
  { original := ⟨74325, by norm_num⟩, p := 942709, hp := Block74240.hp942709, r := 65087, t := 322615, hrt := by decide, hc1 := Block74240.hc1942709, hpExp := Block74240.hpExp942709, ht := by decide },
  { original := ⟨74326, by norm_num⟩, p := 942719, hp := Block74240.hp942719, r := 313023, t := 146082, hrt := by decide, hc1 := Block74240.hc1942719, hpExp := Block74240.hpExp942719, ht := by decide },
  { original := ⟨74327, by norm_num⟩, p := 942727, hp := Block74240.hp942727, r := 237076, t := 726257, hrt := by decide, hc1 := Block74240.hc1942727, hpExp := Block74240.hpExp942727, ht := by decide },
  { original := ⟨74328, by norm_num⟩, p := 942749, hp := Block74240.hp942749, r := 236268, t := 781737, hrt := by decide, hc1 := Block74240.hc1942749, hpExp := Block74240.hpExp942749, ht := by decide },
  { original := ⟨74329, by norm_num⟩, p := 942763, hp := Block74240.hp942763, r := 531632, t := 524320, hrt := by decide, hc1 := Block74240.hc1942763, hpExp := Block74240.hpExp942763, ht := by decide },
  { original := ⟨74330, by norm_num⟩, p := 942763, hp := Block74240.hp942763, r := 572524, t := 873040, hrt := by decide, hc1 := Block74240.hc1942763, hpExp := Block74240.hpExp942763, ht := by decide },
  { original := ⟨74331, by norm_num⟩, p := 942763, hp := Block74240.hp942763, r := 716356, t := 488166, hrt := by decide, hc1 := Block74240.hc1942763, hpExp := Block74240.hpExp942763, ht := by decide },
  { original := ⟨74332, by norm_num⟩, p := 942779, hp := Block74240.hp942779, r := 399637, t := 262963, hrt := by decide, hc1 := Block74240.hc1942779, hpExp := Block74240.hpExp942779, ht := by decide },
  { original := ⟨74333, by norm_num⟩, p := 942787, hp := Block74240.hp942787, r := 193606, t := 649608, hrt := by decide, hc1 := Block74240.hc1942787, hpExp := Block74240.hpExp942787, ht := by decide },
  { original := ⟨74334, by norm_num⟩, p := 942787, hp := Block74240.hp942787, r := 333770, t := 259220, hrt := by decide, hc1 := Block74240.hc1942787, hpExp := Block74240.hpExp942787, ht := by decide },
  { original := ⟨74335, by norm_num⟩, p := 942787, hp := Block74240.hp942787, r := 687320, t := 33959, hrt := by decide, hc1 := Block74240.hc1942787, hpExp := Block74240.hpExp942787, ht := by decide },
  { original := ⟨74336, by norm_num⟩, p := 942847, hp := Block74240.hp942847, r := 774425, t := 446718, hrt := by decide, hc1 := Block74240.hc1942847, hpExp := Block74240.hpExp942847, ht := by decide },
  { original := ⟨74337, by norm_num⟩, p := 942857, hp := Block74240.hp942857, r := 241191, t := 898409, hrt := by decide, hc1 := Block74240.hc1942857, hpExp := Block74240.hpExp942857, ht := by decide },
  { original := ⟨74338, by norm_num⟩, p := 942859, hp := Block74240.hp942859, r := 817219, t := 538118, hrt := by decide, hc1 := Block74240.hc1942859, hpExp := Block74240.hpExp942859, ht := by decide },
  { original := ⟨74339, by norm_num⟩, p := 942899, hp := Block74240.hp942899, r := 321980, t := 650708, hrt := by decide, hc1 := Block74240.hc1942899, hpExp := Block74240.hpExp942899, ht := by decide },
  { original := ⟨74340, by norm_num⟩, p := 942901, hp := Block74240.hp942901, r := 26673, t := 744526, hrt := by decide, hc1 := Block74240.hc1942901, hpExp := Block74240.hpExp942901, ht := by decide },
  { original := ⟨74341, by norm_num⟩, p := 942943, hp := Block74240.hp942943, r := 102203, t := 817918, hrt := by decide, hc1 := Block74240.hc1942943, hpExp := Block74240.hpExp942943, ht := by decide },
  { original := ⟨74342, by norm_num⟩, p := 942983, hp := Block74240.hp942983, r := 567077, t := 55465, hrt := by decide, hc1 := Block74240.hc1942983, hpExp := Block74240.hpExp942983, ht := by decide },
  { original := ⟨74343, by norm_num⟩, p := 943003, hp := Block74240.hp943003, r := 875907, t := 87233, hrt := by decide, hc1 := Block74240.hc1943003, hpExp := Block74240.hpExp943003, ht := by decide },
  { original := ⟨74344, by norm_num⟩, p := 943009, hp := Block74240.hp943009, r := 3277, t := 98940, hrt := by decide, hc1 := Block74240.hc1943009, hpExp := Block74240.hpExp943009, ht := by decide },
  { original := ⟨74345, by norm_num⟩, p := 943009, hp := Block74240.hp943009, r := 650265, t := 493426, hrt := by decide, hc1 := Block74240.hc1943009, hpExp := Block74240.hpExp943009, ht := by decide },
  { original := ⟨74346, by norm_num⟩, p := 943009, hp := Block74240.hp943009, r := 710099, t := 350643, hrt := by decide, hc1 := Block74240.hc1943009, hpExp := Block74240.hpExp943009, ht := by decide },
  { original := ⟨74347, by norm_num⟩, p := 943013, hp := Block74240.hp943013, r := 397151, t := 870386, hrt := by decide, hc1 := Block74240.hc1943013, hpExp := Block74240.hpExp943013, ht := by decide },
  { original := ⟨74348, by norm_num⟩, p := 943031, hp := Block74240.hp943031, r := 294761, t := 703, hrt := by decide, hc1 := Block74240.hc1943031, hpExp := Block74240.hpExp943031, ht := by decide },
  { original := ⟨74349, by norm_num⟩, p := 943031, hp := Block74240.hp943031, r := 388519, t := 467131, hrt := by decide, hc1 := Block74240.hc1943031, hpExp := Block74240.hpExp943031, ht := by decide },
  { original := ⟨74350, by norm_num⟩, p := 943031, hp := Block74240.hp943031, r := 661662, t := 475197, hrt := by decide, hc1 := Block74240.hc1943031, hpExp := Block74240.hpExp943031, ht := by decide },
  { original := ⟨74351, by norm_num⟩, p := 943073, hp := Block74240.hp943073, r := 102995, t := 125526, hrt := by decide, hc1 := Block74240.hc1943073, hpExp := Block74240.hpExp943073, ht := by decide },
  { original := ⟨74352, by norm_num⟩, p := 943079, hp := Block74240.hp943079, r := 811949, t := 773297, hrt := by decide, hc1 := Block74240.hc1943079, hpExp := Block74240.hpExp943079, ht := by decide },
  { original := ⟨74353, by norm_num⟩, p := 943091, hp := Block74240.hp943091, r := 154580, t := 779025, hrt := by decide, hc1 := Block74240.hc1943091, hpExp := Block74240.hpExp943091, ht := by decide },
  { original := ⟨74354, by norm_num⟩, p := 943097, hp := Block74240.hp943097, r := 8243, t := 101041, hrt := by decide, hc1 := Block74240.hc1943097, hpExp := Block74240.hpExp943097, ht := by decide },
  { original := ⟨74355, by norm_num⟩, p := 943139, hp := Block74240.hp943139, r := 307748, t := 42550, hrt := by decide, hc1 := Block74240.hc1943139, hpExp := Block74240.hpExp943139, ht := by decide },
  { original := ⟨74356, by norm_num⟩, p := 943183, hp := Block74240.hp943183, r := 289308, t := 415848, hrt := by decide, hc1 := Block74240.hc1943183, hpExp := Block74240.hpExp943183, ht := by decide },
  { original := ⟨74357, by norm_num⟩, p := 943213, hp := Block74240.hp943213, r := 133180, t := 694566, hrt := by decide, hc1 := Block74240.hc1943213, hpExp := Block74240.hpExp943213, ht := by decide },
  { original := ⟨74358, by norm_num⟩, p := 943213, hp := Block74240.hp943213, r := 239591, t := 648524, hrt := by decide, hc1 := Block74240.hc1943213, hpExp := Block74240.hpExp943213, ht := by decide },
  { original := ⟨74359, by norm_num⟩, p := 943213, hp := Block74240.hp943213, r := 653879, t := 543336, hrt := by decide, hc1 := Block74240.hc1943213, hpExp := Block74240.hpExp943213, ht := by decide },
  { original := ⟨74360, by norm_num⟩, p := 943219, hp := Block74240.hp943219, r := 777321, t := 877152, hrt := by decide, hc1 := Block74240.hc1943219, hpExp := Block74240.hpExp943219, ht := by decide },
  { original := ⟨74361, by norm_num⟩, p := 943231, hp := Block74240.hp943231, r := 133825, t := 193079, hrt := by decide, hc1 := Block74240.hc1943231, hpExp := Block74240.hpExp943231, ht := by decide },
  { original := ⟨74362, by norm_num⟩, p := 943231, hp := Block74240.hp943231, r := 349664, t := 570808, hrt := by decide, hc1 := Block74240.hc1943231, hpExp := Block74240.hpExp943231, ht := by decide },
  { original := ⟨74363, by norm_num⟩, p := 943231, hp := Block74240.hp943231, r := 778549, t := 179344, hrt := by decide, hc1 := Block74240.hc1943231, hpExp := Block74240.hpExp943231, ht := by decide },
  { original := ⟨74364, by norm_num⟩, p := 943249, hp := Block74240.hp943249, r := 223738, t := 256968, hrt := by decide, hc1 := Block74240.hc1943249, hpExp := Block74240.hpExp943249, ht := by decide },
  { original := ⟨74365, by norm_num⟩, p := 943273, hp := Block74240.hp943273, r := 799522, t := 80863, hrt := by decide, hc1 := Block74240.hc1943273, hpExp := Block74240.hpExp943273, ht := by decide },
  { original := ⟨74366, by norm_num⟩, p := 943289, hp := Block74240.hp943289, r := 283421, t := 742640, hrt := by decide, hc1 := Block74240.hc1943289, hpExp := Block74240.hpExp943289, ht := by decide },
  { original := ⟨74367, by norm_num⟩, p := 943303, hp := Block74240.hp943303, r := 920661, t := 903035, hrt := by decide, hc1 := Block74240.hc1943303, hpExp := Block74240.hpExp943303, ht := by decide },
  { original := ⟨74368, by norm_num⟩, p := 943307, hp := Block74240.hp943307, r := 215378, t := 44967, hrt := by decide, hc1 := Block74240.hc1943307, hpExp := Block74240.hpExp943307, ht := by decide },
  { original := ⟨74369, by norm_num⟩, p := 943321, hp := Block74240.hp943321, r := 557478, t := 376860, hrt := by decide, hc1 := Block74240.hc1943321, hpExp := Block74240.hpExp943321, ht := by decide },
  { original := ⟨74370, by norm_num⟩, p := 943343, hp := Block74240.hp943343, r := 710774, t := 660006, hrt := by decide, hc1 := Block74240.hc1943343, hpExp := Block74240.hpExp943343, ht := by decide },
  { original := ⟨74371, by norm_num⟩, p := 943363, hp := Block74240.hp943363, r := 33538, t := 189481, hrt := by decide, hc1 := Block74240.hc1943363, hpExp := Block74240.hpExp943363, ht := by decide },
  { original := ⟨74372, by norm_num⟩, p := 943363, hp := Block74240.hp943363, r := 481503, t := 149729, hrt := by decide, hc1 := Block74240.hc1943363, hpExp := Block74240.hpExp943363, ht := by decide },
  { original := ⟨74373, by norm_num⟩, p := 943363, hp := Block74240.hp943363, r := 584126, t := 604153, hrt := by decide, hc1 := Block74240.hc1943363, hpExp := Block74240.hpExp943363, ht := by decide },
  { original := ⟨74374, by norm_num⟩, p := 943367, hp := Block74240.hp943367, r := 6002, t := 46274, hrt := by decide, hc1 := Block74240.hc1943367, hpExp := Block74240.hpExp943367, ht := by decide },
  { original := ⟨74375, by norm_num⟩, p := 943367, hp := Block74240.hp943367, r := 159617, t := 620222, hrt := by decide, hc1 := Block74240.hc1943367, hpExp := Block74240.hpExp943367, ht := by decide },
  { original := ⟨74376, by norm_num⟩, p := 943367, hp := Block74240.hp943367, r := 541825, t := 276871, hrt := by decide, hc1 := Block74240.hc1943367, hpExp := Block74240.hpExp943367, ht := by decide },
  { original := ⟨74377, by norm_num⟩, p := 943373, hp := Block74240.hp943373, r := 753065, t := 116636, hrt := by decide, hc1 := Block74240.hc1943373, hpExp := Block74240.hpExp943373, ht := by decide },
  { original := ⟨74378, by norm_num⟩, p := 943387, hp := Block74240.hp943387, r := 481684, t := 484101, hrt := by decide, hc1 := Block74240.hc1943387, hpExp := Block74240.hpExp943387, ht := by decide },
  { original := ⟨74379, by norm_num⟩, p := 943403, hp := Block74240.hp943403, r := 832275, t := 738270, hrt := by decide, hc1 := Block74240.hc1943403, hpExp := Block74240.hpExp943403, ht := by decide },
  { original := ⟨74380, by norm_num⟩, p := 943409, hp := Block74240.hp943409, r := 870094, t := 418166, hrt := by decide, hc1 := Block74240.hc1943409, hpExp := Block74240.hpExp943409, ht := by decide },
  { original := ⟨74381, by norm_num⟩, p := 943429, hp := Block74240.hp943429, r := 379385, t := 326994, hrt := by decide, hc1 := Block74240.hc1943429, hpExp := Block74240.hpExp943429, ht := by decide },
  { original := ⟨74382, by norm_num⟩, p := 943477, hp := Block74240.hp943477, r := 668670, t := 609485, hrt := by decide, hc1 := Block74240.hc1943477, hpExp := Block74240.hpExp943477, ht := by decide },
  { original := ⟨74383, by norm_num⟩, p := 943543, hp := Block74240.hp943543, r := 334825, t := 845228, hrt := by decide, hc1 := Block74240.hc1943543, hpExp := Block74240.hpExp943543, ht := by decide },
  { original := ⟨74384, by norm_num⟩, p := 943543, hp := Block74240.hp943543, r := 401160, t := 681855, hrt := by decide, hc1 := Block74240.hc1943543, hpExp := Block74240.hpExp943543, ht := by decide },
  { original := ⟨74385, by norm_num⟩, p := 943543, hp := Block74240.hp943543, r := 461077, t := 360003, hrt := by decide, hc1 := Block74240.hc1943543, hpExp := Block74240.hpExp943543, ht := by decide },
  { original := ⟨74386, by norm_num⟩, p := 943571, hp := Block74240.hp943571, r := 639171, t := 717278, hrt := by decide, hc1 := Block74240.hc1943571, hpExp := Block74240.hpExp943571, ht := by decide },
  { original := ⟨74387, by norm_num⟩, p := 943589, hp := Block74240.hp943589, r := 265885, t := 502810, hrt := by decide, hc1 := Block74240.hc1943589, hpExp := Block74240.hpExp943589, ht := by decide },
  { original := ⟨74388, by norm_num⟩, p := 943601, hp := Block74240.hp943601, r := 543538, t := 272434, hrt := by decide, hc1 := Block74240.hc1943601, hpExp := Block74240.hpExp943601, ht := by decide },
  { original := ⟨74389, by norm_num⟩, p := 943601, hp := Block74240.hp943601, r := 611713, t := 146396, hrt := by decide, hc1 := Block74240.hc1943601, hpExp := Block74240.hpExp943601, ht := by decide },
  { original := ⟨74390, by norm_num⟩, p := 943601, hp := Block74240.hp943601, r := 710368, t := 524771, hrt := by decide, hc1 := Block74240.hc1943601, hpExp := Block74240.hpExp943601, ht := by decide },
  { original := ⟨74391, by norm_num⟩, p := 943603, hp := Block74240.hp943603, r := 848860, t := 714494, hrt := by decide, hc1 := Block74240.hc1943603, hpExp := Block74240.hpExp943603, ht := by decide },
  { original := ⟨74392, by norm_num⟩, p := 943651, hp := Block74240.hp943651, r := 649534, t := 611159, hrt := by decide, hc1 := Block74240.hc1943651, hpExp := Block74240.hpExp943651, ht := by decide },
  { original := ⟨74393, by norm_num⟩, p := 943729, hp := Block74240.hp943729, r := 803169, t := 938830, hrt := by decide, hc1 := Block74240.hc1943729, hpExp := Block74240.hpExp943729, ht := by decide },
  { original := ⟨74394, by norm_num⟩, p := 943741, hp := Block74240.hp943741, r := 265370, t := 471704, hrt := by decide, hc1 := Block74240.hc1943741, hpExp := Block74240.hpExp943741, ht := by decide },
  { original := ⟨74395, by norm_num⟩, p := 943763, hp := Block74240.hp943763, r := 21779, t := 91311, hrt := by decide, hc1 := Block74240.hc1943763, hpExp := Block74240.hpExp943763, ht := by decide },
  { original := ⟨74396, by norm_num⟩, p := 943769, hp := Block74240.hp943769, r := 293303, t := 865026, hrt := by decide, hc1 := Block74240.hc1943769, hpExp := Block74240.hpExp943769, ht := by decide },
  { original := ⟨74397, by norm_num⟩, p := 943769, hp := Block74240.hp943769, r := 610130, t := 459293, hrt := by decide, hc1 := Block74240.hc1943769, hpExp := Block74240.hpExp943769, ht := by decide },
  { original := ⟨74398, by norm_num⟩, p := 943769, hp := Block74240.hp943769, r := 714882, t := 563219, hrt := by decide, hc1 := Block74240.hc1943769, hpExp := Block74240.hpExp943769, ht := by decide },
  { original := ⟨74399, by norm_num⟩, p := 943777, hp := Block74240.hp943777, r := 12436, t := 719400, hrt := by decide, hc1 := Block74240.hc1943777, hpExp := Block74240.hpExp943777, ht := by decide },
  { original := ⟨74400, by norm_num⟩, p := 943777, hp := Block74240.hp943777, r := 201496, t := 444610, hrt := by decide, hc1 := Block74240.hc1943777, hpExp := Block74240.hpExp943777, ht := by decide },
  { original := ⟨74401, by norm_num⟩, p := 943777, hp := Block74240.hp943777, r := 514153, t := 723544, hrt := by decide, hc1 := Block74240.hc1943777, hpExp := Block74240.hpExp943777, ht := by decide },
  { original := ⟨74402, by norm_num⟩, p := 943781, hp := Block74240.hp943781, r := 218714, t := 689818, hrt := by decide, hc1 := Block74240.hc1943781, hpExp := Block74240.hpExp943781, ht := by decide },
  { original := ⟨74403, by norm_num⟩, p := 943783, hp := Block74240.hp943783, r := 399311, t := 410418, hrt := by decide, hc1 := Block74240.hc1943783, hpExp := Block74240.hpExp943783, ht := by decide },
  { original := ⟨74404, by norm_num⟩, p := 943819, hp := Block74240.hp943819, r := 219258, t := 689320, hrt := by decide, hc1 := Block74240.hc1943819, hpExp := Block74240.hpExp943819, ht := by decide },
  { original := ⟨74405, by norm_num⟩, p := 943819, hp := Block74240.hp943819, r := 584144, t := 8491, hrt := by decide, hc1 := Block74240.hc1943819, hpExp := Block74240.hpExp943819, ht := by decide },
  { original := ⟨74406, by norm_num⟩, p := 943819, hp := Block74240.hp943819, r := 764867, t := 246008, hrt := by decide, hc1 := Block74240.hc1943819, hpExp := Block74240.hpExp943819, ht := by decide },
  { original := ⟨74407, by norm_num⟩, p := 943837, hp := Block74240.hp943837, r := 619139, t := 159302, hrt := by decide, hc1 := Block74240.hc1943837, hpExp := Block74240.hpExp943837, ht := by decide },
  { original := ⟨74408, by norm_num⟩, p := 943841, hp := Block74240.hp943841, r := 615577, t := 663953, hrt := by decide, hc1 := Block74240.hc1943841, hpExp := Block74240.hpExp943841, ht := by decide },
  { original := ⟨74409, by norm_num⟩, p := 943843, hp := Block74240.hp943843, r := 418399, t := 347182, hrt := by decide, hc1 := Block74240.hc1943843, hpExp := Block74240.hpExp943843, ht := by decide },
  { original := ⟨74410, by norm_num⟩, p := 943843, hp := Block74240.hp943843, r := 524063, t := 660006, hrt := by decide, hc1 := Block74240.hc1943843, hpExp := Block74240.hpExp943843, ht := by decide },
  { original := ⟨74411, by norm_num⟩, p := 943843, hp := Block74240.hp943843, r := 624970, t := 880498, hrt := by decide, hc1 := Block74240.hc1943843, hpExp := Block74240.hpExp943843, ht := by decide },
  { original := ⟨74412, by norm_num⟩, p := 943871, hp := Block74240.hp943871, r := 785271, t := 152001, hrt := by decide, hc1 := Block74240.hc1943871, hpExp := Block74240.hpExp943871, ht := by decide },
  { original := ⟨74413, by norm_num⟩, p := 943903, hp := Block74240.hp943903, r := 86195, t := 857810, hrt := by decide, hc1 := Block74240.hc1943903, hpExp := Block74240.hpExp943903, ht := by decide },
  { original := ⟨74414, by norm_num⟩, p := 943909, hp := Block74240.hp943909, r := 621418, t := 785289, hrt := by decide, hc1 := Block74240.hc1943909, hpExp := Block74240.hpExp943909, ht := by decide },
  { original := ⟨74415, by norm_num⟩, p := 943931, hp := Block74240.hp943931, r := 630382, t := 186529, hrt := by decide, hc1 := Block74240.hc1943931, hpExp := Block74240.hpExp943931, ht := by decide },
  { original := ⟨74416, by norm_num⟩, p := 943951, hp := Block74240.hp943951, r := 223143, t := 403911, hrt := by decide, hc1 := Block74240.hc1943951, hpExp := Block74240.hpExp943951, ht := by decide },
  { original := ⟨74417, by norm_num⟩, p := 943967, hp := Block74240.hp943967, r := 362610, t := 26242, hrt := by decide, hc1 := Block74240.hc1943967, hpExp := Block74240.hpExp943967, ht := by decide },
  { original := ⟨74418, by norm_num⟩, p := 944039, hp := Block74240.hp944039, r := 709314, t := 634081, hrt := by decide, hc1 := Block74240.hc1944039, hpExp := Block74240.hpExp944039, ht := by decide },
  { original := ⟨74419, by norm_num⟩, p := 944077, hp := Block74240.hp944077, r := 81801, t := 248771, hrt := by decide, hc1 := Block74240.hc1944077, hpExp := Block74240.hpExp944077, ht := by decide },
  { original := ⟨74420, by norm_num⟩, p := 944137, hp := Block74240.hp944137, r := 429981, t := 282633, hrt := by decide, hc1 := Block74240.hc1944137, hpExp := Block74240.hpExp944137, ht := by decide },
  { original := ⟨74421, by norm_num⟩, p := 944143, hp := Block74240.hp944143, r := 659183, t := 454534, hrt := by decide, hc1 := Block74240.hc1944143, hpExp := Block74240.hpExp944143, ht := by decide },
  { original := ⟨74422, by norm_num⟩, p := 944147, hp := Block74240.hp944147, r := 757289, t := 552783, hrt := by decide, hc1 := Block74240.hc1944147, hpExp := Block74240.hpExp944147, ht := by decide },
  { original := ⟨74423, by norm_num⟩, p := 944149, hp := Block74240.hp944149, r := 597223, t := 665534, hrt := by decide, hc1 := Block74240.hc1944149, hpExp := Block74240.hpExp944149, ht := by decide },
  { original := ⟨74424, by norm_num⟩, p := 944179, hp := Block74240.hp944179, r := 225908, t := 494282, hrt := by decide, hc1 := Block74240.hc1944179, hpExp := Block74240.hpExp944179, ht := by decide },
  { original := ⟨74425, by norm_num⟩, p := 944179, hp := Block74240.hp944179, r := 391608, t := 511193, hrt := by decide, hc1 := Block74240.hc1944179, hpExp := Block74240.hpExp944179, ht := by decide },
  { original := ⟨74426, by norm_num⟩, p := 944179, hp := Block74240.hp944179, r := 655541, t := 882883, hrt := by decide, hc1 := Block74240.hc1944179, hpExp := Block74240.hpExp944179, ht := by decide },
  { original := ⟨74427, by norm_num⟩, p := 944191, hp := Block74240.hp944191, r := 412724, t := 885270, hrt := by decide, hc1 := Block74240.hc1944191, hpExp := Block74240.hpExp944191, ht := by decide },
  { original := ⟨74428, by norm_num⟩, p := 944233, hp := Block74240.hp944233, r := 451732, t := 916852, hrt := by decide, hc1 := Block74240.hc1944233, hpExp := Block74240.hpExp944233, ht := by decide },
  { original := ⟨74429, by norm_num⟩, p := 944257, hp := Block74240.hp944257, r := 185833, t := 235953, hrt := by decide, hc1 := Block74240.hc1944257, hpExp := Block74240.hpExp944257, ht := by decide },
  { original := ⟨74430, by norm_num⟩, p := 944257, hp := Block74240.hp944257, r := 561148, t := 828838, hrt := by decide, hc1 := Block74240.hc1944257, hpExp := Block74240.hpExp944257, ht := by decide },
  { original := ⟨74431, by norm_num⟩, p := 944257, hp := Block74240.hp944257, r := 854692, t := 823723, hrt := by decide, hc1 := Block74240.hc1944257, hpExp := Block74240.hpExp944257, ht := by decide },
  { original := ⟨74432, by norm_num⟩, p := 944261, hp := Block74240.hp944261, r := 24266, t := 339352, hrt := by decide, hc1 := Block74240.hc1944261, hpExp := Block74240.hpExp944261, ht := by decide },
  { original := ⟨74433, by norm_num⟩, p := 944263, hp := Block74240.hp944263, r := 769295, t := 302244, hrt := by decide, hc1 := Block74240.hc1944263, hpExp := Block74240.hpExp944263, ht := by decide },
  { original := ⟨74434, by norm_num⟩, p := 944309, hp := Block74240.hp944309, r := 579092, t := 559852, hrt := by decide, hc1 := Block74240.hc1944309, hpExp := Block74240.hpExp944309, ht := by decide },
  { original := ⟨74435, by norm_num⟩, p := 944329, hp := Block74240.hp944329, r := 500952, t := 74689, hrt := by decide, hc1 := Block74240.hc1944329, hpExp := Block74240.hpExp944329, ht := by decide },
  { original := ⟨74436, by norm_num⟩, p := 944369, hp := Block74240.hp944369, r := 339183, t := 686920, hrt := by decide, hc1 := Block74240.hc1944369, hpExp := Block74240.hpExp944369, ht := by decide },
  { original := ⟨74437, by norm_num⟩, p := 944369, hp := Block74240.hp944369, r := 524582, t := 380669, hrt := by decide, hc1 := Block74240.hc1944369, hpExp := Block74240.hpExp944369, ht := by decide },
  { original := ⟨74438, by norm_num⟩, p := 944369, hp := Block74240.hp944369, r := 688039, t := 821149, hrt := by decide, hc1 := Block74240.hc1944369, hpExp := Block74240.hpExp944369, ht := by decide },
  { original := ⟨74439, by norm_num⟩, p := 944399, hp := Block74240.hp944399, r := 274531, t := 240540, hrt := by decide, hc1 := Block74240.hc1944399, hpExp := Block74240.hpExp944399, ht := by decide },
  { original := ⟨74440, by norm_num⟩, p := 944429, hp := Block74240.hp944429, r := 710588, t := 674343, hrt := by decide, hc1 := Block74240.hc1944429, hpExp := Block74240.hpExp944429, ht := by decide },
  { original := ⟨74441, by norm_num⟩, p := 944431, hp := Block74240.hp944431, r := 462738, t := 686189, hrt := by decide, hc1 := Block74240.hc1944431, hpExp := Block74240.hpExp944431, ht := by decide },
  { original := ⟨74442, by norm_num⟩, p := 944453, hp := Block74240.hp944453, r := 279877, t := 917937, hrt := by decide, hc1 := Block74240.hc1944453, hpExp := Block74240.hpExp944453, ht := by decide },
  { original := ⟨74443, by norm_num⟩, p := 944453, hp := Block74240.hp944453, r := 491310, t := 432771, hrt := by decide, hc1 := Block74240.hc1944453, hpExp := Block74240.hpExp944453, ht := by decide },
  { original := ⟨74444, by norm_num⟩, p := 944453, hp := Block74240.hp944453, r := 903794, t := 538198, hrt := by decide, hc1 := Block74240.hc1944453, hpExp := Block74240.hpExp944453, ht := by decide },
  { original := ⟨74445, by norm_num⟩, p := 944467, hp := Block74240.hp944467, r := 49755, t := 508103, hrt := by decide, hc1 := Block74240.hc1944467, hpExp := Block74240.hpExp944467, ht := by decide },
  { original := ⟨74446, by norm_num⟩, p := 944467, hp := Block74240.hp944467, r := 157174, t := 552194, hrt := by decide, hc1 := Block74240.hc1944467, hpExp := Block74240.hpExp944467, ht := by decide },
  { original := ⟨74447, by norm_num⟩, p := 944467, hp := Block74240.hp944467, r := 197515, t := 828637, hrt := by decide, hc1 := Block74240.hc1944467, hpExp := Block74240.hpExp944467, ht := by decide },
  { original := ⟨74448, by norm_num⟩, p := 944473, hp := Block74240.hp944473, r := 567174, t := 634172, hrt := by decide, hc1 := Block74240.hc1944473, hpExp := Block74240.hpExp944473, ht := by decide },
  { original := ⟨74449, by norm_num⟩, p := 944491, hp := Block74240.hp944491, r := 174634, t := 806798, hrt := by decide, hc1 := Block74240.hc1944491, hpExp := Block74240.hpExp944491, ht := by decide },
  { original := ⟨74450, by norm_num⟩, p := 944519, hp := Block74240.hp944519, r := 48702, t := 631260, hrt := by decide, hc1 := Block74240.hc1944519, hpExp := Block74240.hpExp944519, ht := by decide },
  { original := ⟨74451, by norm_num⟩, p := 944519, hp := Block74240.hp944519, r := 68148, t := 915310, hrt := by decide, hc1 := Block74240.hc1944519, hpExp := Block74240.hpExp944519, ht := by decide },
  { original := ⟨74452, by norm_num⟩, p := 944519, hp := Block74240.hp944519, r := 817426, t := 342468, hrt := by decide, hc1 := Block74240.hc1944519, hpExp := Block74240.hpExp944519, ht := by decide },
  { original := ⟨74453, by norm_num⟩, p := 944521, hp := Block74240.hp944521, r := 467867, t := 665102, hrt := by decide, hc1 := Block74240.hc1944521, hpExp := Block74240.hpExp944521, ht := by decide },
  { original := ⟨74454, by norm_num⟩, p := 944543, hp := Block74240.hp944543, r := 263926, t := 8199, hrt := by decide, hc1 := Block74240.hc1944543, hpExp := Block74240.hpExp944543, ht := by decide },
  { original := ⟨74455, by norm_num⟩, p := 944551, hp := Block74240.hp944551, r := 631206, t := 359748, hrt := by decide, hc1 := Block74240.hc1944551, hpExp := Block74240.hpExp944551, ht := by decide },
  { original := ⟨74456, by norm_num⟩, p := 944561, hp := Block74240.hp944561, r := 648053, t := 646702, hrt := by decide, hc1 := Block74240.hc1944561, hpExp := Block74240.hpExp944561, ht := by decide },
  { original := ⟨74457, by norm_num⟩, p := 944591, hp := Block74240.hp944591, r := 870254, t := 734971, hrt := by decide, hc1 := Block74240.hc1944591, hpExp := Block74240.hpExp944591, ht := by decide },
  { original := ⟨74458, by norm_num⟩, p := 944651, hp := Block74240.hp944651, r := 362306, t := 839854, hrt := by decide, hc1 := Block74240.hc1944651, hpExp := Block74240.hpExp944651, ht := by decide },
  { original := ⟨74459, by norm_num⟩, p := 944677, hp := Block74240.hp944677, r := 469931, t := 709238, hrt := by decide, hc1 := Block74240.hc1944677, hpExp := Block74240.hpExp944677, ht := by decide },
  { original := ⟨74460, by norm_num⟩, p := 944687, hp := Block74240.hp944687, r := 347582, t := 712419, hrt := by decide, hc1 := Block74240.hc1944687, hpExp := Block74240.hpExp944687, ht := by decide },
  { original := ⟨74461, by norm_num⟩, p := 944687, hp := Block74240.hp944687, r := 429241, t := 175480, hrt := by decide, hc1 := Block74240.hc1944687, hpExp := Block74240.hpExp944687, ht := by decide },
  { original := ⟨74462, by norm_num⟩, p := 944687, hp := Block74240.hp944687, r := 934461, t := 56788, hrt := by decide, hc1 := Block74240.hc1944687, hpExp := Block74240.hpExp944687, ht := by decide },
  { original := ⟨74463, by norm_num⟩, p := 944689, hp := Block74240.hp944689, r := 695608, t := 837697, hrt := by decide, hc1 := Block74240.hc1944689, hpExp := Block74240.hpExp944689, ht := by decide },
  { original := ⟨74464, by norm_num⟩, p := 944711, hp := Block74240.hp944711, r := 582310, t := 647297, hrt := by decide, hc1 := Block74240.hc1944711, hpExp := Block74240.hpExp944711, ht := by decide },
  { original := ⟨74465, by norm_num⟩, p := 944711, hp := Block74240.hp944711, r := 700171, t := 144883, hrt := by decide, hc1 := Block74240.hc1944711, hpExp := Block74240.hpExp944711, ht := by decide },
  { original := ⟨74466, by norm_num⟩, p := 944711, hp := Block74240.hp944711, r := 710302, t := 152531, hrt := by decide, hc1 := Block74240.hc1944711, hpExp := Block74240.hpExp944711, ht := by decide },
  { original := ⟨74467, by norm_num⟩, p := 944717, hp := Block74240.hp944717, r := 167124, t := 692872, hrt := by decide, hc1 := Block74240.hc1944717, hpExp := Block74240.hpExp944717, ht := by decide },
  { original := ⟨74468, by norm_num⟩, p := 944717, hp := Block74240.hp944717, r := 211022, t := 281684, hrt := by decide, hc1 := Block74240.hc1944717, hpExp := Block74240.hpExp944717, ht := by decide },
  { original := ⟨74469, by norm_num⟩, p := 944717, hp := Block74240.hp944717, r := 320636, t := 914878, hrt := by decide, hc1 := Block74240.hc1944717, hpExp := Block74240.hpExp944717, ht := by decide },
  { original := ⟨74470, by norm_num⟩, p := 944729, hp := Block74240.hp944729, r := 48232, t := 913249, hrt := by decide, hc1 := Block74240.hc1944729, hpExp := Block74240.hpExp944729, ht := by decide },
  { original := ⟨74471, by norm_num⟩, p := 944729, hp := Block74240.hp944729, r := 162038, t := 139906, hrt := by decide, hc1 := Block74240.hc1944729, hpExp := Block74240.hpExp944729, ht := by decide },
  { original := ⟨74472, by norm_num⟩, p := 944729, hp := Block74240.hp944729, r := 912574, t := 836303, hrt := by decide, hc1 := Block74240.hc1944729, hpExp := Block74240.hpExp944729, ht := by decide },
  { original := ⟨74473, by norm_num⟩, p := 944731, hp := Block74240.hp944731, r := 209904, t := 867616, hrt := by decide, hc1 := Block74240.hc1944731, hpExp := Block74240.hpExp944731, ht := by decide },
  { original := ⟨74474, by norm_num⟩, p := 944803, hp := Block74240.hp944803, r := 831919, t := 717833, hrt := by decide, hc1 := Block74240.hc1944803, hpExp := Block74240.hpExp944803, ht := by decide },
  { original := ⟨74475, by norm_num⟩, p := 944821, hp := Block74240.hp944821, r := 309427, t := 345588, hrt := by decide, hc1 := Block74240.hc1944821, hpExp := Block74240.hpExp944821, ht := by decide },
  { original := ⟨74476, by norm_num⟩, p := 944833, hp := Block74240.hp944833, r := 838366, t := 501556, hrt := by decide, hc1 := Block74240.hc1944833, hpExp := Block74240.hpExp944833, ht := by decide },
  { original := ⟨74477, by norm_num⟩, p := 944857, hp := Block74240.hp944857, r := 718764, t := 793835, hrt := by decide, hc1 := Block74240.hc1944857, hpExp := Block74240.hpExp944857, ht := by decide },
  { original := ⟨74478, by norm_num⟩, p := 944873, hp := Block74240.hp944873, r := 561337, t := 440068, hrt := by decide, hc1 := Block74240.hc1944873, hpExp := Block74240.hpExp944873, ht := by decide },
  { original := ⟨74479, by norm_num⟩, p := 944873, hp := Block74240.hp944873, r := 827055, t := 606810, hrt := by decide, hc1 := Block74240.hc1944873, hpExp := Block74240.hpExp944873, ht := by decide },
  { original := ⟨74480, by norm_num⟩, p := 944873, hp := Block74240.hp944873, r := 943451, t := 842868, hrt := by decide, hc1 := Block74240.hc1944873, hpExp := Block74240.hpExp944873, ht := by decide },
  { original := ⟨74481, by norm_num⟩, p := 944893, hp := Block74240.hp944893, r := 401639, t := 796521, hrt := by decide, hc1 := Block74240.hc1944893, hpExp := Block74240.hpExp944893, ht := by decide },
  { original := ⟨74482, by norm_num⟩, p := 944897, hp := Block74240.hp944897, r := 87909, t := 487384, hrt := by decide, hc1 := Block74240.hc1944897, hpExp := Block74240.hpExp944897, ht := by decide },
  { original := ⟨74483, by norm_num⟩, p := 944897, hp := Block74240.hp944897, r := 248157, t := 802092, hrt := by decide, hc1 := Block74240.hc1944897, hpExp := Block74240.hpExp944897, ht := by decide },
  { original := ⟨74484, by norm_num⟩, p := 944897, hp := Block74240.hp944897, r := 848866, t := 600318, hrt := by decide, hc1 := Block74240.hc1944897, hpExp := Block74240.hpExp944897, ht := by decide },
  { original := ⟨74485, by norm_num⟩, p := 944899, hp := Block74240.hp944899, r := 96498, t := 274780, hrt := by decide, hc1 := Block74240.hc1944899, hpExp := Block74240.hpExp944899, ht := by decide },
  { original := ⟨74486, by norm_num⟩, p := 944899, hp := Block74240.hp944899, r := 157796, t := 14789, hrt := by decide, hc1 := Block74240.hc1944899, hpExp := Block74240.hpExp944899, ht := by decide },
  { original := ⟨74487, by norm_num⟩, p := 944899, hp := Block74240.hp944899, r := 740588, t := 655330, hrt := by decide, hc1 := Block74240.hc1944899, hpExp := Block74240.hpExp944899, ht := by decide },
  { original := ⟨74488, by norm_num⟩, p := 944929, hp := Block74240.hp944929, r := 205555, t := 612881, hrt := by decide, hc1 := Block74240.hc1944929, hpExp := Block74240.hpExp944929, ht := by decide },
  { original := ⟨74489, by norm_num⟩, p := 944953, hp := Block74240.hp944953, r := 42466, t := 807181, hrt := by decide, hc1 := Block74240.hc1944953, hpExp := Block74240.hpExp944953, ht := by decide },
  { original := ⟨74490, by norm_num⟩, p := 944963, hp := Block74240.hp944963, r := 659758, t := 7477, hrt := by decide, hc1 := Block74240.hc1944963, hpExp := Block74240.hpExp944963, ht := by decide },
  { original := ⟨74491, by norm_num⟩, p := 944987, hp := Block74240.hp944987, r := 751661, t := 755839, hrt := by decide, hc1 := Block74240.hc1944987, hpExp := Block74240.hpExp944987, ht := by decide },
  { original := ⟨74492, by norm_num⟩, p := 945089, hp := Block74240.hp945089, r := 81966, t := 462263, hrt := by decide, hc1 := Block74240.hc1945089, hpExp := Block74240.hpExp945089, ht := by decide },
  { original := ⟨74493, by norm_num⟩, p := 945103, hp := Block74240.hp945103, r := 579677, t := 607537, hrt := by decide, hc1 := Block74240.hc1945103, hpExp := Block74240.hpExp945103, ht := by decide },
  { original := ⟨74494, by norm_num⟩, p := 945151, hp := Block74240.hp945151, r := 582118, t := 643651, hrt := by decide, hc1 := Block74240.hc1945151, hpExp := Block74240.hpExp945151, ht := by decide },
  { original := ⟨74495, by norm_num⟩, p := 945151, hp := Block74240.hp945151, r := 712735, t := 760104, hrt := by decide, hc1 := Block74240.hc1945151, hpExp := Block74240.hpExp945151, ht := by decide },
  { original := ⟨74496, by norm_num⟩, p := 945151, hp := Block74240.hp945151, r := 753748, t := 486547, hrt := by decide, hc1 := Block74240.hc1945151, hpExp := Block74240.hpExp945151, ht := by decide },
  { original := ⟨74497, by norm_num⟩, p := 945211, hp := Block74240.hp945211, r := 12173, t := 590975, hrt := by decide, hc1 := Block74240.hc1945211, hpExp := Block74240.hpExp945211, ht := by decide },
  { original := ⟨74498, by norm_num⟩, p := 945211, hp := Block74240.hp945211, r := 128621, t := 161032, hrt := by decide, hc1 := Block74240.hc1945211, hpExp := Block74240.hpExp945211, ht := by decide },
  { original := ⟨74499, by norm_num⟩, p := 945211, hp := Block74240.hp945211, r := 259450, t := 193204, hrt := by decide, hc1 := Block74240.hc1945211, hpExp := Block74240.hpExp945211, ht := by decide },
  { original := ⟨74500, by norm_num⟩, p := 945227, hp := Block74240.hp945227, r := 703487, t := 356904, hrt := by decide, hc1 := Block74240.hc1945227, hpExp := Block74240.hpExp945227, ht := by decide },
  { original := ⟨74501, by norm_num⟩, p := 945233, hp := Block74240.hp945233, r := 829265, t := 281294, hrt := by decide, hc1 := Block74240.hc1945233, hpExp := Block74240.hpExp945233, ht := by decide },
  { original := ⟨74502, by norm_num⟩, p := 945289, hp := Block74240.hp945289, r := 773934, t := 306090, hrt := by decide, hc1 := Block74240.hc1945289, hpExp := Block74240.hpExp945289, ht := by decide },
  { original := ⟨74503, by norm_num⟩, p := 945293, hp := Block74240.hp945293, r := 60566, t := 735440, hrt := by decide, hc1 := Block74240.hc1945293, hpExp := Block74240.hpExp945293, ht := by decide },
  { original := ⟨74504, by norm_num⟩, p := 945331, hp := Block74240.hp945331, r := 5755, t := 378349, hrt := by decide, hc1 := Block74240.hc1945331, hpExp := Block74240.hpExp945331, ht := by decide },
  { original := ⟨74505, by norm_num⟩, p := 945359, hp := Block74240.hp945359, r := 353017, t := 550617, hrt := by decide, hc1 := Block74240.hc1945359, hpExp := Block74240.hpExp945359, ht := by decide },
  { original := ⟨74506, by norm_num⟩, p := 945377, hp := Block74240.hp945377, r := 252056, t := 246265, hrt := by decide, hc1 := Block74240.hc1945377, hpExp := Block74240.hpExp945377, ht := by decide },
  { original := ⟨74507, by norm_num⟩, p := 945389, hp := Block74240.hp945389, r := 591686, t := 530866, hrt := by decide, hc1 := Block74240.hc1945389, hpExp := Block74240.hpExp945389, ht := by decide },
  { original := ⟨74508, by norm_num⟩, p := 945391, hp := Block74240.hp945391, r := 197365, t := 330728, hrt := by decide, hc1 := Block74240.hc1945391, hpExp := Block74240.hpExp945391, ht := by decide },
  { original := ⟨74509, by norm_num⟩, p := 945397, hp := Block74240.hp945397, r := 74986, t := 54471, hrt := by decide, hc1 := Block74240.hc1945397, hpExp := Block74240.hpExp945397, ht := by decide },
  { original := ⟨74510, by norm_num⟩, p := 945409, hp := Block74240.hp945409, r := 478424, t := 588382, hrt := by decide, hc1 := Block74240.hc1945409, hpExp := Block74240.hpExp945409, ht := by decide },
  { original := ⟨74511, by norm_num⟩, p := 945473, hp := Block74240.hp945473, r := 60188, t := 415681, hrt := by decide, hc1 := Block74240.hc1945473, hpExp := Block74240.hpExp945473, ht := by decide },
  { original := ⟨74512, by norm_num⟩, p := 945473, hp := Block74240.hp945473, r := 182545, t := 682071, hrt := by decide, hc1 := Block74240.hc1945473, hpExp := Block74240.hpExp945473, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime74240 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert74240 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert74240_original : CertSeq 74240 cert74240 := by intro i; fin_cases i <;> rfl

theorem cert74240_rawRoot (i : Fin 256) : rawEval (cert74240 i).p (cert74240 i).r = 0 := by
  exact cert_rawRoot (cert74240 i)

@[simp] theorem prime74240_absNorm (i : Fin 256) :
    (prime74240 i).asIdeal.absNorm = (cert74240 i).p := by
  simp [prime74240]

@[simp] theorem prime74240_inertiaDeg (i : Fin 256) :
    (prime74240 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime74240]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert74240_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert74240_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime74240_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime74240_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
