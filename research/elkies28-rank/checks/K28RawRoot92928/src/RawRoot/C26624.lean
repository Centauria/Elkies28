import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block26624
theorem hp308249 : Nat.Prime 308249 := by norm_num
theorem hc1308249 : (K28Cubic.c1 : ZMod 308249) ≠ 0 := by decide
theorem hpExp308249 : ¬ 308249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308263 : Nat.Prime 308263 := by norm_num
theorem hc1308263 : (K28Cubic.c1 : ZMod 308263) ≠ 0 := by decide
theorem hpExp308263 : ¬ 308263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308291 : Nat.Prime 308291 := by norm_num
theorem hc1308291 : (K28Cubic.c1 : ZMod 308291) ≠ 0 := by decide
theorem hpExp308291 : ¬ 308291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308303 : Nat.Prime 308303 := by norm_num
theorem hc1308303 : (K28Cubic.c1 : ZMod 308303) ≠ 0 := by decide
theorem hpExp308303 : ¬ 308303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308309 : Nat.Prime 308309 := by norm_num
theorem hc1308309 : (K28Cubic.c1 : ZMod 308309) ≠ 0 := by decide
theorem hpExp308309 : ¬ 308309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308323 : Nat.Prime 308323 := by norm_num
theorem hc1308323 : (K28Cubic.c1 : ZMod 308323) ≠ 0 := by decide
theorem hpExp308323 : ¬ 308323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308327 : Nat.Prime 308327 := by norm_num
theorem hc1308327 : (K28Cubic.c1 : ZMod 308327) ≠ 0 := by decide
theorem hpExp308327 : ¬ 308327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308333 : Nat.Prime 308333 := by norm_num
theorem hc1308333 : (K28Cubic.c1 : ZMod 308333) ≠ 0 := by decide
theorem hpExp308333 : ¬ 308333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308359 : Nat.Prime 308359 := by norm_num
theorem hc1308359 : (K28Cubic.c1 : ZMod 308359) ≠ 0 := by decide
theorem hpExp308359 : ¬ 308359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308383 : Nat.Prime 308383 := by norm_num
theorem hc1308383 : (K28Cubic.c1 : ZMod 308383) ≠ 0 := by decide
theorem hpExp308383 : ¬ 308383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308411 : Nat.Prime 308411 := by norm_num
theorem hc1308411 : (K28Cubic.c1 : ZMod 308411) ≠ 0 := by decide
theorem hpExp308411 : ¬ 308411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308437 : Nat.Prime 308437 := by norm_num
theorem hc1308437 : (K28Cubic.c1 : ZMod 308437) ≠ 0 := by decide
theorem hpExp308437 : ¬ 308437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308447 : Nat.Prime 308447 := by norm_num
theorem hc1308447 : (K28Cubic.c1 : ZMod 308447) ≠ 0 := by decide
theorem hpExp308447 : ¬ 308447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308467 : Nat.Prime 308467 := by norm_num
theorem hc1308467 : (K28Cubic.c1 : ZMod 308467) ≠ 0 := by decide
theorem hpExp308467 : ¬ 308467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308489 : Nat.Prime 308489 := by norm_num
theorem hc1308489 : (K28Cubic.c1 : ZMod 308489) ≠ 0 := by decide
theorem hpExp308489 : ¬ 308489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308509 : Nat.Prime 308509 := by norm_num
theorem hc1308509 : (K28Cubic.c1 : ZMod 308509) ≠ 0 := by decide
theorem hpExp308509 : ¬ 308509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308519 : Nat.Prime 308519 := by norm_num
theorem hc1308519 : (K28Cubic.c1 : ZMod 308519) ≠ 0 := by decide
theorem hpExp308519 : ¬ 308519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308521 : Nat.Prime 308521 := by norm_num
theorem hc1308521 : (K28Cubic.c1 : ZMod 308521) ≠ 0 := by decide
theorem hpExp308521 : ¬ 308521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308527 : Nat.Prime 308527 := by norm_num
theorem hc1308527 : (K28Cubic.c1 : ZMod 308527) ≠ 0 := by decide
theorem hpExp308527 : ¬ 308527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308537 : Nat.Prime 308537 := by norm_num
theorem hc1308537 : (K28Cubic.c1 : ZMod 308537) ≠ 0 := by decide
theorem hpExp308537 : ¬ 308537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308551 : Nat.Prime 308551 := by norm_num
theorem hc1308551 : (K28Cubic.c1 : ZMod 308551) ≠ 0 := by decide
theorem hpExp308551 : ¬ 308551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308569 : Nat.Prime 308569 := by norm_num
theorem hc1308569 : (K28Cubic.c1 : ZMod 308569) ≠ 0 := by decide
theorem hpExp308569 : ¬ 308569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308573 : Nat.Prime 308573 := by norm_num
theorem hc1308573 : (K28Cubic.c1 : ZMod 308573) ≠ 0 := by decide
theorem hpExp308573 : ¬ 308573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308587 : Nat.Prime 308587 := by norm_num
theorem hc1308587 : (K28Cubic.c1 : ZMod 308587) ≠ 0 := by decide
theorem hpExp308587 : ¬ 308587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308597 : Nat.Prime 308597 := by norm_num
theorem hc1308597 : (K28Cubic.c1 : ZMod 308597) ≠ 0 := by decide
theorem hpExp308597 : ¬ 308597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308621 : Nat.Prime 308621 := by norm_num
theorem hc1308621 : (K28Cubic.c1 : ZMod 308621) ≠ 0 := by decide
theorem hpExp308621 : ¬ 308621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308641 : Nat.Prime 308641 := by norm_num
theorem hc1308641 : (K28Cubic.c1 : ZMod 308641) ≠ 0 := by decide
theorem hpExp308641 : ¬ 308641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308681 : Nat.Prime 308681 := by norm_num
theorem hc1308681 : (K28Cubic.c1 : ZMod 308681) ≠ 0 := by decide
theorem hpExp308681 : ¬ 308681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308713 : Nat.Prime 308713 := by norm_num
theorem hc1308713 : (K28Cubic.c1 : ZMod 308713) ≠ 0 := by decide
theorem hpExp308713 : ¬ 308713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308723 : Nat.Prime 308723 := by norm_num
theorem hc1308723 : (K28Cubic.c1 : ZMod 308723) ≠ 0 := by decide
theorem hpExp308723 : ¬ 308723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308761 : Nat.Prime 308761 := by norm_num
theorem hc1308761 : (K28Cubic.c1 : ZMod 308761) ≠ 0 := by decide
theorem hpExp308761 : ¬ 308761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308773 : Nat.Prime 308773 := by norm_num
theorem hc1308773 : (K28Cubic.c1 : ZMod 308773) ≠ 0 := by decide
theorem hpExp308773 : ¬ 308773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308801 : Nat.Prime 308801 := by norm_num
theorem hc1308801 : (K28Cubic.c1 : ZMod 308801) ≠ 0 := by decide
theorem hpExp308801 : ¬ 308801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308849 : Nat.Prime 308849 := by norm_num
theorem hc1308849 : (K28Cubic.c1 : ZMod 308849) ≠ 0 := by decide
theorem hpExp308849 : ¬ 308849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308851 : Nat.Prime 308851 := by norm_num
theorem hc1308851 : (K28Cubic.c1 : ZMod 308851) ≠ 0 := by decide
theorem hpExp308851 : ¬ 308851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308887 : Nat.Prime 308887 := by norm_num
theorem hc1308887 : (K28Cubic.c1 : ZMod 308887) ≠ 0 := by decide
theorem hpExp308887 : ¬ 308887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308899 : Nat.Prime 308899 := by norm_num
theorem hc1308899 : (K28Cubic.c1 : ZMod 308899) ≠ 0 := by decide
theorem hpExp308899 : ¬ 308899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308927 : Nat.Prime 308927 := by norm_num
theorem hc1308927 : (K28Cubic.c1 : ZMod 308927) ≠ 0 := by decide
theorem hpExp308927 : ¬ 308927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308929 : Nat.Prime 308929 := by norm_num
theorem hc1308929 : (K28Cubic.c1 : ZMod 308929) ≠ 0 := by decide
theorem hpExp308929 : ¬ 308929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308933 : Nat.Prime 308933 := by norm_num
theorem hc1308933 : (K28Cubic.c1 : ZMod 308933) ≠ 0 := by decide
theorem hpExp308933 : ¬ 308933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308951 : Nat.Prime 308951 := by norm_num
theorem hc1308951 : (K28Cubic.c1 : ZMod 308951) ≠ 0 := by decide
theorem hpExp308951 : ¬ 308951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308989 : Nat.Prime 308989 := by norm_num
theorem hc1308989 : (K28Cubic.c1 : ZMod 308989) ≠ 0 := by decide
theorem hpExp308989 : ¬ 308989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp308999 : Nat.Prime 308999 := by norm_num
theorem hc1308999 : (K28Cubic.c1 : ZMod 308999) ≠ 0 := by decide
theorem hpExp308999 : ¬ 308999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 308999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309007 : Nat.Prime 309007 := by norm_num
theorem hc1309007 : (K28Cubic.c1 : ZMod 309007) ≠ 0 := by decide
theorem hpExp309007 : ¬ 309007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309011 : Nat.Prime 309011 := by norm_num
theorem hc1309011 : (K28Cubic.c1 : ZMod 309011) ≠ 0 := by decide
theorem hpExp309011 : ¬ 309011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309013 : Nat.Prime 309013 := by norm_num
theorem hc1309013 : (K28Cubic.c1 : ZMod 309013) ≠ 0 := by decide
theorem hpExp309013 : ¬ 309013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309031 : Nat.Prime 309031 := by norm_num
theorem hc1309031 : (K28Cubic.c1 : ZMod 309031) ≠ 0 := by decide
theorem hpExp309031 : ¬ 309031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309059 : Nat.Prime 309059 := by norm_num
theorem hc1309059 : (K28Cubic.c1 : ZMod 309059) ≠ 0 := by decide
theorem hpExp309059 : ¬ 309059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309079 : Nat.Prime 309079 := by norm_num
theorem hc1309079 : (K28Cubic.c1 : ZMod 309079) ≠ 0 := by decide
theorem hpExp309079 : ¬ 309079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309091 : Nat.Prime 309091 := by norm_num
theorem hc1309091 : (K28Cubic.c1 : ZMod 309091) ≠ 0 := by decide
theorem hpExp309091 : ¬ 309091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309107 : Nat.Prime 309107 := by norm_num
theorem hc1309107 : (K28Cubic.c1 : ZMod 309107) ≠ 0 := by decide
theorem hpExp309107 : ¬ 309107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309109 : Nat.Prime 309109 := by norm_num
theorem hc1309109 : (K28Cubic.c1 : ZMod 309109) ≠ 0 := by decide
theorem hpExp309109 : ¬ 309109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309121 : Nat.Prime 309121 := by norm_num
theorem hc1309121 : (K28Cubic.c1 : ZMod 309121) ≠ 0 := by decide
theorem hpExp309121 : ¬ 309121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309131 : Nat.Prime 309131 := by norm_num
theorem hc1309131 : (K28Cubic.c1 : ZMod 309131) ≠ 0 := by decide
theorem hpExp309131 : ¬ 309131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309137 : Nat.Prime 309137 := by norm_num
theorem hc1309137 : (K28Cubic.c1 : ZMod 309137) ≠ 0 := by decide
theorem hpExp309137 : ¬ 309137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309157 : Nat.Prime 309157 := by norm_num
theorem hc1309157 : (K28Cubic.c1 : ZMod 309157) ≠ 0 := by decide
theorem hpExp309157 : ¬ 309157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309167 : Nat.Prime 309167 := by norm_num
theorem hc1309167 : (K28Cubic.c1 : ZMod 309167) ≠ 0 := by decide
theorem hpExp309167 : ¬ 309167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309173 : Nat.Prime 309173 := by norm_num
theorem hc1309173 : (K28Cubic.c1 : ZMod 309173) ≠ 0 := by decide
theorem hpExp309173 : ¬ 309173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309223 : Nat.Prime 309223 := by norm_num
theorem hc1309223 : (K28Cubic.c1 : ZMod 309223) ≠ 0 := by decide
theorem hpExp309223 : ¬ 309223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309241 : Nat.Prime 309241 := by norm_num
theorem hc1309241 : (K28Cubic.c1 : ZMod 309241) ≠ 0 := by decide
theorem hpExp309241 : ¬ 309241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309251 : Nat.Prime 309251 := by norm_num
theorem hc1309251 : (K28Cubic.c1 : ZMod 309251) ≠ 0 := by decide
theorem hpExp309251 : ¬ 309251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309269 : Nat.Prime 309269 := by norm_num
theorem hc1309269 : (K28Cubic.c1 : ZMod 309269) ≠ 0 := by decide
theorem hpExp309269 : ¬ 309269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309277 : Nat.Prime 309277 := by norm_num
theorem hc1309277 : (K28Cubic.c1 : ZMod 309277) ≠ 0 := by decide
theorem hpExp309277 : ¬ 309277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309293 : Nat.Prime 309293 := by norm_num
theorem hc1309293 : (K28Cubic.c1 : ZMod 309293) ≠ 0 := by decide
theorem hpExp309293 : ¬ 309293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309313 : Nat.Prime 309313 := by norm_num
theorem hc1309313 : (K28Cubic.c1 : ZMod 309313) ≠ 0 := by decide
theorem hpExp309313 : ¬ 309313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309317 : Nat.Prime 309317 := by norm_num
theorem hc1309317 : (K28Cubic.c1 : ZMod 309317) ≠ 0 := by decide
theorem hpExp309317 : ¬ 309317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309359 : Nat.Prime 309359 := by norm_num
theorem hc1309359 : (K28Cubic.c1 : ZMod 309359) ≠ 0 := by decide
theorem hpExp309359 : ¬ 309359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309391 : Nat.Prime 309391 := by norm_num
theorem hc1309391 : (K28Cubic.c1 : ZMod 309391) ≠ 0 := by decide
theorem hpExp309391 : ¬ 309391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309437 : Nat.Prime 309437 := by norm_num
theorem hc1309437 : (K28Cubic.c1 : ZMod 309437) ≠ 0 := by decide
theorem hpExp309437 : ¬ 309437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309457 : Nat.Prime 309457 := by norm_num
theorem hc1309457 : (K28Cubic.c1 : ZMod 309457) ≠ 0 := by decide
theorem hpExp309457 : ¬ 309457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309461 : Nat.Prime 309461 := by norm_num
theorem hc1309461 : (K28Cubic.c1 : ZMod 309461) ≠ 0 := by decide
theorem hpExp309461 : ¬ 309461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309479 : Nat.Prime 309479 := by norm_num
theorem hc1309479 : (K28Cubic.c1 : ZMod 309479) ≠ 0 := by decide
theorem hpExp309479 : ¬ 309479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309541 : Nat.Prime 309541 := by norm_num
theorem hc1309541 : (K28Cubic.c1 : ZMod 309541) ≠ 0 := by decide
theorem hpExp309541 : ¬ 309541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309559 : Nat.Prime 309559 := by norm_num
theorem hc1309559 : (K28Cubic.c1 : ZMod 309559) ≠ 0 := by decide
theorem hpExp309559 : ¬ 309559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309571 : Nat.Prime 309571 := by norm_num
theorem hc1309571 : (K28Cubic.c1 : ZMod 309571) ≠ 0 := by decide
theorem hpExp309571 : ¬ 309571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309599 : Nat.Prime 309599 := by norm_num
theorem hc1309599 : (K28Cubic.c1 : ZMod 309599) ≠ 0 := by decide
theorem hpExp309599 : ¬ 309599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309623 : Nat.Prime 309623 := by norm_num
theorem hc1309623 : (K28Cubic.c1 : ZMod 309623) ≠ 0 := by decide
theorem hpExp309623 : ¬ 309623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309629 : Nat.Prime 309629 := by norm_num
theorem hc1309629 : (K28Cubic.c1 : ZMod 309629) ≠ 0 := by decide
theorem hpExp309629 : ¬ 309629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309637 : Nat.Prime 309637 := by norm_num
theorem hc1309637 : (K28Cubic.c1 : ZMod 309637) ≠ 0 := by decide
theorem hpExp309637 : ¬ 309637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309667 : Nat.Prime 309667 := by norm_num
theorem hc1309667 : (K28Cubic.c1 : ZMod 309667) ≠ 0 := by decide
theorem hpExp309667 : ¬ 309667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309707 : Nat.Prime 309707 := by norm_num
theorem hc1309707 : (K28Cubic.c1 : ZMod 309707) ≠ 0 := by decide
theorem hpExp309707 : ¬ 309707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309713 : Nat.Prime 309713 := by norm_num
theorem hc1309713 : (K28Cubic.c1 : ZMod 309713) ≠ 0 := by decide
theorem hpExp309713 : ¬ 309713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309737 : Nat.Prime 309737 := by norm_num
theorem hc1309737 : (K28Cubic.c1 : ZMod 309737) ≠ 0 := by decide
theorem hpExp309737 : ¬ 309737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309779 : Nat.Prime 309779 := by norm_num
theorem hc1309779 : (K28Cubic.c1 : ZMod 309779) ≠ 0 := by decide
theorem hpExp309779 : ¬ 309779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309781 : Nat.Prime 309781 := by norm_num
theorem hc1309781 : (K28Cubic.c1 : ZMod 309781) ≠ 0 := by decide
theorem hpExp309781 : ¬ 309781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309811 : Nat.Prime 309811 := by norm_num
theorem hc1309811 : (K28Cubic.c1 : ZMod 309811) ≠ 0 := by decide
theorem hpExp309811 : ¬ 309811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309823 : Nat.Prime 309823 := by norm_num
theorem hc1309823 : (K28Cubic.c1 : ZMod 309823) ≠ 0 := by decide
theorem hpExp309823 : ¬ 309823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309851 : Nat.Prime 309851 := by norm_num
theorem hc1309851 : (K28Cubic.c1 : ZMod 309851) ≠ 0 := by decide
theorem hpExp309851 : ¬ 309851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309853 : Nat.Prime 309853 := by norm_num
theorem hc1309853 : (K28Cubic.c1 : ZMod 309853) ≠ 0 := by decide
theorem hpExp309853 : ¬ 309853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309857 : Nat.Prime 309857 := by norm_num
theorem hc1309857 : (K28Cubic.c1 : ZMod 309857) ≠ 0 := by decide
theorem hpExp309857 : ¬ 309857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309877 : Nat.Prime 309877 := by norm_num
theorem hc1309877 : (K28Cubic.c1 : ZMod 309877) ≠ 0 := by decide
theorem hpExp309877 : ¬ 309877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309899 : Nat.Prime 309899 := by norm_num
theorem hc1309899 : (K28Cubic.c1 : ZMod 309899) ≠ 0 := by decide
theorem hpExp309899 : ¬ 309899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309931 : Nat.Prime 309931 := by norm_num
theorem hc1309931 : (K28Cubic.c1 : ZMod 309931) ≠ 0 := by decide
theorem hpExp309931 : ¬ 309931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309937 : Nat.Prime 309937 := by norm_num
theorem hc1309937 : (K28Cubic.c1 : ZMod 309937) ≠ 0 := by decide
theorem hpExp309937 : ¬ 309937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309977 : Nat.Prime 309977 := by norm_num
theorem hc1309977 : (K28Cubic.c1 : ZMod 309977) ≠ 0 := by decide
theorem hpExp309977 : ¬ 309977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp309989 : Nat.Prime 309989 := by norm_num
theorem hc1309989 : (K28Cubic.c1 : ZMod 309989) ≠ 0 := by decide
theorem hpExp309989 : ¬ 309989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 309989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310027 : Nat.Prime 310027 := by norm_num
theorem hc1310027 : (K28Cubic.c1 : ZMod 310027) ≠ 0 := by decide
theorem hpExp310027 : ¬ 310027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310043 : Nat.Prime 310043 := by norm_num
theorem hc1310043 : (K28Cubic.c1 : ZMod 310043) ≠ 0 := by decide
theorem hpExp310043 : ¬ 310043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310049 : Nat.Prime 310049 := by norm_num
theorem hc1310049 : (K28Cubic.c1 : ZMod 310049) ≠ 0 := by decide
theorem hpExp310049 : ¬ 310049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310081 : Nat.Prime 310081 := by norm_num
theorem hc1310081 : (K28Cubic.c1 : ZMod 310081) ≠ 0 := by decide
theorem hpExp310081 : ¬ 310081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310087 : Nat.Prime 310087 := by norm_num
theorem hc1310087 : (K28Cubic.c1 : ZMod 310087) ≠ 0 := by decide
theorem hpExp310087 : ¬ 310087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310091 : Nat.Prime 310091 := by norm_num
theorem hc1310091 : (K28Cubic.c1 : ZMod 310091) ≠ 0 := by decide
theorem hpExp310091 : ¬ 310091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310117 : Nat.Prime 310117 := by norm_num
theorem hc1310117 : (K28Cubic.c1 : ZMod 310117) ≠ 0 := by decide
theorem hpExp310117 : ¬ 310117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310169 : Nat.Prime 310169 := by norm_num
theorem hc1310169 : (K28Cubic.c1 : ZMod 310169) ≠ 0 := by decide
theorem hpExp310169 : ¬ 310169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310181 : Nat.Prime 310181 := by norm_num
theorem hc1310181 : (K28Cubic.c1 : ZMod 310181) ≠ 0 := by decide
theorem hpExp310181 : ¬ 310181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310187 : Nat.Prime 310187 := by norm_num
theorem hc1310187 : (K28Cubic.c1 : ZMod 310187) ≠ 0 := by decide
theorem hpExp310187 : ¬ 310187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310223 : Nat.Prime 310223 := by norm_num
theorem hc1310223 : (K28Cubic.c1 : ZMod 310223) ≠ 0 := by decide
theorem hpExp310223 : ¬ 310223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310229 : Nat.Prime 310229 := by norm_num
theorem hc1310229 : (K28Cubic.c1 : ZMod 310229) ≠ 0 := by decide
theorem hpExp310229 : ¬ 310229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310231 : Nat.Prime 310231 := by norm_num
theorem hc1310231 : (K28Cubic.c1 : ZMod 310231) ≠ 0 := by decide
theorem hpExp310231 : ¬ 310231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310237 : Nat.Prime 310237 := by norm_num
theorem hc1310237 : (K28Cubic.c1 : ZMod 310237) ≠ 0 := by decide
theorem hpExp310237 : ¬ 310237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310273 : Nat.Prime 310273 := by norm_num
theorem hc1310273 : (K28Cubic.c1 : ZMod 310273) ≠ 0 := by decide
theorem hpExp310273 : ¬ 310273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310283 : Nat.Prime 310283 := by norm_num
theorem hc1310283 : (K28Cubic.c1 : ZMod 310283) ≠ 0 := by decide
theorem hpExp310283 : ¬ 310283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310291 : Nat.Prime 310291 := by norm_num
theorem hc1310291 : (K28Cubic.c1 : ZMod 310291) ≠ 0 := by decide
theorem hpExp310291 : ¬ 310291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310313 : Nat.Prime 310313 := by norm_num
theorem hc1310313 : (K28Cubic.c1 : ZMod 310313) ≠ 0 := by decide
theorem hpExp310313 : ¬ 310313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310333 : Nat.Prime 310333 := by norm_num
theorem hc1310333 : (K28Cubic.c1 : ZMod 310333) ≠ 0 := by decide
theorem hpExp310333 : ¬ 310333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310357 : Nat.Prime 310357 := by norm_num
theorem hc1310357 : (K28Cubic.c1 : ZMod 310357) ≠ 0 := by decide
theorem hpExp310357 : ¬ 310357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310361 : Nat.Prime 310361 := by norm_num
theorem hc1310361 : (K28Cubic.c1 : ZMod 310361) ≠ 0 := by decide
theorem hpExp310361 : ¬ 310361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310379 : Nat.Prime 310379 := by norm_num
theorem hc1310379 : (K28Cubic.c1 : ZMod 310379) ≠ 0 := by decide
theorem hpExp310379 : ¬ 310379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310423 : Nat.Prime 310423 := by norm_num
theorem hc1310423 : (K28Cubic.c1 : ZMod 310423) ≠ 0 := by decide
theorem hpExp310423 : ¬ 310423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310433 : Nat.Prime 310433 := by norm_num
theorem hc1310433 : (K28Cubic.c1 : ZMod 310433) ≠ 0 := by decide
theorem hpExp310433 : ¬ 310433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310439 : Nat.Prime 310439 := by norm_num
theorem hc1310439 : (K28Cubic.c1 : ZMod 310439) ≠ 0 := by decide
theorem hpExp310439 : ¬ 310439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310463 : Nat.Prime 310463 := by norm_num
theorem hc1310463 : (K28Cubic.c1 : ZMod 310463) ≠ 0 := by decide
theorem hpExp310463 : ¬ 310463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310489 : Nat.Prime 310489 := by norm_num
theorem hc1310489 : (K28Cubic.c1 : ZMod 310489) ≠ 0 := by decide
theorem hpExp310489 : ¬ 310489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310511 : Nat.Prime 310511 := by norm_num
theorem hc1310511 : (K28Cubic.c1 : ZMod 310511) ≠ 0 := by decide
theorem hpExp310511 : ¬ 310511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310547 : Nat.Prime 310547 := by norm_num
theorem hc1310547 : (K28Cubic.c1 : ZMod 310547) ≠ 0 := by decide
theorem hpExp310547 : ¬ 310547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310553 : Nat.Prime 310553 := by norm_num
theorem hc1310553 : (K28Cubic.c1 : ZMod 310553) ≠ 0 := by decide
theorem hpExp310553 : ¬ 310553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310559 : Nat.Prime 310559 := by norm_num
theorem hc1310559 : (K28Cubic.c1 : ZMod 310559) ≠ 0 := by decide
theorem hpExp310559 : ¬ 310559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310571 : Nat.Prime 310571 := by norm_num
theorem hc1310571 : (K28Cubic.c1 : ZMod 310571) ≠ 0 := by decide
theorem hpExp310571 : ¬ 310571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310627 : Nat.Prime 310627 := by norm_num
theorem hc1310627 : (K28Cubic.c1 : ZMod 310627) ≠ 0 := by decide
theorem hpExp310627 : ¬ 310627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310643 : Nat.Prime 310643 := by norm_num
theorem hc1310643 : (K28Cubic.c1 : ZMod 310643) ≠ 0 := by decide
theorem hpExp310643 : ¬ 310643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310663 : Nat.Prime 310663 := by norm_num
theorem hc1310663 : (K28Cubic.c1 : ZMod 310663) ≠ 0 := by decide
theorem hpExp310663 : ¬ 310663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310693 : Nat.Prime 310693 := by norm_num
theorem hc1310693 : (K28Cubic.c1 : ZMod 310693) ≠ 0 := by decide
theorem hpExp310693 : ¬ 310693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310711 : Nat.Prime 310711 := by norm_num
theorem hc1310711 : (K28Cubic.c1 : ZMod 310711) ≠ 0 := by decide
theorem hpExp310711 : ¬ 310711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310721 : Nat.Prime 310721 := by norm_num
theorem hc1310721 : (K28Cubic.c1 : ZMod 310721) ≠ 0 := by decide
theorem hpExp310721 : ¬ 310721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310727 : Nat.Prime 310727 := by norm_num
theorem hc1310727 : (K28Cubic.c1 : ZMod 310727) ≠ 0 := by decide
theorem hpExp310727 : ¬ 310727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310729 : Nat.Prime 310729 := by norm_num
theorem hc1310729 : (K28Cubic.c1 : ZMod 310729) ≠ 0 := by decide
theorem hpExp310729 : ¬ 310729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310741 : Nat.Prime 310741 := by norm_num
theorem hc1310741 : (K28Cubic.c1 : ZMod 310741) ≠ 0 := by decide
theorem hpExp310741 : ¬ 310741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310747 : Nat.Prime 310747 := by norm_num
theorem hc1310747 : (K28Cubic.c1 : ZMod 310747) ≠ 0 := by decide
theorem hpExp310747 : ¬ 310747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310771 : Nat.Prime 310771 := by norm_num
theorem hc1310771 : (K28Cubic.c1 : ZMod 310771) ≠ 0 := by decide
theorem hpExp310771 : ¬ 310771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310801 : Nat.Prime 310801 := by norm_num
theorem hc1310801 : (K28Cubic.c1 : ZMod 310801) ≠ 0 := by decide
theorem hpExp310801 : ¬ 310801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310819 : Nat.Prime 310819 := by norm_num
theorem hc1310819 : (K28Cubic.c1 : ZMod 310819) ≠ 0 := by decide
theorem hpExp310819 : ¬ 310819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310823 : Nat.Prime 310823 := by norm_num
theorem hc1310823 : (K28Cubic.c1 : ZMod 310823) ≠ 0 := by decide
theorem hpExp310823 : ¬ 310823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310829 : Nat.Prime 310829 := by norm_num
theorem hc1310829 : (K28Cubic.c1 : ZMod 310829) ≠ 0 := by decide
theorem hpExp310829 : ¬ 310829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310831 : Nat.Prime 310831 := by norm_num
theorem hc1310831 : (K28Cubic.c1 : ZMod 310831) ≠ 0 := by decide
theorem hpExp310831 : ¬ 310831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310861 : Nat.Prime 310861 := by norm_num
theorem hc1310861 : (K28Cubic.c1 : ZMod 310861) ≠ 0 := by decide
theorem hpExp310861 : ¬ 310861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310867 : Nat.Prime 310867 := by norm_num
theorem hc1310867 : (K28Cubic.c1 : ZMod 310867) ≠ 0 := by decide
theorem hpExp310867 : ¬ 310867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310883 : Nat.Prime 310883 := by norm_num
theorem hc1310883 : (K28Cubic.c1 : ZMod 310883) ≠ 0 := by decide
theorem hpExp310883 : ¬ 310883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310927 : Nat.Prime 310927 := by norm_num
theorem hc1310927 : (K28Cubic.c1 : ZMod 310927) ≠ 0 := by decide
theorem hpExp310927 : ¬ 310927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310931 : Nat.Prime 310931 := by norm_num
theorem hc1310931 : (K28Cubic.c1 : ZMod 310931) ≠ 0 := by decide
theorem hpExp310931 : ¬ 310931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310949 : Nat.Prime 310949 := by norm_num
theorem hc1310949 : (K28Cubic.c1 : ZMod 310949) ≠ 0 := by decide
theorem hpExp310949 : ¬ 310949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp310997 : Nat.Prime 310997 := by norm_num
theorem hc1310997 : (K28Cubic.c1 : ZMod 310997) ≠ 0 := by decide
theorem hpExp310997 : ¬ 310997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 310997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311027 : Nat.Prime 311027 := by norm_num
theorem hc1311027 : (K28Cubic.c1 : ZMod 311027) ≠ 0 := by decide
theorem hpExp311027 : ¬ 311027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311041 : Nat.Prime 311041 := by norm_num
theorem hc1311041 : (K28Cubic.c1 : ZMod 311041) ≠ 0 := by decide
theorem hpExp311041 : ¬ 311041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311099 : Nat.Prime 311099 := by norm_num
theorem hc1311099 : (K28Cubic.c1 : ZMod 311099) ≠ 0 := by decide
theorem hpExp311099 : ¬ 311099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311123 : Nat.Prime 311123 := by norm_num
theorem hc1311123 : (K28Cubic.c1 : ZMod 311123) ≠ 0 := by decide
theorem hpExp311123 : ¬ 311123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311137 : Nat.Prime 311137 := by norm_num
theorem hc1311137 : (K28Cubic.c1 : ZMod 311137) ≠ 0 := by decide
theorem hpExp311137 : ¬ 311137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311153 : Nat.Prime 311153 := by norm_num
theorem hc1311153 : (K28Cubic.c1 : ZMod 311153) ≠ 0 := by decide
theorem hpExp311153 : ¬ 311153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311173 : Nat.Prime 311173 := by norm_num
theorem hc1311173 : (K28Cubic.c1 : ZMod 311173) ≠ 0 := by decide
theorem hpExp311173 : ¬ 311173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311177 : Nat.Prime 311177 := by norm_num
theorem hc1311177 : (K28Cubic.c1 : ZMod 311177) ≠ 0 := by decide
theorem hpExp311177 : ¬ 311177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311189 : Nat.Prime 311189 := by norm_num
theorem hc1311189 : (K28Cubic.c1 : ZMod 311189) ≠ 0 := by decide
theorem hpExp311189 : ¬ 311189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311197 : Nat.Prime 311197 := by norm_num
theorem hc1311197 : (K28Cubic.c1 : ZMod 311197) ≠ 0 := by decide
theorem hpExp311197 : ¬ 311197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311203 : Nat.Prime 311203 := by norm_num
theorem hc1311203 : (K28Cubic.c1 : ZMod 311203) ≠ 0 := by decide
theorem hpExp311203 : ¬ 311203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311237 : Nat.Prime 311237 := by norm_num
theorem hc1311237 : (K28Cubic.c1 : ZMod 311237) ≠ 0 := by decide
theorem hpExp311237 : ¬ 311237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311279 : Nat.Prime 311279 := by norm_num
theorem hc1311279 : (K28Cubic.c1 : ZMod 311279) ≠ 0 := by decide
theorem hpExp311279 : ¬ 311279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311291 : Nat.Prime 311291 := by norm_num
theorem hc1311291 : (K28Cubic.c1 : ZMod 311291) ≠ 0 := by decide
theorem hpExp311291 : ¬ 311291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311299 : Nat.Prime 311299 := by norm_num
theorem hc1311299 : (K28Cubic.c1 : ZMod 311299) ≠ 0 := by decide
theorem hpExp311299 : ¬ 311299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311323 : Nat.Prime 311323 := by norm_num
theorem hc1311323 : (K28Cubic.c1 : ZMod 311323) ≠ 0 := by decide
theorem hpExp311323 : ¬ 311323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp311329 : Nat.Prime 311329 := by norm_num
theorem hc1311329 : (K28Cubic.c1 : ZMod 311329) ≠ 0 := by decide
theorem hpExp311329 : ¬ 311329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 311329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block26624

/-- Raw-root certificates 26624 through 26879; original columns are stored explicitly. -/
def cert26624 : Fin 256 → RootCert := ![
  { original := ⟨26641, by norm_num⟩, p := 308249, hp := Block26624.hp308249, r := 36115, t := 234043, hrt := by decide, hc1 := Block26624.hc1308249, hpExp := Block26624.hpExp308249, ht := by decide },
  { original := ⟨26642, by norm_num⟩, p := 308249, hp := Block26624.hp308249, r := 250204, t := 233678, hrt := by decide, hc1 := Block26624.hc1308249, hpExp := Block26624.hpExp308249, ht := by decide },
  { original := ⟨26643, by norm_num⟩, p := 308249, hp := Block26624.hp308249, r := 254864, t := 148777, hrt := by decide, hc1 := Block26624.hc1308249, hpExp := Block26624.hpExp308249, ht := by decide },
  { original := ⟨26644, by norm_num⟩, p := 308263, hp := Block26624.hp308263, r := 152100, t := 43462, hrt := by decide, hc1 := Block26624.hc1308263, hpExp := Block26624.hpExp308263, ht := by decide },
  { original := ⟨26645, by norm_num⟩, p := 308291, hp := Block26624.hp308291, r := 192548, t := 63786, hrt := by decide, hc1 := Block26624.hc1308291, hpExp := Block26624.hpExp308291, ht := by decide },
  { original := ⟨26646, by norm_num⟩, p := 308303, hp := Block26624.hp308303, r := 187893, t := 66988, hrt := by decide, hc1 := Block26624.hc1308303, hpExp := Block26624.hpExp308303, ht := by decide },
  { original := ⟨26647, by norm_num⟩, p := 308309, hp := Block26624.hp308309, r := 133110, t := 28527, hrt := by decide, hc1 := Block26624.hc1308309, hpExp := Block26624.hpExp308309, ht := by decide },
  { original := ⟨26648, by norm_num⟩, p := 308309, hp := Block26624.hp308309, r := 187228, t := 265756, hrt := by decide, hc1 := Block26624.hc1308309, hpExp := Block26624.hpExp308309, ht := by decide },
  { original := ⟨26649, by norm_num⟩, p := 308309, hp := Block26624.hp308309, r := 245726, t := 14026, hrt := by decide, hc1 := Block26624.hc1308309, hpExp := Block26624.hpExp308309, ht := by decide },
  { original := ⟨26650, by norm_num⟩, p := 308323, hp := Block26624.hp308323, r := 2643, t := 108588, hrt := by decide, hc1 := Block26624.hc1308323, hpExp := Block26624.hpExp308323, ht := by decide },
  { original := ⟨26651, by norm_num⟩, p := 308327, hp := Block26624.hp308327, r := 34343, t := 90604, hrt := by decide, hc1 := Block26624.hc1308327, hpExp := Block26624.hpExp308327, ht := by decide },
  { original := ⟨26652, by norm_num⟩, p := 308327, hp := Block26624.hp308327, r := 40743, t := 276629, hrt := by decide, hc1 := Block26624.hc1308327, hpExp := Block26624.hpExp308327, ht := by decide },
  { original := ⟨26653, by norm_num⟩, p := 308327, hp := Block26624.hp308327, r := 111243, t := 249421, hrt := by decide, hc1 := Block26624.hc1308327, hpExp := Block26624.hpExp308327, ht := by decide },
  { original := ⟨26654, by norm_num⟩, p := 308333, hp := Block26624.hp308333, r := 1418, t := 72430, hrt := by decide, hc1 := Block26624.hc1308333, hpExp := Block26624.hpExp308333, ht := by decide },
  { original := ⟨26655, by norm_num⟩, p := 308333, hp := Block26624.hp308333, r := 225606, t := 191892, hrt := by decide, hc1 := Block26624.hc1308333, hpExp := Block26624.hpExp308333, ht := by decide },
  { original := ⟨26656, by norm_num⟩, p := 308333, hp := Block26624.hp308333, r := 279116, t := 44011, hrt := by decide, hc1 := Block26624.hc1308333, hpExp := Block26624.hpExp308333, ht := by decide },
  { original := ⟨26657, by norm_num⟩, p := 308359, hp := Block26624.hp308359, r := 113223, t := 264524, hrt := by decide, hc1 := Block26624.hc1308359, hpExp := Block26624.hpExp308359, ht := by decide },
  { original := ⟨26658, by norm_num⟩, p := 308383, hp := Block26624.hp308383, r := 135966, t := 135573, hrt := by decide, hc1 := Block26624.hc1308383, hpExp := Block26624.hpExp308383, ht := by decide },
  { original := ⟨26659, by norm_num⟩, p := 308411, hp := Block26624.hp308411, r := 203437, t := 263649, hrt := by decide, hc1 := Block26624.hc1308411, hpExp := Block26624.hpExp308411, ht := by decide },
  { original := ⟨26660, by norm_num⟩, p := 308437, hp := Block26624.hp308437, r := 95717, t := 103421, hrt := by decide, hc1 := Block26624.hc1308437, hpExp := Block26624.hpExp308437, ht := by decide },
  { original := ⟨26661, by norm_num⟩, p := 308437, hp := Block26624.hp308437, r := 251695, t := 6774, hrt := by decide, hc1 := Block26624.hc1308437, hpExp := Block26624.hpExp308437, ht := by decide },
  { original := ⟨26662, by norm_num⟩, p := 308437, hp := Block26624.hp308437, r := 286493, t := 198242, hrt := by decide, hc1 := Block26624.hc1308437, hpExp := Block26624.hpExp308437, ht := by decide },
  { original := ⟨26663, by norm_num⟩, p := 308447, hp := Block26624.hp308447, r := 97158, t := 169532, hrt := by decide, hc1 := Block26624.hc1308447, hpExp := Block26624.hpExp308447, ht := by decide },
  { original := ⟨26664, by norm_num⟩, p := 308467, hp := Block26624.hp308467, r := 117248, t := 179610, hrt := by decide, hc1 := Block26624.hc1308467, hpExp := Block26624.hpExp308467, ht := by decide },
  { original := ⟨26665, by norm_num⟩, p := 308489, hp := Block26624.hp308489, r := 121373, t := 296407, hrt := by decide, hc1 := Block26624.hc1308489, hpExp := Block26624.hpExp308489, ht := by decide },
  { original := ⟨26666, by norm_num⟩, p := 308509, hp := Block26624.hp308509, r := 21045, t := 208633, hrt := by decide, hc1 := Block26624.hc1308509, hpExp := Block26624.hpExp308509, ht := by decide },
  { original := ⟨26667, by norm_num⟩, p := 308519, hp := Block26624.hp308519, r := 45776, t := 65068, hrt := by decide, hc1 := Block26624.hc1308519, hpExp := Block26624.hpExp308519, ht := by decide },
  { original := ⟨26668, by norm_num⟩, p := 308521, hp := Block26624.hp308521, r := 107630, t := 246118, hrt := by decide, hc1 := Block26624.hc1308521, hpExp := Block26624.hpExp308521, ht := by decide },
  { original := ⟨26669, by norm_num⟩, p := 308527, hp := Block26624.hp308527, r := 302087, t := 24283, hrt := by decide, hc1 := Block26624.hc1308527, hpExp := Block26624.hpExp308527, ht := by decide },
  { original := ⟨26670, by norm_num⟩, p := 308537, hp := Block26624.hp308537, r := 93708, t := 289897, hrt := by decide, hc1 := Block26624.hc1308537, hpExp := Block26624.hpExp308537, ht := by decide },
  { original := ⟨26671, by norm_num⟩, p := 308551, hp := Block26624.hp308551, r := 4589, t := 1869, hrt := by decide, hc1 := Block26624.hc1308551, hpExp := Block26624.hpExp308551, ht := by decide },
  { original := ⟨26672, by norm_num⟩, p := 308569, hp := Block26624.hp308569, r := 24961, t := 245638, hrt := by decide, hc1 := Block26624.hc1308569, hpExp := Block26624.hpExp308569, ht := by decide },
  { original := ⟨26673, by norm_num⟩, p := 308569, hp := Block26624.hp308569, r := 93190, t := 173905, hrt := by decide, hc1 := Block26624.hc1308569, hpExp := Block26624.hpExp308569, ht := by decide },
  { original := ⟨26674, by norm_num⟩, p := 308569, hp := Block26624.hp308569, r := 173677, t := 197595, hrt := by decide, hc1 := Block26624.hc1308569, hpExp := Block26624.hpExp308569, ht := by decide },
  { original := ⟨26675, by norm_num⟩, p := 308573, hp := Block26624.hp308573, r := 159864, t := 29259, hrt := by decide, hc1 := Block26624.hc1308573, hpExp := Block26624.hpExp308573, ht := by decide },
  { original := ⟨26676, by norm_num⟩, p := 308587, hp := Block26624.hp308587, r := 225714, t := 133375, hrt := by decide, hc1 := Block26624.hc1308587, hpExp := Block26624.hpExp308587, ht := by decide },
  { original := ⟨26677, by norm_num⟩, p := 308597, hp := Block26624.hp308597, r := 175460, t := 255778, hrt := by decide, hc1 := Block26624.hc1308597, hpExp := Block26624.hpExp308597, ht := by decide },
  { original := ⟨26678, by norm_num⟩, p := 308597, hp := Block26624.hp308597, r := 226042, t := 153901, hrt := by decide, hc1 := Block26624.hc1308597, hpExp := Block26624.hpExp308597, ht := by decide },
  { original := ⟨26679, by norm_num⟩, p := 308597, hp := Block26624.hp308597, r := 227451, t := 207515, hrt := by decide, hc1 := Block26624.hc1308597, hpExp := Block26624.hpExp308597, ht := by decide },
  { original := ⟨26680, by norm_num⟩, p := 308621, hp := Block26624.hp308621, r := 75182, t := 55490, hrt := by decide, hc1 := Block26624.hc1308621, hpExp := Block26624.hpExp308621, ht := by decide },
  { original := ⟨26681, by norm_num⟩, p := 308621, hp := Block26624.hp308621, r := 92457, t := 149619, hrt := by decide, hc1 := Block26624.hc1308621, hpExp := Block26624.hpExp308621, ht := by decide },
  { original := ⟨26682, by norm_num⟩, p := 308621, hp := Block26624.hp308621, r := 256514, t := 103512, hrt := by decide, hc1 := Block26624.hc1308621, hpExp := Block26624.hpExp308621, ht := by decide },
  { original := ⟨26683, by norm_num⟩, p := 308641, hp := Block26624.hp308641, r := 40193, t := 45129, hrt := by decide, hc1 := Block26624.hc1308641, hpExp := Block26624.hpExp308641, ht := by decide },
  { original := ⟨26684, by norm_num⟩, p := 308681, hp := Block26624.hp308681, r := 1305, t := 199431, hrt := by decide, hc1 := Block26624.hc1308681, hpExp := Block26624.hpExp308681, ht := by decide },
  { original := ⟨26685, by norm_num⟩, p := 308681, hp := Block26624.hp308681, r := 71990, t := 116545, hrt := by decide, hc1 := Block26624.hc1308681, hpExp := Block26624.hpExp308681, ht := by decide },
  { original := ⟨26686, by norm_num⟩, p := 308681, hp := Block26624.hp308681, r := 157490, t := 301386, hrt := by decide, hc1 := Block26624.hc1308681, hpExp := Block26624.hpExp308681, ht := by decide },
  { original := ⟨26687, by norm_num⟩, p := 308713, hp := Block26624.hp308713, r := 128050, t := 240292, hrt := by decide, hc1 := Block26624.hc1308713, hpExp := Block26624.hpExp308713, ht := by decide },
  { original := ⟨26688, by norm_num⟩, p := 308723, hp := Block26624.hp308723, r := 125180, t := 298517, hrt := by decide, hc1 := Block26624.hc1308723, hpExp := Block26624.hpExp308723, ht := by decide },
  { original := ⟨26689, by norm_num⟩, p := 308761, hp := Block26624.hp308761, r := 28782, t := 55383, hrt := by decide, hc1 := Block26624.hc1308761, hpExp := Block26624.hpExp308761, ht := by decide },
  { original := ⟨26690, by norm_num⟩, p := 308773, hp := Block26624.hp308773, r := 146395, t := 102527, hrt := by decide, hc1 := Block26624.hc1308773, hpExp := Block26624.hpExp308773, ht := by decide },
  { original := ⟨26691, by norm_num⟩, p := 308773, hp := Block26624.hp308773, r := 161663, t := 220807, hrt := by decide, hc1 := Block26624.hc1308773, hpExp := Block26624.hpExp308773, ht := by decide },
  { original := ⟨26692, by norm_num⟩, p := 308773, hp := Block26624.hp308773, r := 218911, t := 294212, hrt := by decide, hc1 := Block26624.hc1308773, hpExp := Block26624.hpExp308773, ht := by decide },
  { original := ⟨26693, by norm_num⟩, p := 308801, hp := Block26624.hp308801, r := 97558, t := 158217, hrt := by decide, hc1 := Block26624.hc1308801, hpExp := Block26624.hpExp308801, ht := by decide },
  { original := ⟨26694, by norm_num⟩, p := 308801, hp := Block26624.hp308801, r := 120673, t := 208536, hrt := by decide, hc1 := Block26624.hc1308801, hpExp := Block26624.hpExp308801, ht := by decide },
  { original := ⟨26695, by norm_num⟩, p := 308801, hp := Block26624.hp308801, r := 230267, t := 250849, hrt := by decide, hc1 := Block26624.hc1308801, hpExp := Block26624.hpExp308801, ht := by decide },
  { original := ⟨26696, by norm_num⟩, p := 308849, hp := Block26624.hp308849, r := 148737, t := 235736, hrt := by decide, hc1 := Block26624.hc1308849, hpExp := Block26624.hpExp308849, ht := by decide },
  { original := ⟨26697, by norm_num⟩, p := 308851, hp := Block26624.hp308851, r := 247354, t := 255380, hrt := by decide, hc1 := Block26624.hc1308851, hpExp := Block26624.hpExp308851, ht := by decide },
  { original := ⟨26698, by norm_num⟩, p := 308887, hp := Block26624.hp308887, r := 165116, t := 255473, hrt := by decide, hc1 := Block26624.hc1308887, hpExp := Block26624.hpExp308887, ht := by decide },
  { original := ⟨26699, by norm_num⟩, p := 308899, hp := Block26624.hp308899, r := 134398, t := 7650, hrt := by decide, hc1 := Block26624.hc1308899, hpExp := Block26624.hpExp308899, ht := by decide },
  { original := ⟨26700, by norm_num⟩, p := 308927, hp := Block26624.hp308927, r := 266690, t := 245592, hrt := by decide, hc1 := Block26624.hc1308927, hpExp := Block26624.hpExp308927, ht := by decide },
  { original := ⟨26701, by norm_num⟩, p := 308929, hp := Block26624.hp308929, r := 190185, t := 308110, hrt := by decide, hc1 := Block26624.hc1308929, hpExp := Block26624.hpExp308929, ht := by decide },
  { original := ⟨26702, by norm_num⟩, p := 308933, hp := Block26624.hp308933, r := 48956, t := 231931, hrt := by decide, hc1 := Block26624.hc1308933, hpExp := Block26624.hpExp308933, ht := by decide },
  { original := ⟨26703, by norm_num⟩, p := 308951, hp := Block26624.hp308951, r := 276473, t := 50569, hrt := by decide, hc1 := Block26624.hc1308951, hpExp := Block26624.hpExp308951, ht := by decide },
  { original := ⟨26704, by norm_num⟩, p := 308989, hp := Block26624.hp308989, r := 307917, t := 75844, hrt := by decide, hc1 := Block26624.hc1308989, hpExp := Block26624.hpExp308989, ht := by decide },
  { original := ⟨26705, by norm_num⟩, p := 308999, hp := Block26624.hp308999, r := 307036, t := 146440, hrt := by decide, hc1 := Block26624.hc1308999, hpExp := Block26624.hpExp308999, ht := by decide },
  { original := ⟨26706, by norm_num⟩, p := 309007, hp := Block26624.hp309007, r := 126488, t := 11718, hrt := by decide, hc1 := Block26624.hc1309007, hpExp := Block26624.hpExp309007, ht := by decide },
  { original := ⟨26707, by norm_num⟩, p := 309007, hp := Block26624.hp309007, r := 171427, t := 221391, hrt := by decide, hc1 := Block26624.hc1309007, hpExp := Block26624.hpExp309007, ht := by decide },
  { original := ⟨26708, by norm_num⟩, p := 309007, hp := Block26624.hp309007, r := 233220, t := 75898, hrt := by decide, hc1 := Block26624.hc1309007, hpExp := Block26624.hpExp309007, ht := by decide },
  { original := ⟨26709, by norm_num⟩, p := 309011, hp := Block26624.hp309011, r := 267951, t := 157767, hrt := by decide, hc1 := Block26624.hc1309011, hpExp := Block26624.hpExp309011, ht := by decide },
  { original := ⟨26710, by norm_num⟩, p := 309013, hp := Block26624.hp309013, r := 308848, t := 43245, hrt := by decide, hc1 := Block26624.hc1309013, hpExp := Block26624.hpExp309013, ht := by decide },
  { original := ⟨26711, by norm_num⟩, p := 309031, hp := Block26624.hp309031, r := 55032, t := 149017, hrt := by decide, hc1 := Block26624.hc1309031, hpExp := Block26624.hpExp309031, ht := by decide },
  { original := ⟨26712, by norm_num⟩, p := 309031, hp := Block26624.hp309031, r := 195315, t := 228166, hrt := by decide, hc1 := Block26624.hc1309031, hpExp := Block26624.hpExp309031, ht := by decide },
  { original := ⟨26713, by norm_num⟩, p := 309031, hp := Block26624.hp309031, r := 304303, t := 240879, hrt := by decide, hc1 := Block26624.hc1309031, hpExp := Block26624.hpExp309031, ht := by decide },
  { original := ⟨26714, by norm_num⟩, p := 309059, hp := Block26624.hp309059, r := 246772, t := 47815, hrt := by decide, hc1 := Block26624.hc1309059, hpExp := Block26624.hpExp309059, ht := by decide },
  { original := ⟨26715, by norm_num⟩, p := 309079, hp := Block26624.hp309079, r := 207971, t := 284015, hrt := by decide, hc1 := Block26624.hc1309079, hpExp := Block26624.hpExp309079, ht := by decide },
  { original := ⟨26716, by norm_num⟩, p := 309091, hp := Block26624.hp309091, r := 89828, t := 41326, hrt := by decide, hc1 := Block26624.hc1309091, hpExp := Block26624.hpExp309091, ht := by decide },
  { original := ⟨26717, by norm_num⟩, p := 309091, hp := Block26624.hp309091, r := 106912, t := 215, hrt := by decide, hc1 := Block26624.hc1309091, hpExp := Block26624.hpExp309091, ht := by decide },
  { original := ⟨26718, by norm_num⟩, p := 309091, hp := Block26624.hp309091, r := 111821, t := 267550, hrt := by decide, hc1 := Block26624.hc1309091, hpExp := Block26624.hpExp309091, ht := by decide },
  { original := ⟨26719, by norm_num⟩, p := 309107, hp := Block26624.hp309107, r := 249667, t := 215272, hrt := by decide, hc1 := Block26624.hc1309107, hpExp := Block26624.hpExp309107, ht := by decide },
  { original := ⟨26720, by norm_num⟩, p := 309109, hp := Block26624.hp309109, r := 152663, t := 137841, hrt := by decide, hc1 := Block26624.hc1309109, hpExp := Block26624.hpExp309109, ht := by decide },
  { original := ⟨26721, by norm_num⟩, p := 309121, hp := Block26624.hp309121, r := 195200, t := 111366, hrt := by decide, hc1 := Block26624.hc1309121, hpExp := Block26624.hpExp309121, ht := by decide },
  { original := ⟨26722, by norm_num⟩, p := 309131, hp := Block26624.hp309131, r := 8879, t := 37638, hrt := by decide, hc1 := Block26624.hc1309131, hpExp := Block26624.hpExp309131, ht := by decide },
  { original := ⟨26723, by norm_num⟩, p := 309137, hp := Block26624.hp309137, r := 223308, t := 176191, hrt := by decide, hc1 := Block26624.hc1309137, hpExp := Block26624.hpExp309137, ht := by decide },
  { original := ⟨26724, by norm_num⟩, p := 309157, hp := Block26624.hp309157, r := 178761, t := 207386, hrt := by decide, hc1 := Block26624.hc1309157, hpExp := Block26624.hpExp309157, ht := by decide },
  { original := ⟨26725, by norm_num⟩, p := 309167, hp := Block26624.hp309167, r := 249726, t := 55477, hrt := by decide, hc1 := Block26624.hc1309167, hpExp := Block26624.hpExp309167, ht := by decide },
  { original := ⟨26726, by norm_num⟩, p := 309173, hp := Block26624.hp309173, r := 122013, t := 170732, hrt := by decide, hc1 := Block26624.hc1309173, hpExp := Block26624.hpExp309173, ht := by decide },
  { original := ⟨26727, by norm_num⟩, p := 309173, hp := Block26624.hp309173, r := 137022, t := 167263, hrt := by decide, hc1 := Block26624.hc1309173, hpExp := Block26624.hpExp309173, ht := by decide },
  { original := ⟨26728, by norm_num⟩, p := 309173, hp := Block26624.hp309173, r := 248434, t := 280351, hrt := by decide, hc1 := Block26624.hc1309173, hpExp := Block26624.hpExp309173, ht := by decide },
  { original := ⟨26729, by norm_num⟩, p := 309223, hp := Block26624.hp309223, r := 171578, t := 300390, hrt := by decide, hc1 := Block26624.hc1309223, hpExp := Block26624.hpExp309223, ht := by decide },
  { original := ⟨26730, by norm_num⟩, p := 309223, hp := Block26624.hp309223, r := 221897, t := 275403, hrt := by decide, hc1 := Block26624.hc1309223, hpExp := Block26624.hpExp309223, ht := by decide },
  { original := ⟨26731, by norm_num⟩, p := 309223, hp := Block26624.hp309223, r := 259577, t := 42653, hrt := by decide, hc1 := Block26624.hc1309223, hpExp := Block26624.hpExp309223, ht := by decide },
  { original := ⟨26732, by norm_num⟩, p := 309241, hp := Block26624.hp309241, r := 231175, t := 98049, hrt := by decide, hc1 := Block26624.hc1309241, hpExp := Block26624.hpExp309241, ht := by decide },
  { original := ⟨26733, by norm_num⟩, p := 309251, hp := Block26624.hp309251, r := 55796, t := 259493, hrt := by decide, hc1 := Block26624.hc1309251, hpExp := Block26624.hpExp309251, ht := by decide },
  { original := ⟨26734, by norm_num⟩, p := 309251, hp := Block26624.hp309251, r := 163103, t := 43718, hrt := by decide, hc1 := Block26624.hc1309251, hpExp := Block26624.hpExp309251, ht := by decide },
  { original := ⟨26735, by norm_num⟩, p := 309251, hp := Block26624.hp309251, r := 304780, t := 6040, hrt := by decide, hc1 := Block26624.hc1309251, hpExp := Block26624.hpExp309251, ht := by decide },
  { original := ⟨26736, by norm_num⟩, p := 309269, hp := Block26624.hp309269, r := 239518, t := 304678, hrt := by decide, hc1 := Block26624.hc1309269, hpExp := Block26624.hpExp309269, ht := by decide },
  { original := ⟨26737, by norm_num⟩, p := 309269, hp := Block26624.hp309269, r := 296293, t := 274902, hrt := by decide, hc1 := Block26624.hc1309269, hpExp := Block26624.hpExp309269, ht := by decide },
  { original := ⟨26738, by norm_num⟩, p := 309269, hp := Block26624.hp309269, r := 299722, t := 38958, hrt := by decide, hc1 := Block26624.hc1309269, hpExp := Block26624.hpExp309269, ht := by decide },
  { original := ⟨26739, by norm_num⟩, p := 309277, hp := Block26624.hp309277, r := 101025, t := 297318, hrt := by decide, hc1 := Block26624.hc1309277, hpExp := Block26624.hpExp309277, ht := by decide },
  { original := ⟨26740, by norm_num⟩, p := 309293, hp := Block26624.hp309293, r := 62598, t := 247765, hrt := by decide, hc1 := Block26624.hc1309293, hpExp := Block26624.hpExp309293, ht := by decide },
  { original := ⟨26741, by norm_num⟩, p := 309293, hp := Block26624.hp309293, r := 159476, t := 10862, hrt := by decide, hc1 := Block26624.hc1309293, hpExp := Block26624.hpExp309293, ht := by decide },
  { original := ⟨26742, by norm_num⟩, p := 309293, hp := Block26624.hp309293, r := 285960, t := 50666, hrt := by decide, hc1 := Block26624.hc1309293, hpExp := Block26624.hpExp309293, ht := by decide },
  { original := ⟨26743, by norm_num⟩, p := 309313, hp := Block26624.hp309313, r := 222729, t := 140098, hrt := by decide, hc1 := Block26624.hc1309313, hpExp := Block26624.hpExp309313, ht := by decide },
  { original := ⟨26744, by norm_num⟩, p := 309317, hp := Block26624.hp309317, r := 93730, t := 44628, hrt := by decide, hc1 := Block26624.hc1309317, hpExp := Block26624.hpExp309317, ht := by decide },
  { original := ⟨26745, by norm_num⟩, p := 309317, hp := Block26624.hp309317, r := 287818, t := 283735, hrt := by decide, hc1 := Block26624.hc1309317, hpExp := Block26624.hpExp309317, ht := by decide },
  { original := ⟨26746, by norm_num⟩, p := 309317, hp := Block26624.hp309317, r := 299241, t := 290271, hrt := by decide, hc1 := Block26624.hc1309317, hpExp := Block26624.hpExp309317, ht := by decide },
  { original := ⟨26747, by norm_num⟩, p := 309359, hp := Block26624.hp309359, r := 51126, t := 7505, hrt := by decide, hc1 := Block26624.hc1309359, hpExp := Block26624.hpExp309359, ht := by decide },
  { original := ⟨26748, by norm_num⟩, p := 309359, hp := Block26624.hp309359, r := 136996, t := 226545, hrt := by decide, hc1 := Block26624.hc1309359, hpExp := Block26624.hpExp309359, ht := by decide },
  { original := ⟨26749, by norm_num⟩, p := 309359, hp := Block26624.hp309359, r := 224647, t := 75309, hrt := by decide, hc1 := Block26624.hc1309359, hpExp := Block26624.hpExp309359, ht := by decide },
  { original := ⟨26750, by norm_num⟩, p := 309391, hp := Block26624.hp309391, r := 20957, t := 225287, hrt := by decide, hc1 := Block26624.hc1309391, hpExp := Block26624.hpExp309391, ht := by decide },
  { original := ⟨26751, by norm_num⟩, p := 309391, hp := Block26624.hp309391, r := 167217, t := 105678, hrt := by decide, hc1 := Block26624.hc1309391, hpExp := Block26624.hpExp309391, ht := by decide },
  { original := ⟨26752, by norm_num⟩, p := 309391, hp := Block26624.hp309391, r := 183398, t := 287817, hrt := by decide, hc1 := Block26624.hc1309391, hpExp := Block26624.hpExp309391, ht := by decide },
  { original := ⟨26753, by norm_num⟩, p := 309437, hp := Block26624.hp309437, r := 251054, t := 201050, hrt := by decide, hc1 := Block26624.hc1309437, hpExp := Block26624.hpExp309437, ht := by decide },
  { original := ⟨26754, by norm_num⟩, p := 309457, hp := Block26624.hp309457, r := 131775, t := 55606, hrt := by decide, hc1 := Block26624.hc1309457, hpExp := Block26624.hpExp309457, ht := by decide },
  { original := ⟨26755, by norm_num⟩, p := 309457, hp := Block26624.hp309457, r := 148438, t := 147957, hrt := by decide, hc1 := Block26624.hc1309457, hpExp := Block26624.hpExp309457, ht := by decide },
  { original := ⟨26756, by norm_num⟩, p := 309457, hp := Block26624.hp309457, r := 186330, t := 105894, hrt := by decide, hc1 := Block26624.hc1309457, hpExp := Block26624.hpExp309457, ht := by decide },
  { original := ⟨26757, by norm_num⟩, p := 309461, hp := Block26624.hp309461, r := 29117, t := 257295, hrt := by decide, hc1 := Block26624.hc1309461, hpExp := Block26624.hpExp309461, ht := by decide },
  { original := ⟨26758, by norm_num⟩, p := 309479, hp := Block26624.hp309479, r := 251854, t := 96938, hrt := by decide, hc1 := Block26624.hc1309479, hpExp := Block26624.hpExp309479, ht := by decide },
  { original := ⟨26759, by norm_num⟩, p := 309541, hp := Block26624.hp309541, r := 75242, t := 201374, hrt := by decide, hc1 := Block26624.hc1309541, hpExp := Block26624.hpExp309541, ht := by decide },
  { original := ⟨26760, by norm_num⟩, p := 309559, hp := Block26624.hp309559, r := 63095, t := 221568, hrt := by decide, hc1 := Block26624.hc1309559, hpExp := Block26624.hpExp309559, ht := by decide },
  { original := ⟨26761, by norm_num⟩, p := 309571, hp := Block26624.hp309571, r := 117451, t := 286434, hrt := by decide, hc1 := Block26624.hc1309571, hpExp := Block26624.hpExp309571, ht := by decide },
  { original := ⟨26762, by norm_num⟩, p := 309599, hp := Block26624.hp309599, r := 70784, t := 285576, hrt := by decide, hc1 := Block26624.hc1309599, hpExp := Block26624.hpExp309599, ht := by decide },
  { original := ⟨26763, by norm_num⟩, p := 309599, hp := Block26624.hp309599, r := 93692, t := 152524, hrt := by decide, hc1 := Block26624.hc1309599, hpExp := Block26624.hpExp309599, ht := by decide },
  { original := ⟨26764, by norm_num⟩, p := 309599, hp := Block26624.hp309599, r := 176208, t := 181098, hrt := by decide, hc1 := Block26624.hc1309599, hpExp := Block26624.hpExp309599, ht := by decide },
  { original := ⟨26765, by norm_num⟩, p := 309623, hp := Block26624.hp309623, r := 246465, t := 293203, hrt := by decide, hc1 := Block26624.hc1309623, hpExp := Block26624.hpExp309623, ht := by decide },
  { original := ⟨26766, by norm_num⟩, p := 309629, hp := Block26624.hp309629, r := 150225, t := 62427, hrt := by decide, hc1 := Block26624.hc1309629, hpExp := Block26624.hpExp309629, ht := by decide },
  { original := ⟨26767, by norm_num⟩, p := 309637, hp := Block26624.hp309637, r := 72954, t := 144272, hrt := by decide, hc1 := Block26624.hc1309637, hpExp := Block26624.hpExp309637, ht := by decide },
  { original := ⟨26768, by norm_num⟩, p := 309667, hp := Block26624.hp309667, r := 186361, t := 163525, hrt := by decide, hc1 := Block26624.hc1309667, hpExp := Block26624.hpExp309667, ht := by decide },
  { original := ⟨26769, by norm_num⟩, p := 309707, hp := Block26624.hp309707, r := 167090, t := 2034, hrt := by decide, hc1 := Block26624.hc1309707, hpExp := Block26624.hpExp309707, ht := by decide },
  { original := ⟨26770, by norm_num⟩, p := 309713, hp := Block26624.hp309713, r := 220034, t := 224005, hrt := by decide, hc1 := Block26624.hc1309713, hpExp := Block26624.hpExp309713, ht := by decide },
  { original := ⟨26771, by norm_num⟩, p := 309737, hp := Block26624.hp309737, r := 214337, t := 33657, hrt := by decide, hc1 := Block26624.hc1309737, hpExp := Block26624.hpExp309737, ht := by decide },
  { original := ⟨26772, by norm_num⟩, p := 309779, hp := Block26624.hp309779, r := 190356, t := 298416, hrt := by decide, hc1 := Block26624.hc1309779, hpExp := Block26624.hpExp309779, ht := by decide },
  { original := ⟨26773, by norm_num⟩, p := 309779, hp := Block26624.hp309779, r := 246677, t := 233751, hrt := by decide, hc1 := Block26624.hc1309779, hpExp := Block26624.hpExp309779, ht := by decide },
  { original := ⟨26774, by norm_num⟩, p := 309779, hp := Block26624.hp309779, r := 263251, t := 87391, hrt := by decide, hc1 := Block26624.hc1309779, hpExp := Block26624.hpExp309779, ht := by decide },
  { original := ⟨26775, by norm_num⟩, p := 309781, hp := Block26624.hp309781, r := 121817, t := 188787, hrt := by decide, hc1 := Block26624.hc1309781, hpExp := Block26624.hpExp309781, ht := by decide },
  { original := ⟨26776, by norm_num⟩, p := 309811, hp := Block26624.hp309811, r := 240388, t := 53786, hrt := by decide, hc1 := Block26624.hc1309811, hpExp := Block26624.hpExp309811, ht := by decide },
  { original := ⟨26777, by norm_num⟩, p := 309823, hp := Block26624.hp309823, r := 142864, t := 33926, hrt := by decide, hc1 := Block26624.hc1309823, hpExp := Block26624.hpExp309823, ht := by decide },
  { original := ⟨26778, by norm_num⟩, p := 309851, hp := Block26624.hp309851, r := 225771, t := 153016, hrt := by decide, hc1 := Block26624.hc1309851, hpExp := Block26624.hpExp309851, ht := by decide },
  { original := ⟨26779, by norm_num⟩, p := 309853, hp := Block26624.hp309853, r := 176453, t := 170184, hrt := by decide, hc1 := Block26624.hc1309853, hpExp := Block26624.hpExp309853, ht := by decide },
  { original := ⟨26780, by norm_num⟩, p := 309853, hp := Block26624.hp309853, r := 236411, t := 204164, hrt := by decide, hc1 := Block26624.hc1309853, hpExp := Block26624.hpExp309853, ht := by decide },
  { original := ⟨26781, by norm_num⟩, p := 309853, hp := Block26624.hp309853, r := 263833, t := 245358, hrt := by decide, hc1 := Block26624.hc1309853, hpExp := Block26624.hpExp309853, ht := by decide },
  { original := ⟨26782, by norm_num⟩, p := 309857, hp := Block26624.hp309857, r := 86621, t := 151508, hrt := by decide, hc1 := Block26624.hc1309857, hpExp := Block26624.hpExp309857, ht := by decide },
  { original := ⟨26783, by norm_num⟩, p := 309877, hp := Block26624.hp309877, r := 60185, t := 59519, hrt := by decide, hc1 := Block26624.hc1309877, hpExp := Block26624.hpExp309877, ht := by decide },
  { original := ⟨26784, by norm_num⟩, p := 309899, hp := Block26624.hp309899, r := 211052, t := 246314, hrt := by decide, hc1 := Block26624.hc1309899, hpExp := Block26624.hpExp309899, ht := by decide },
  { original := ⟨26785, by norm_num⟩, p := 309931, hp := Block26624.hp309931, r := 45104, t := 101783, hrt := by decide, hc1 := Block26624.hc1309931, hpExp := Block26624.hpExp309931, ht := by decide },
  { original := ⟨26786, by norm_num⟩, p := 309937, hp := Block26624.hp309937, r := 265272, t := 219217, hrt := by decide, hc1 := Block26624.hc1309937, hpExp := Block26624.hpExp309937, ht := by decide },
  { original := ⟨26787, by norm_num⟩, p := 309977, hp := Block26624.hp309977, r := 48298, t := 226292, hrt := by decide, hc1 := Block26624.hc1309977, hpExp := Block26624.hpExp309977, ht := by decide },
  { original := ⟨26788, by norm_num⟩, p := 309989, hp := Block26624.hp309989, r := 118318, t := 180178, hrt := by decide, hc1 := Block26624.hc1309989, hpExp := Block26624.hpExp309989, ht := by decide },
  { original := ⟨26789, by norm_num⟩, p := 310027, hp := Block26624.hp310027, r := 105833, t := 258638, hrt := by decide, hc1 := Block26624.hc1310027, hpExp := Block26624.hpExp310027, ht := by decide },
  { original := ⟨26790, by norm_num⟩, p := 310027, hp := Block26624.hp310027, r := 199506, t := 51291, hrt := by decide, hc1 := Block26624.hc1310027, hpExp := Block26624.hpExp310027, ht := by decide },
  { original := ⟨26791, by norm_num⟩, p := 310027, hp := Block26624.hp310027, r := 236340, t := 98, hrt := by decide, hc1 := Block26624.hc1310027, hpExp := Block26624.hpExp310027, ht := by decide },
  { original := ⟨26792, by norm_num⟩, p := 310043, hp := Block26624.hp310043, r := 292186, t := 186122, hrt := by decide, hc1 := Block26624.hc1310043, hpExp := Block26624.hpExp310043, ht := by decide },
  { original := ⟨26793, by norm_num⟩, p := 310049, hp := Block26624.hp310049, r := 309392, t := 247365, hrt := by decide, hc1 := Block26624.hc1310049, hpExp := Block26624.hpExp310049, ht := by decide },
  { original := ⟨26794, by norm_num⟩, p := 310081, hp := Block26624.hp310081, r := 144872, t := 185641, hrt := by decide, hc1 := Block26624.hc1310081, hpExp := Block26624.hpExp310081, ht := by decide },
  { original := ⟨26795, by norm_num⟩, p := 310087, hp := Block26624.hp310087, r := 122104, t := 78552, hrt := by decide, hc1 := Block26624.hc1310087, hpExp := Block26624.hpExp310087, ht := by decide },
  { original := ⟨26796, by norm_num⟩, p := 310091, hp := Block26624.hp310091, r := 233510, t := 296164, hrt := by decide, hc1 := Block26624.hc1310091, hpExp := Block26624.hpExp310091, ht := by decide },
  { original := ⟨26797, by norm_num⟩, p := 310117, hp := Block26624.hp310117, r := 268685, t := 58369, hrt := by decide, hc1 := Block26624.hc1310117, hpExp := Block26624.hpExp310117, ht := by decide },
  { original := ⟨26798, by norm_num⟩, p := 310169, hp := Block26624.hp310169, r := 261281, t := 250274, hrt := by decide, hc1 := Block26624.hc1310169, hpExp := Block26624.hpExp310169, ht := by decide },
  { original := ⟨26799, by norm_num⟩, p := 310181, hp := Block26624.hp310181, r := 1114, t := 263496, hrt := by decide, hc1 := Block26624.hc1310181, hpExp := Block26624.hpExp310181, ht := by decide },
  { original := ⟨26800, by norm_num⟩, p := 310187, hp := Block26624.hp310187, r := 194767, t := 165839, hrt := by decide, hc1 := Block26624.hc1310187, hpExp := Block26624.hpExp310187, ht := by decide },
  { original := ⟨26801, by norm_num⟩, p := 310223, hp := Block26624.hp310223, r := 259858, t := 119039, hrt := by decide, hc1 := Block26624.hc1310223, hpExp := Block26624.hpExp310223, ht := by decide },
  { original := ⟨26802, by norm_num⟩, p := 310229, hp := Block26624.hp310229, r := 77664, t := 103357, hrt := by decide, hc1 := Block26624.hc1310229, hpExp := Block26624.hpExp310229, ht := by decide },
  { original := ⟨26803, by norm_num⟩, p := 310231, hp := Block26624.hp310231, r := 14759, t := 88343, hrt := by decide, hc1 := Block26624.hc1310231, hpExp := Block26624.hpExp310231, ht := by decide },
  { original := ⟨26804, by norm_num⟩, p := 310237, hp := Block26624.hp310237, r := 4810, t := 179504, hrt := by decide, hc1 := Block26624.hc1310237, hpExp := Block26624.hpExp310237, ht := by decide },
  { original := ⟨26805, by norm_num⟩, p := 310273, hp := Block26624.hp310273, r := 243489, t := 308284, hrt := by decide, hc1 := Block26624.hc1310273, hpExp := Block26624.hpExp310273, ht := by decide },
  { original := ⟨26806, by norm_num⟩, p := 310283, hp := Block26624.hp310283, r := 262790, t := 255175, hrt := by decide, hc1 := Block26624.hc1310283, hpExp := Block26624.hpExp310283, ht := by decide },
  { original := ⟨26807, by norm_num⟩, p := 310291, hp := Block26624.hp310291, r := 201161, t := 153983, hrt := by decide, hc1 := Block26624.hc1310291, hpExp := Block26624.hpExp310291, ht := by decide },
  { original := ⟨26808, by norm_num⟩, p := 310313, hp := Block26624.hp310313, r := 266106, t := 147293, hrt := by decide, hc1 := Block26624.hc1310313, hpExp := Block26624.hpExp310313, ht := by decide },
  { original := ⟨26809, by norm_num⟩, p := 310333, hp := Block26624.hp310333, r := 71117, t := 8711, hrt := by decide, hc1 := Block26624.hc1310333, hpExp := Block26624.hpExp310333, ht := by decide },
  { original := ⟨26810, by norm_num⟩, p := 310357, hp := Block26624.hp310357, r := 110893, t := 150151, hrt := by decide, hc1 := Block26624.hc1310357, hpExp := Block26624.hpExp310357, ht := by decide },
  { original := ⟨26811, by norm_num⟩, p := 310357, hp := Block26624.hp310357, r := 174312, t := 186575, hrt := by decide, hc1 := Block26624.hc1310357, hpExp := Block26624.hpExp310357, ht := by decide },
  { original := ⟨26812, by norm_num⟩, p := 310357, hp := Block26624.hp310357, r := 265028, t := 283988, hrt := by decide, hc1 := Block26624.hc1310357, hpExp := Block26624.hpExp310357, ht := by decide },
  { original := ⟨26813, by norm_num⟩, p := 310361, hp := Block26624.hp310361, r := 304676, t := 185721, hrt := by decide, hc1 := Block26624.hc1310361, hpExp := Block26624.hpExp310361, ht := by decide },
  { original := ⟨26814, by norm_num⟩, p := 310379, hp := Block26624.hp310379, r := 225995, t := 84226, hrt := by decide, hc1 := Block26624.hc1310379, hpExp := Block26624.hpExp310379, ht := by decide },
  { original := ⟨26815, by norm_num⟩, p := 310423, hp := Block26624.hp310423, r := 276243, t := 216249, hrt := by decide, hc1 := Block26624.hc1310423, hpExp := Block26624.hpExp310423, ht := by decide },
  { original := ⟨26816, by norm_num⟩, p := 310433, hp := Block26624.hp310433, r := 176563, t := 196012, hrt := by decide, hc1 := Block26624.hc1310433, hpExp := Block26624.hpExp310433, ht := by decide },
  { original := ⟨26817, by norm_num⟩, p := 310439, hp := Block26624.hp310439, r := 52089, t := 263183, hrt := by decide, hc1 := Block26624.hc1310439, hpExp := Block26624.hpExp310439, ht := by decide },
  { original := ⟨26818, by norm_num⟩, p := 310439, hp := Block26624.hp310439, r := 111485, t := 228963, hrt := by decide, hc1 := Block26624.hc1310439, hpExp := Block26624.hpExp310439, ht := by decide },
  { original := ⟨26819, by norm_num⟩, p := 310439, hp := Block26624.hp310439, r := 277256, t := 128732, hrt := by decide, hc1 := Block26624.hc1310439, hpExp := Block26624.hpExp310439, ht := by decide },
  { original := ⟨26820, by norm_num⟩, p := 310463, hp := Block26624.hp310463, r := 219887, t := 27583, hrt := by decide, hc1 := Block26624.hc1310463, hpExp := Block26624.hpExp310463, ht := by decide },
  { original := ⟨26821, by norm_num⟩, p := 310489, hp := Block26624.hp310489, r := 95928, t := 147236, hrt := by decide, hc1 := Block26624.hc1310489, hpExp := Block26624.hpExp310489, ht := by decide },
  { original := ⟨26822, by norm_num⟩, p := 310511, hp := Block26624.hp310511, r := 173056, t := 93243, hrt := by decide, hc1 := Block26624.hc1310511, hpExp := Block26624.hpExp310511, ht := by decide },
  { original := ⟨26823, by norm_num⟩, p := 310547, hp := Block26624.hp310547, r := 130934, t := 257835, hrt := by decide, hc1 := Block26624.hc1310547, hpExp := Block26624.hpExp310547, ht := by decide },
  { original := ⟨26824, by norm_num⟩, p := 310547, hp := Block26624.hp310547, r := 181118, t := 64579, hrt := by decide, hc1 := Block26624.hc1310547, hpExp := Block26624.hpExp310547, ht := by decide },
  { original := ⟨26825, by norm_num⟩, p := 310547, hp := Block26624.hp310547, r := 239651, t := 298680, hrt := by decide, hc1 := Block26624.hc1310547, hpExp := Block26624.hpExp310547, ht := by decide },
  { original := ⟨26826, by norm_num⟩, p := 310553, hp := Block26624.hp310553, r := 58052, t := 67459, hrt := by decide, hc1 := Block26624.hc1310553, hpExp := Block26624.hpExp310553, ht := by decide },
  { original := ⟨26827, by norm_num⟩, p := 310559, hp := Block26624.hp310559, r := 261674, t := 248730, hrt := by decide, hc1 := Block26624.hc1310559, hpExp := Block26624.hpExp310559, ht := by decide },
  { original := ⟨26828, by norm_num⟩, p := 310571, hp := Block26624.hp310571, r := 153498, t := 252499, hrt := by decide, hc1 := Block26624.hc1310571, hpExp := Block26624.hpExp310571, ht := by decide },
  { original := ⟨26829, by norm_num⟩, p := 310627, hp := Block26624.hp310627, r := 89370, t := 50865, hrt := by decide, hc1 := Block26624.hc1310627, hpExp := Block26624.hpExp310627, ht := by decide },
  { original := ⟨26830, by norm_num⟩, p := 310643, hp := Block26624.hp310643, r := 14241, t := 125273, hrt := by decide, hc1 := Block26624.hc1310643, hpExp := Block26624.hpExp310643, ht := by decide },
  { original := ⟨26831, by norm_num⟩, p := 310643, hp := Block26624.hp310643, r := 46983, t := 298387, hrt := by decide, hc1 := Block26624.hc1310643, hpExp := Block26624.hpExp310643, ht := by decide },
  { original := ⟨26832, by norm_num⟩, p := 310643, hp := Block26624.hp310643, r := 298897, t := 197626, hrt := by decide, hc1 := Block26624.hc1310643, hpExp := Block26624.hpExp310643, ht := by decide },
  { original := ⟨26833, by norm_num⟩, p := 310663, hp := Block26624.hp310663, r := 59752, t := 101395, hrt := by decide, hc1 := Block26624.hc1310663, hpExp := Block26624.hpExp310663, ht := by decide },
  { original := ⟨26834, by norm_num⟩, p := 310693, hp := Block26624.hp310693, r := 104106, t := 260928, hrt := by decide, hc1 := Block26624.hc1310693, hpExp := Block26624.hpExp310693, ht := by decide },
  { original := ⟨26835, by norm_num⟩, p := 310711, hp := Block26624.hp310711, r := 248135, t := 187791, hrt := by decide, hc1 := Block26624.hc1310711, hpExp := Block26624.hpExp310711, ht := by decide },
  { original := ⟨26836, by norm_num⟩, p := 310721, hp := Block26624.hp310721, r := 36848, t := 20305, hrt := by decide, hc1 := Block26624.hc1310721, hpExp := Block26624.hpExp310721, ht := by decide },
  { original := ⟨26837, by norm_num⟩, p := 310721, hp := Block26624.hp310721, r := 216949, t := 207631, hrt := by decide, hc1 := Block26624.hc1310721, hpExp := Block26624.hpExp310721, ht := by decide },
  { original := ⟨26838, by norm_num⟩, p := 310721, hp := Block26624.hp310721, r := 301186, t := 82785, hrt := by decide, hc1 := Block26624.hc1310721, hpExp := Block26624.hpExp310721, ht := by decide },
  { original := ⟨26839, by norm_num⟩, p := 310727, hp := Block26624.hp310727, r := 39825, t := 74828, hrt := by decide, hc1 := Block26624.hc1310727, hpExp := Block26624.hpExp310727, ht := by decide },
  { original := ⟨26840, by norm_num⟩, p := 310727, hp := Block26624.hp310727, r := 108980, t := 113227, hrt := by decide, hc1 := Block26624.hc1310727, hpExp := Block26624.hpExp310727, ht := by decide },
  { original := ⟨26841, by norm_num⟩, p := 310727, hp := Block26624.hp310727, r := 121151, t := 122672, hrt := by decide, hc1 := Block26624.hc1310727, hpExp := Block26624.hpExp310727, ht := by decide },
  { original := ⟨26842, by norm_num⟩, p := 310729, hp := Block26624.hp310729, r := 16721, t := 264483, hrt := by decide, hc1 := Block26624.hc1310729, hpExp := Block26624.hpExp310729, ht := by decide },
  { original := ⟨26843, by norm_num⟩, p := 310741, hp := Block26624.hp310741, r := 275915, t := 38529, hrt := by decide, hc1 := Block26624.hc1310741, hpExp := Block26624.hpExp310741, ht := by decide },
  { original := ⟨26844, by norm_num⟩, p := 310747, hp := Block26624.hp310747, r := 37501, t := 159350, hrt := by decide, hc1 := Block26624.hc1310747, hpExp := Block26624.hpExp310747, ht := by decide },
  { original := ⟨26845, by norm_num⟩, p := 310771, hp := Block26624.hp310771, r := 86459, t := 249853, hrt := by decide, hc1 := Block26624.hc1310771, hpExp := Block26624.hpExp310771, ht := by decide },
  { original := ⟨26846, by norm_num⟩, p := 310771, hp := Block26624.hp310771, r := 139235, t := 266207, hrt := by decide, hc1 := Block26624.hc1310771, hpExp := Block26624.hpExp310771, ht := by decide },
  { original := ⟨26847, by norm_num⟩, p := 310771, hp := Block26624.hp310771, r := 281551, t := 105482, hrt := by decide, hc1 := Block26624.hc1310771, hpExp := Block26624.hpExp310771, ht := by decide },
  { original := ⟨26848, by norm_num⟩, p := 310801, hp := Block26624.hp310801, r := 249233, t := 51819, hrt := by decide, hc1 := Block26624.hc1310801, hpExp := Block26624.hpExp310801, ht := by decide },
  { original := ⟨26849, by norm_num⟩, p := 310819, hp := Block26624.hp310819, r := 25965, t := 19491, hrt := by decide, hc1 := Block26624.hc1310819, hpExp := Block26624.hpExp310819, ht := by decide },
  { original := ⟨26850, by norm_num⟩, p := 310823, hp := Block26624.hp310823, r := 159310, t := 181095, hrt := by decide, hc1 := Block26624.hc1310823, hpExp := Block26624.hpExp310823, ht := by decide },
  { original := ⟨26851, by norm_num⟩, p := 310829, hp := Block26624.hp310829, r := 46713, t := 39401, hrt := by decide, hc1 := Block26624.hc1310829, hpExp := Block26624.hpExp310829, ht := by decide },
  { original := ⟨26852, by norm_num⟩, p := 310829, hp := Block26624.hp310829, r := 76433, t := 306457, hrt := by decide, hc1 := Block26624.hc1310829, hpExp := Block26624.hpExp310829, ht := by decide },
  { original := ⟨26853, by norm_num⟩, p := 310829, hp := Block26624.hp310829, r := 151506, t := 275800, hrt := by decide, hc1 := Block26624.hc1310829, hpExp := Block26624.hpExp310829, ht := by decide },
  { original := ⟨26854, by norm_num⟩, p := 310831, hp := Block26624.hp310831, r := 157129, t := 310470, hrt := by decide, hc1 := Block26624.hc1310831, hpExp := Block26624.hpExp310831, ht := by decide },
  { original := ⟨26855, by norm_num⟩, p := 310861, hp := Block26624.hp310861, r := 13877, t := 238501, hrt := by decide, hc1 := Block26624.hc1310861, hpExp := Block26624.hpExp310861, ht := by decide },
  { original := ⟨26856, by norm_num⟩, p := 310867, hp := Block26624.hp310867, r := 128562, t := 28565, hrt := by decide, hc1 := Block26624.hc1310867, hpExp := Block26624.hpExp310867, ht := by decide },
  { original := ⟨26857, by norm_num⟩, p := 310867, hp := Block26624.hp310867, r := 167874, t := 276943, hrt := by decide, hc1 := Block26624.hc1310867, hpExp := Block26624.hpExp310867, ht := by decide },
  { original := ⟨26858, by norm_num⟩, p := 310867, hp := Block26624.hp310867, r := 255640, t := 5359, hrt := by decide, hc1 := Block26624.hc1310867, hpExp := Block26624.hpExp310867, ht := by decide },
  { original := ⟨26859, by norm_num⟩, p := 310883, hp := Block26624.hp310883, r := 34457, t := 108891, hrt := by decide, hc1 := Block26624.hc1310883, hpExp := Block26624.hpExp310883, ht := by decide },
  { original := ⟨26860, by norm_num⟩, p := 310883, hp := Block26624.hp310883, r := 102857, t := 97963, hrt := by decide, hc1 := Block26624.hc1310883, hpExp := Block26624.hpExp310883, ht := by decide },
  { original := ⟨26861, by norm_num⟩, p := 310883, hp := Block26624.hp310883, r := 165027, t := 104029, hrt := by decide, hc1 := Block26624.hc1310883, hpExp := Block26624.hpExp310883, ht := by decide },
  { original := ⟨26862, by norm_num⟩, p := 310927, hp := Block26624.hp310927, r := 155483, t := 100661, hrt := by decide, hc1 := Block26624.hc1310927, hpExp := Block26624.hpExp310927, ht := by decide },
  { original := ⟨26863, by norm_num⟩, p := 310931, hp := Block26624.hp310931, r := 306092, t := 204147, hrt := by decide, hc1 := Block26624.hc1310931, hpExp := Block26624.hpExp310931, ht := by decide },
  { original := ⟨26864, by norm_num⟩, p := 310949, hp := Block26624.hp310949, r := 103182, t := 57782, hrt := by decide, hc1 := Block26624.hc1310949, hpExp := Block26624.hpExp310949, ht := by decide },
  { original := ⟨26865, by norm_num⟩, p := 310997, hp := Block26624.hp310997, r := 291719, t := 186549, hrt := by decide, hc1 := Block26624.hc1310997, hpExp := Block26624.hpExp310997, ht := by decide },
  { original := ⟨26866, by norm_num⟩, p := 311027, hp := Block26624.hp311027, r := 171459, t := 18450, hrt := by decide, hc1 := Block26624.hc1311027, hpExp := Block26624.hpExp311027, ht := by decide },
  { original := ⟨26867, by norm_num⟩, p := 311027, hp := Block26624.hp311027, r := 278940, t := 84704, hrt := by decide, hc1 := Block26624.hc1311027, hpExp := Block26624.hpExp311027, ht := by decide },
  { original := ⟨26868, by norm_num⟩, p := 311027, hp := Block26624.hp311027, r := 290884, t := 207873, hrt := by decide, hc1 := Block26624.hc1311027, hpExp := Block26624.hpExp311027, ht := by decide },
  { original := ⟨26869, by norm_num⟩, p := 311041, hp := Block26624.hp311041, r := 43809, t := 5472, hrt := by decide, hc1 := Block26624.hc1311041, hpExp := Block26624.hpExp311041, ht := by decide },
  { original := ⟨26870, by norm_num⟩, p := 311099, hp := Block26624.hp311099, r := 160273, t := 64727, hrt := by decide, hc1 := Block26624.hc1311099, hpExp := Block26624.hpExp311099, ht := by decide },
  { original := ⟨26871, by norm_num⟩, p := 311123, hp := Block26624.hp311123, r := 176634, t := 257365, hrt := by decide, hc1 := Block26624.hc1311123, hpExp := Block26624.hpExp311123, ht := by decide },
  { original := ⟨26872, by norm_num⟩, p := 311123, hp := Block26624.hp311123, r := 186216, t := 57490, hrt := by decide, hc1 := Block26624.hc1311123, hpExp := Block26624.hpExp311123, ht := by decide },
  { original := ⟨26873, by norm_num⟩, p := 311123, hp := Block26624.hp311123, r := 199233, t := 307391, hrt := by decide, hc1 := Block26624.hc1311123, hpExp := Block26624.hpExp311123, ht := by decide },
  { original := ⟨26874, by norm_num⟩, p := 311137, hp := Block26624.hp311137, r := 49607, t := 242405, hrt := by decide, hc1 := Block26624.hc1311137, hpExp := Block26624.hpExp311137, ht := by decide },
  { original := ⟨26875, by norm_num⟩, p := 311137, hp := Block26624.hp311137, r := 124468, t := 126376, hrt := by decide, hc1 := Block26624.hc1311137, hpExp := Block26624.hpExp311137, ht := by decide },
  { original := ⟨26876, by norm_num⟩, p := 311137, hp := Block26624.hp311137, r := 163608, t := 253493, hrt := by decide, hc1 := Block26624.hc1311137, hpExp := Block26624.hpExp311137, ht := by decide },
  { original := ⟨26877, by norm_num⟩, p := 311153, hp := Block26624.hp311153, r := 24484, t := 277121, hrt := by decide, hc1 := Block26624.hc1311153, hpExp := Block26624.hpExp311153, ht := by decide },
  { original := ⟨26878, by norm_num⟩, p := 311173, hp := Block26624.hp311173, r := 42096, t := 285980, hrt := by decide, hc1 := Block26624.hc1311173, hpExp := Block26624.hpExp311173, ht := by decide },
  { original := ⟨26879, by norm_num⟩, p := 311177, hp := Block26624.hp311177, r := 249921, t := 203739, hrt := by decide, hc1 := Block26624.hc1311177, hpExp := Block26624.hpExp311177, ht := by decide },
  { original := ⟨26880, by norm_num⟩, p := 311189, hp := Block26624.hp311189, r := 35174, t := 144019, hrt := by decide, hc1 := Block26624.hc1311189, hpExp := Block26624.hpExp311189, ht := by decide },
  { original := ⟨26881, by norm_num⟩, p := 311197, hp := Block26624.hp311197, r := 3931, t := 22953, hrt := by decide, hc1 := Block26624.hc1311197, hpExp := Block26624.hpExp311197, ht := by decide },
  { original := ⟨26882, by norm_num⟩, p := 311197, hp := Block26624.hp311197, r := 59259, t := 20283, hrt := by decide, hc1 := Block26624.hc1311197, hpExp := Block26624.hpExp311197, ht := by decide },
  { original := ⟨26883, by norm_num⟩, p := 311197, hp := Block26624.hp311197, r := 273379, t := 267961, hrt := by decide, hc1 := Block26624.hc1311197, hpExp := Block26624.hpExp311197, ht := by decide },
  { original := ⟨26884, by norm_num⟩, p := 311203, hp := Block26624.hp311203, r := 82805, t := 145426, hrt := by decide, hc1 := Block26624.hc1311203, hpExp := Block26624.hpExp311203, ht := by decide },
  { original := ⟨26885, by norm_num⟩, p := 311203, hp := Block26624.hp311203, r := 135712, t := 139419, hrt := by decide, hc1 := Block26624.hc1311203, hpExp := Block26624.hpExp311203, ht := by decide },
  { original := ⟨26886, by norm_num⟩, p := 311203, hp := Block26624.hp311203, r := 281873, t := 26358, hrt := by decide, hc1 := Block26624.hc1311203, hpExp := Block26624.hpExp311203, ht := by decide },
  { original := ⟨26887, by norm_num⟩, p := 311237, hp := Block26624.hp311237, r := 77545, t := 201252, hrt := by decide, hc1 := Block26624.hc1311237, hpExp := Block26624.hpExp311237, ht := by decide },
  { original := ⟨26888, by norm_num⟩, p := 311237, hp := Block26624.hp311237, r := 144597, t := 28410, hrt := by decide, hc1 := Block26624.hc1311237, hpExp := Block26624.hpExp311237, ht := by decide },
  { original := ⟨26889, by norm_num⟩, p := 311237, hp := Block26624.hp311237, r := 264798, t := 81575, hrt := by decide, hc1 := Block26624.hc1311237, hpExp := Block26624.hpExp311237, ht := by decide },
  { original := ⟨26890, by norm_num⟩, p := 311279, hp := Block26624.hp311279, r := 33238, t := 138152, hrt := by decide, hc1 := Block26624.hc1311279, hpExp := Block26624.hpExp311279, ht := by decide },
  { original := ⟨26891, by norm_num⟩, p := 311291, hp := Block26624.hp311291, r := 44710, t := 196991, hrt := by decide, hc1 := Block26624.hc1311291, hpExp := Block26624.hpExp311291, ht := by decide },
  { original := ⟨26892, by norm_num⟩, p := 311299, hp := Block26624.hp311299, r := 258576, t := 143338, hrt := by decide, hc1 := Block26624.hc1311299, hpExp := Block26624.hpExp311299, ht := by decide },
  { original := ⟨26893, by norm_num⟩, p := 311323, hp := Block26624.hp311323, r := 109839, t := 176892, hrt := by decide, hc1 := Block26624.hc1311323, hpExp := Block26624.hpExp311323, ht := by decide },
  { original := ⟨26894, by norm_num⟩, p := 311329, hp := Block26624.hp311329, r := 88199, t := 232415, hrt := by decide, hc1 := Block26624.hc1311329, hpExp := Block26624.hpExp311329, ht := by decide },
  { original := ⟨26895, by norm_num⟩, p := 311329, hp := Block26624.hp311329, r := 144767, t := 46216, hrt := by decide, hc1 := Block26624.hc1311329, hpExp := Block26624.hpExp311329, ht := by decide },
  { original := ⟨26896, by norm_num⟩, p := 311329, hp := Block26624.hp311329, r := 306987, t := 32698, hrt := by decide, hc1 := Block26624.hc1311329, hpExp := Block26624.hpExp311329, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime26624 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert26624 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert26624_original : CertSeq 26624 cert26624 := by intro i; fin_cases i <;> rfl

theorem cert26624_rawRoot (i : Fin 256) : rawEval (cert26624 i).p (cert26624 i).r = 0 := by
  exact cert_rawRoot (cert26624 i)

@[simp] theorem prime26624_absNorm (i : Fin 256) :
    (prime26624 i).asIdeal.absNorm = (cert26624 i).p := by
  simp [prime26624]

@[simp] theorem prime26624_inertiaDeg (i : Fin 256) :
    (prime26624 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime26624]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert26624_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert26624_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime26624_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime26624_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
