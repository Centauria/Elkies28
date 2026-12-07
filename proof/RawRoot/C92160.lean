import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block92160
theorem hp1191767 : Nat.Prime 1191767 := by norm_num
theorem hc11191767 : (K28Cubic.c1 : ZMod 1191767) ≠ 0 := by decide
theorem hpExp1191767 : ¬ 1191767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191781 : Nat.Prime 1191781 := by norm_num
theorem hc11191781 : (K28Cubic.c1 : ZMod 1191781) ≠ 0 := by decide
theorem hpExp1191781 : ¬ 1191781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191809 : Nat.Prime 1191809 := by norm_num
theorem hc11191809 : (K28Cubic.c1 : ZMod 1191809) ≠ 0 := by decide
theorem hpExp1191809 : ¬ 1191809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191899 : Nat.Prime 1191899 := by norm_num
theorem hc11191899 : (K28Cubic.c1 : ZMod 1191899) ≠ 0 := by decide
theorem hpExp1191899 : ¬ 1191899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191923 : Nat.Prime 1191923 := by norm_num
theorem hc11191923 : (K28Cubic.c1 : ZMod 1191923) ≠ 0 := by decide
theorem hpExp1191923 : ¬ 1191923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191937 : Nat.Prime 1191937 := by norm_num
theorem hc11191937 : (K28Cubic.c1 : ZMod 1191937) ≠ 0 := by decide
theorem hpExp1191937 : ¬ 1191937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191941 : Nat.Prime 1191941 := by norm_num
theorem hc11191941 : (K28Cubic.c1 : ZMod 1191941) ≠ 0 := by decide
theorem hpExp1191941 : ¬ 1191941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191947 : Nat.Prime 1191947 := by norm_num
theorem hc11191947 : (K28Cubic.c1 : ZMod 1191947) ≠ 0 := by decide
theorem hpExp1191947 : ¬ 1191947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191973 : Nat.Prime 1191973 := by norm_num
theorem hc11191973 : (K28Cubic.c1 : ZMod 1191973) ≠ 0 := by decide
theorem hpExp1191973 : ¬ 1191973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1191979 : Nat.Prime 1191979 := by norm_num
theorem hc11191979 : (K28Cubic.c1 : ZMod 1191979) ≠ 0 := by decide
theorem hpExp1191979 : ¬ 1191979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1191979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192039 : Nat.Prime 1192039 := by norm_num
theorem hc11192039 : (K28Cubic.c1 : ZMod 1192039) ≠ 0 := by decide
theorem hpExp1192039 : ¬ 1192039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192099 : Nat.Prime 1192099 := by norm_num
theorem hc11192099 : (K28Cubic.c1 : ZMod 1192099) ≠ 0 := by decide
theorem hpExp1192099 : ¬ 1192099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192127 : Nat.Prime 1192127 := by norm_num
theorem hc11192127 : (K28Cubic.c1 : ZMod 1192127) ≠ 0 := by decide
theorem hpExp1192127 : ¬ 1192127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192151 : Nat.Prime 1192151 := by norm_num
theorem hc11192151 : (K28Cubic.c1 : ZMod 1192151) ≠ 0 := by decide
theorem hpExp1192151 : ¬ 1192151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192171 : Nat.Prime 1192171 := by norm_num
theorem hc11192171 : (K28Cubic.c1 : ZMod 1192171) ≠ 0 := by decide
theorem hpExp1192171 : ¬ 1192171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192181 : Nat.Prime 1192181 := by norm_num
theorem hc11192181 : (K28Cubic.c1 : ZMod 1192181) ≠ 0 := by decide
theorem hpExp1192181 : ¬ 1192181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192183 : Nat.Prime 1192183 := by norm_num
theorem hc11192183 : (K28Cubic.c1 : ZMod 1192183) ≠ 0 := by decide
theorem hpExp1192183 : ¬ 1192183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192201 : Nat.Prime 1192201 := by norm_num
theorem hc11192201 : (K28Cubic.c1 : ZMod 1192201) ≠ 0 := by decide
theorem hpExp1192201 : ¬ 1192201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192207 : Nat.Prime 1192207 := by norm_num
theorem hc11192207 : (K28Cubic.c1 : ZMod 1192207) ≠ 0 := by decide
theorem hpExp1192207 : ¬ 1192207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192241 : Nat.Prime 1192241 := by norm_num
theorem hc11192241 : (K28Cubic.c1 : ZMod 1192241) ≠ 0 := by decide
theorem hpExp1192241 : ¬ 1192241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192253 : Nat.Prime 1192253 := by norm_num
theorem hc11192253 : (K28Cubic.c1 : ZMod 1192253) ≠ 0 := by decide
theorem hpExp1192253 : ¬ 1192253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192259 : Nat.Prime 1192259 := by norm_num
theorem hc11192259 : (K28Cubic.c1 : ZMod 1192259) ≠ 0 := by decide
theorem hpExp1192259 : ¬ 1192259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192267 : Nat.Prime 1192267 := by norm_num
theorem hc11192267 : (K28Cubic.c1 : ZMod 1192267) ≠ 0 := by decide
theorem hpExp1192267 : ¬ 1192267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192337 : Nat.Prime 1192337 := by norm_num
theorem hc11192337 : (K28Cubic.c1 : ZMod 1192337) ≠ 0 := by decide
theorem hpExp1192337 : ¬ 1192337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192357 : Nat.Prime 1192357 := by norm_num
theorem hc11192357 : (K28Cubic.c1 : ZMod 1192357) ≠ 0 := by decide
theorem hpExp1192357 : ¬ 1192357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192369 : Nat.Prime 1192369 := by norm_num
theorem hc11192369 : (K28Cubic.c1 : ZMod 1192369) ≠ 0 := by decide
theorem hpExp1192369 : ¬ 1192369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192391 : Nat.Prime 1192391 := by norm_num
theorem hc11192391 : (K28Cubic.c1 : ZMod 1192391) ≠ 0 := by decide
theorem hpExp1192391 : ¬ 1192391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192427 : Nat.Prime 1192427 := by norm_num
theorem hc11192427 : (K28Cubic.c1 : ZMod 1192427) ≠ 0 := by decide
theorem hpExp1192427 : ¬ 1192427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192469 : Nat.Prime 1192469 := by norm_num
theorem hc11192469 : (K28Cubic.c1 : ZMod 1192469) ≠ 0 := by decide
theorem hpExp1192469 : ¬ 1192469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192483 : Nat.Prime 1192483 := by norm_num
theorem hc11192483 : (K28Cubic.c1 : ZMod 1192483) ≠ 0 := by decide
theorem hpExp1192483 : ¬ 1192483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192517 : Nat.Prime 1192517 := by norm_num
theorem hc11192517 : (K28Cubic.c1 : ZMod 1192517) ≠ 0 := by decide
theorem hpExp1192517 : ¬ 1192517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192549 : Nat.Prime 1192549 := by norm_num
theorem hc11192549 : (K28Cubic.c1 : ZMod 1192549) ≠ 0 := by decide
theorem hpExp1192549 : ¬ 1192549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192559 : Nat.Prime 1192559 := by norm_num
theorem hc11192559 : (K28Cubic.c1 : ZMod 1192559) ≠ 0 := by decide
theorem hpExp1192559 : ¬ 1192559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192561 : Nat.Prime 1192561 := by norm_num
theorem hc11192561 : (K28Cubic.c1 : ZMod 1192561) ≠ 0 := by decide
theorem hpExp1192561 : ¬ 1192561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192571 : Nat.Prime 1192571 := by norm_num
theorem hc11192571 : (K28Cubic.c1 : ZMod 1192571) ≠ 0 := by decide
theorem hpExp1192571 : ¬ 1192571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192579 : Nat.Prime 1192579 := by norm_num
theorem hc11192579 : (K28Cubic.c1 : ZMod 1192579) ≠ 0 := by decide
theorem hpExp1192579 : ¬ 1192579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192589 : Nat.Prime 1192589 := by norm_num
theorem hc11192589 : (K28Cubic.c1 : ZMod 1192589) ≠ 0 := by decide
theorem hpExp1192589 : ¬ 1192589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192603 : Nat.Prime 1192603 := by norm_num
theorem hc11192603 : (K28Cubic.c1 : ZMod 1192603) ≠ 0 := by decide
theorem hpExp1192603 : ¬ 1192603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192673 : Nat.Prime 1192673 := by norm_num
theorem hc11192673 : (K28Cubic.c1 : ZMod 1192673) ≠ 0 := by decide
theorem hpExp1192673 : ¬ 1192673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192679 : Nat.Prime 1192679 := by norm_num
theorem hc11192679 : (K28Cubic.c1 : ZMod 1192679) ≠ 0 := by decide
theorem hpExp1192679 : ¬ 1192679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192699 : Nat.Prime 1192699 := by norm_num
theorem hc11192699 : (K28Cubic.c1 : ZMod 1192699) ≠ 0 := by decide
theorem hpExp1192699 : ¬ 1192699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192781 : Nat.Prime 1192781 := by norm_num
theorem hc11192781 : (K28Cubic.c1 : ZMod 1192781) ≠ 0 := by decide
theorem hpExp1192781 : ¬ 1192781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192811 : Nat.Prime 1192811 := by norm_num
theorem hc11192811 : (K28Cubic.c1 : ZMod 1192811) ≠ 0 := by decide
theorem hpExp1192811 : ¬ 1192811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192817 : Nat.Prime 1192817 := by norm_num
theorem hc11192817 : (K28Cubic.c1 : ZMod 1192817) ≠ 0 := by decide
theorem hpExp1192817 : ¬ 1192817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192823 : Nat.Prime 1192823 := by norm_num
theorem hc11192823 : (K28Cubic.c1 : ZMod 1192823) ≠ 0 := by decide
theorem hpExp1192823 : ¬ 1192823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192837 : Nat.Prime 1192837 := by norm_num
theorem hc11192837 : (K28Cubic.c1 : ZMod 1192837) ≠ 0 := by decide
theorem hpExp1192837 : ¬ 1192837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192847 : Nat.Prime 1192847 := by norm_num
theorem hc11192847 : (K28Cubic.c1 : ZMod 1192847) ≠ 0 := by decide
theorem hpExp1192847 : ¬ 1192847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192883 : Nat.Prime 1192883 := by norm_num
theorem hc11192883 : (K28Cubic.c1 : ZMod 1192883) ≠ 0 := by decide
theorem hpExp1192883 : ¬ 1192883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192889 : Nat.Prime 1192889 := by norm_num
theorem hc11192889 : (K28Cubic.c1 : ZMod 1192889) ≠ 0 := by decide
theorem hpExp1192889 : ¬ 1192889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192897 : Nat.Prime 1192897 := by norm_num
theorem hc11192897 : (K28Cubic.c1 : ZMod 1192897) ≠ 0 := by decide
theorem hpExp1192897 : ¬ 1192897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192903 : Nat.Prime 1192903 := by norm_num
theorem hc11192903 : (K28Cubic.c1 : ZMod 1192903) ≠ 0 := by decide
theorem hpExp1192903 : ¬ 1192903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192909 : Nat.Prime 1192909 := by norm_num
theorem hc11192909 : (K28Cubic.c1 : ZMod 1192909) ≠ 0 := by decide
theorem hpExp1192909 : ¬ 1192909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192927 : Nat.Prime 1192927 := by norm_num
theorem hc11192927 : (K28Cubic.c1 : ZMod 1192927) ≠ 0 := by decide
theorem hpExp1192927 : ¬ 1192927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192937 : Nat.Prime 1192937 := by norm_num
theorem hc11192937 : (K28Cubic.c1 : ZMod 1192937) ≠ 0 := by decide
theorem hpExp1192937 : ¬ 1192937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192967 : Nat.Prime 1192967 := by norm_num
theorem hc11192967 : (K28Cubic.c1 : ZMod 1192967) ≠ 0 := by decide
theorem hpExp1192967 : ¬ 1192967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1192969 : Nat.Prime 1192969 := by norm_num
theorem hc11192969 : (K28Cubic.c1 : ZMod 1192969) ≠ 0 := by decide
theorem hpExp1192969 : ¬ 1192969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1192969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193047 : Nat.Prime 1193047 := by norm_num
theorem hc11193047 : (K28Cubic.c1 : ZMod 1193047) ≠ 0 := by decide
theorem hpExp1193047 : ¬ 1193047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193057 : Nat.Prime 1193057 := by norm_num
theorem hc11193057 : (K28Cubic.c1 : ZMod 1193057) ≠ 0 := by decide
theorem hpExp1193057 : ¬ 1193057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193081 : Nat.Prime 1193081 := by norm_num
theorem hc11193081 : (K28Cubic.c1 : ZMod 1193081) ≠ 0 := by decide
theorem hpExp1193081 : ¬ 1193081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193107 : Nat.Prime 1193107 := by norm_num
theorem hc11193107 : (K28Cubic.c1 : ZMod 1193107) ≠ 0 := by decide
theorem hpExp1193107 : ¬ 1193107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193119 : Nat.Prime 1193119 := by norm_num
theorem hc11193119 : (K28Cubic.c1 : ZMod 1193119) ≠ 0 := by decide
theorem hpExp1193119 : ¬ 1193119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193123 : Nat.Prime 1193123 := by norm_num
theorem hc11193123 : (K28Cubic.c1 : ZMod 1193123) ≠ 0 := by decide
theorem hpExp1193123 : ¬ 1193123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193131 : Nat.Prime 1193131 := by norm_num
theorem hc11193131 : (K28Cubic.c1 : ZMod 1193131) ≠ 0 := by decide
theorem hpExp1193131 : ¬ 1193131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193149 : Nat.Prime 1193149 := by norm_num
theorem hc11193149 : (K28Cubic.c1 : ZMod 1193149) ≠ 0 := by decide
theorem hpExp1193149 : ¬ 1193149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193161 : Nat.Prime 1193161 := by norm_num
theorem hc11193161 : (K28Cubic.c1 : ZMod 1193161) ≠ 0 := by decide
theorem hpExp1193161 : ¬ 1193161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193173 : Nat.Prime 1193173 := by norm_num
theorem hc11193173 : (K28Cubic.c1 : ZMod 1193173) ≠ 0 := by decide
theorem hpExp1193173 : ¬ 1193173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193239 : Nat.Prime 1193239 := by norm_num
theorem hc11193239 : (K28Cubic.c1 : ZMod 1193239) ≠ 0 := by decide
theorem hpExp1193239 : ¬ 1193239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193243 : Nat.Prime 1193243 := by norm_num
theorem hc11193243 : (K28Cubic.c1 : ZMod 1193243) ≠ 0 := by decide
theorem hpExp1193243 : ¬ 1193243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193299 : Nat.Prime 1193299 := by norm_num
theorem hc11193299 : (K28Cubic.c1 : ZMod 1193299) ≠ 0 := by decide
theorem hpExp1193299 : ¬ 1193299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193329 : Nat.Prime 1193329 := by norm_num
theorem hc11193329 : (K28Cubic.c1 : ZMod 1193329) ≠ 0 := by decide
theorem hpExp1193329 : ¬ 1193329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193351 : Nat.Prime 1193351 := by norm_num
theorem hc11193351 : (K28Cubic.c1 : ZMod 1193351) ≠ 0 := by decide
theorem hpExp1193351 : ¬ 1193351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193363 : Nat.Prime 1193363 := by norm_num
theorem hc11193363 : (K28Cubic.c1 : ZMod 1193363) ≠ 0 := by decide
theorem hpExp1193363 : ¬ 1193363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193369 : Nat.Prime 1193369 := by norm_num
theorem hc11193369 : (K28Cubic.c1 : ZMod 1193369) ≠ 0 := by decide
theorem hpExp1193369 : ¬ 1193369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193399 : Nat.Prime 1193399 := by norm_num
theorem hc11193399 : (K28Cubic.c1 : ZMod 1193399) ≠ 0 := by decide
theorem hpExp1193399 : ¬ 1193399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193429 : Nat.Prime 1193429 := by norm_num
theorem hc11193429 : (K28Cubic.c1 : ZMod 1193429) ≠ 0 := by decide
theorem hpExp1193429 : ¬ 1193429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193431 : Nat.Prime 1193431 := by norm_num
theorem hc11193431 : (K28Cubic.c1 : ZMod 1193431) ≠ 0 := by decide
theorem hpExp1193431 : ¬ 1193431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193473 : Nat.Prime 1193473 := by norm_num
theorem hc11193473 : (K28Cubic.c1 : ZMod 1193473) ≠ 0 := by decide
theorem hpExp1193473 : ¬ 1193473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193483 : Nat.Prime 1193483 := by norm_num
theorem hc11193483 : (K28Cubic.c1 : ZMod 1193483) ≠ 0 := by decide
theorem hpExp1193483 : ¬ 1193483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193497 : Nat.Prime 1193497 := by norm_num
theorem hc11193497 : (K28Cubic.c1 : ZMod 1193497) ≠ 0 := by decide
theorem hpExp1193497 : ¬ 1193497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193501 : Nat.Prime 1193501 := by norm_num
theorem hc11193501 : (K28Cubic.c1 : ZMod 1193501) ≠ 0 := by decide
theorem hpExp1193501 : ¬ 1193501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193503 : Nat.Prime 1193503 := by norm_num
theorem hc11193503 : (K28Cubic.c1 : ZMod 1193503) ≠ 0 := by decide
theorem hpExp1193503 : ¬ 1193503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193513 : Nat.Prime 1193513 := by norm_num
theorem hc11193513 : (K28Cubic.c1 : ZMod 1193513) ≠ 0 := by decide
theorem hpExp1193513 : ¬ 1193513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193557 : Nat.Prime 1193557 := by norm_num
theorem hc11193557 : (K28Cubic.c1 : ZMod 1193557) ≠ 0 := by decide
theorem hpExp1193557 : ¬ 1193557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193567 : Nat.Prime 1193567 := by norm_num
theorem hc11193567 : (K28Cubic.c1 : ZMod 1193567) ≠ 0 := by decide
theorem hpExp1193567 : ¬ 1193567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193573 : Nat.Prime 1193573 := by norm_num
theorem hc11193573 : (K28Cubic.c1 : ZMod 1193573) ≠ 0 := by decide
theorem hpExp1193573 : ¬ 1193573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193603 : Nat.Prime 1193603 := by norm_num
theorem hc11193603 : (K28Cubic.c1 : ZMod 1193603) ≠ 0 := by decide
theorem hpExp1193603 : ¬ 1193603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193609 : Nat.Prime 1193609 := by norm_num
theorem hc11193609 : (K28Cubic.c1 : ZMod 1193609) ≠ 0 := by decide
theorem hpExp1193609 : ¬ 1193609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193617 : Nat.Prime 1193617 := by norm_num
theorem hc11193617 : (K28Cubic.c1 : ZMod 1193617) ≠ 0 := by decide
theorem hpExp1193617 : ¬ 1193617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193653 : Nat.Prime 1193653 := by norm_num
theorem hc11193653 : (K28Cubic.c1 : ZMod 1193653) ≠ 0 := by decide
theorem hpExp1193653 : ¬ 1193653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193663 : Nat.Prime 1193663 := by norm_num
theorem hc11193663 : (K28Cubic.c1 : ZMod 1193663) ≠ 0 := by decide
theorem hpExp1193663 : ¬ 1193663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193683 : Nat.Prime 1193683 := by norm_num
theorem hc11193683 : (K28Cubic.c1 : ZMod 1193683) ≠ 0 := by decide
theorem hpExp1193683 : ¬ 1193683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193693 : Nat.Prime 1193693 := by norm_num
theorem hc11193693 : (K28Cubic.c1 : ZMod 1193693) ≠ 0 := by decide
theorem hpExp1193693 : ¬ 1193693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193701 : Nat.Prime 1193701 := by norm_num
theorem hc11193701 : (K28Cubic.c1 : ZMod 1193701) ≠ 0 := by decide
theorem hpExp1193701 : ¬ 1193701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193707 : Nat.Prime 1193707 := by norm_num
theorem hc11193707 : (K28Cubic.c1 : ZMod 1193707) ≠ 0 := by decide
theorem hpExp1193707 : ¬ 1193707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193711 : Nat.Prime 1193711 := by norm_num
theorem hc11193711 : (K28Cubic.c1 : ZMod 1193711) ≠ 0 := by decide
theorem hpExp1193711 : ¬ 1193711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193729 : Nat.Prime 1193729 := by norm_num
theorem hc11193729 : (K28Cubic.c1 : ZMod 1193729) ≠ 0 := by decide
theorem hpExp1193729 : ¬ 1193729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193737 : Nat.Prime 1193737 := by norm_num
theorem hc11193737 : (K28Cubic.c1 : ZMod 1193737) ≠ 0 := by decide
theorem hpExp1193737 : ¬ 1193737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193741 : Nat.Prime 1193741 := by norm_num
theorem hc11193741 : (K28Cubic.c1 : ZMod 1193741) ≠ 0 := by decide
theorem hpExp1193741 : ¬ 1193741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193771 : Nat.Prime 1193771 := by norm_num
theorem hc11193771 : (K28Cubic.c1 : ZMod 1193771) ≠ 0 := by decide
theorem hpExp1193771 : ¬ 1193771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193783 : Nat.Prime 1193783 := by norm_num
theorem hc11193783 : (K28Cubic.c1 : ZMod 1193783) ≠ 0 := by decide
theorem hpExp1193783 : ¬ 1193783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193837 : Nat.Prime 1193837 := by norm_num
theorem hc11193837 : (K28Cubic.c1 : ZMod 1193837) ≠ 0 := by decide
theorem hpExp1193837 : ¬ 1193837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193839 : Nat.Prime 1193839 := by norm_num
theorem hc11193839 : (K28Cubic.c1 : ZMod 1193839) ≠ 0 := by decide
theorem hpExp1193839 : ¬ 1193839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193867 : Nat.Prime 1193867 := by norm_num
theorem hc11193867 : (K28Cubic.c1 : ZMod 1193867) ≠ 0 := by decide
theorem hpExp1193867 : ¬ 1193867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193939 : Nat.Prime 1193939 := by norm_num
theorem hc11193939 : (K28Cubic.c1 : ZMod 1193939) ≠ 0 := by decide
theorem hpExp1193939 : ¬ 1193939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193963 : Nat.Prime 1193963 := by norm_num
theorem hc11193963 : (K28Cubic.c1 : ZMod 1193963) ≠ 0 := by decide
theorem hpExp1193963 : ¬ 1193963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193989 : Nat.Prime 1193989 := by norm_num
theorem hc11193989 : (K28Cubic.c1 : ZMod 1193989) ≠ 0 := by decide
theorem hpExp1193989 : ¬ 1193989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1193993 : Nat.Prime 1193993 := by norm_num
theorem hc11193993 : (K28Cubic.c1 : ZMod 1193993) ≠ 0 := by decide
theorem hpExp1193993 : ¬ 1193993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1193993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194019 : Nat.Prime 1194019 := by norm_num
theorem hc11194019 : (K28Cubic.c1 : ZMod 1194019) ≠ 0 := by decide
theorem hpExp1194019 : ¬ 1194019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194031 : Nat.Prime 1194031 := by norm_num
theorem hc11194031 : (K28Cubic.c1 : ZMod 1194031) ≠ 0 := by decide
theorem hpExp1194031 : ¬ 1194031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194041 : Nat.Prime 1194041 := by norm_num
theorem hc11194041 : (K28Cubic.c1 : ZMod 1194041) ≠ 0 := by decide
theorem hpExp1194041 : ¬ 1194041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194103 : Nat.Prime 1194103 := by norm_num
theorem hc11194103 : (K28Cubic.c1 : ZMod 1194103) ≠ 0 := by decide
theorem hpExp1194103 : ¬ 1194103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194157 : Nat.Prime 1194157 := by norm_num
theorem hc11194157 : (K28Cubic.c1 : ZMod 1194157) ≠ 0 := by decide
theorem hpExp1194157 : ¬ 1194157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194161 : Nat.Prime 1194161 := by norm_num
theorem hc11194161 : (K28Cubic.c1 : ZMod 1194161) ≠ 0 := by decide
theorem hpExp1194161 : ¬ 1194161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194163 : Nat.Prime 1194163 := by norm_num
theorem hc11194163 : (K28Cubic.c1 : ZMod 1194163) ≠ 0 := by decide
theorem hpExp1194163 : ¬ 1194163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194203 : Nat.Prime 1194203 := by norm_num
theorem hc11194203 : (K28Cubic.c1 : ZMod 1194203) ≠ 0 := by decide
theorem hpExp1194203 : ¬ 1194203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194211 : Nat.Prime 1194211 := by norm_num
theorem hc11194211 : (K28Cubic.c1 : ZMod 1194211) ≠ 0 := by decide
theorem hpExp1194211 : ¬ 1194211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194241 : Nat.Prime 1194241 := by norm_num
theorem hc11194241 : (K28Cubic.c1 : ZMod 1194241) ≠ 0 := by decide
theorem hpExp1194241 : ¬ 1194241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194251 : Nat.Prime 1194251 := by norm_num
theorem hc11194251 : (K28Cubic.c1 : ZMod 1194251) ≠ 0 := by decide
theorem hpExp1194251 : ¬ 1194251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194253 : Nat.Prime 1194253 := by norm_num
theorem hc11194253 : (K28Cubic.c1 : ZMod 1194253) ≠ 0 := by decide
theorem hpExp1194253 : ¬ 1194253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194269 : Nat.Prime 1194269 := by norm_num
theorem hc11194269 : (K28Cubic.c1 : ZMod 1194269) ≠ 0 := by decide
theorem hpExp1194269 : ¬ 1194269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194311 : Nat.Prime 1194311 := by norm_num
theorem hc11194311 : (K28Cubic.c1 : ZMod 1194311) ≠ 0 := by decide
theorem hpExp1194311 : ¬ 1194311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194329 : Nat.Prime 1194329 := by norm_num
theorem hc11194329 : (K28Cubic.c1 : ZMod 1194329) ≠ 0 := by decide
theorem hpExp1194329 : ¬ 1194329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194341 : Nat.Prime 1194341 := by norm_num
theorem hc11194341 : (K28Cubic.c1 : ZMod 1194341) ≠ 0 := by decide
theorem hpExp1194341 : ¬ 1194341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194373 : Nat.Prime 1194373 := by norm_num
theorem hc11194373 : (K28Cubic.c1 : ZMod 1194373) ≠ 0 := by decide
theorem hpExp1194373 : ¬ 1194373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194379 : Nat.Prime 1194379 := by norm_num
theorem hc11194379 : (K28Cubic.c1 : ZMod 1194379) ≠ 0 := by decide
theorem hpExp1194379 : ¬ 1194379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194383 : Nat.Prime 1194383 := by norm_num
theorem hc11194383 : (K28Cubic.c1 : ZMod 1194383) ≠ 0 := by decide
theorem hpExp1194383 : ¬ 1194383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194407 : Nat.Prime 1194407 := by norm_num
theorem hc11194407 : (K28Cubic.c1 : ZMod 1194407) ≠ 0 := by decide
theorem hpExp1194407 : ¬ 1194407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194439 : Nat.Prime 1194439 := by norm_num
theorem hc11194439 : (K28Cubic.c1 : ZMod 1194439) ≠ 0 := by decide
theorem hpExp1194439 : ¬ 1194439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194443 : Nat.Prime 1194443 := by norm_num
theorem hc11194443 : (K28Cubic.c1 : ZMod 1194443) ≠ 0 := by decide
theorem hpExp1194443 : ¬ 1194443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194463 : Nat.Prime 1194463 := by norm_num
theorem hc11194463 : (K28Cubic.c1 : ZMod 1194463) ≠ 0 := by decide
theorem hpExp1194463 : ¬ 1194463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194493 : Nat.Prime 1194493 := by norm_num
theorem hc11194493 : (K28Cubic.c1 : ZMod 1194493) ≠ 0 := by decide
theorem hpExp1194493 : ¬ 1194493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194521 : Nat.Prime 1194521 := by norm_num
theorem hc11194521 : (K28Cubic.c1 : ZMod 1194521) ≠ 0 := by decide
theorem hpExp1194521 : ¬ 1194521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194541 : Nat.Prime 1194541 := by norm_num
theorem hc11194541 : (K28Cubic.c1 : ZMod 1194541) ≠ 0 := by decide
theorem hpExp1194541 : ¬ 1194541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194553 : Nat.Prime 1194553 := by norm_num
theorem hc11194553 : (K28Cubic.c1 : ZMod 1194553) ≠ 0 := by decide
theorem hpExp1194553 : ¬ 1194553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194581 : Nat.Prime 1194581 := by norm_num
theorem hc11194581 : (K28Cubic.c1 : ZMod 1194581) ≠ 0 := by decide
theorem hpExp1194581 : ¬ 1194581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194593 : Nat.Prime 1194593 := by norm_num
theorem hc11194593 : (K28Cubic.c1 : ZMod 1194593) ≠ 0 := by decide
theorem hpExp1194593 : ¬ 1194593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194631 : Nat.Prime 1194631 := by norm_num
theorem hc11194631 : (K28Cubic.c1 : ZMod 1194631) ≠ 0 := by decide
theorem hpExp1194631 : ¬ 1194631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194659 : Nat.Prime 1194659 := by norm_num
theorem hc11194659 : (K28Cubic.c1 : ZMod 1194659) ≠ 0 := by decide
theorem hpExp1194659 : ¬ 1194659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194667 : Nat.Prime 1194667 := by norm_num
theorem hc11194667 : (K28Cubic.c1 : ZMod 1194667) ≠ 0 := by decide
theorem hpExp1194667 : ¬ 1194667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194671 : Nat.Prime 1194671 := by norm_num
theorem hc11194671 : (K28Cubic.c1 : ZMod 1194671) ≠ 0 := by decide
theorem hpExp1194671 : ¬ 1194671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194679 : Nat.Prime 1194679 := by norm_num
theorem hc11194679 : (K28Cubic.c1 : ZMod 1194679) ≠ 0 := by decide
theorem hpExp1194679 : ¬ 1194679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194731 : Nat.Prime 1194731 := by norm_num
theorem hc11194731 : (K28Cubic.c1 : ZMod 1194731) ≠ 0 := by decide
theorem hpExp1194731 : ¬ 1194731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194733 : Nat.Prime 1194733 := by norm_num
theorem hc11194733 : (K28Cubic.c1 : ZMod 1194733) ≠ 0 := by decide
theorem hpExp1194733 : ¬ 1194733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194751 : Nat.Prime 1194751 := by norm_num
theorem hc11194751 : (K28Cubic.c1 : ZMod 1194751) ≠ 0 := by decide
theorem hpExp1194751 : ¬ 1194751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194757 : Nat.Prime 1194757 := by norm_num
theorem hc11194757 : (K28Cubic.c1 : ZMod 1194757) ≠ 0 := by decide
theorem hpExp1194757 : ¬ 1194757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194763 : Nat.Prime 1194763 := by norm_num
theorem hc11194763 : (K28Cubic.c1 : ZMod 1194763) ≠ 0 := by decide
theorem hpExp1194763 : ¬ 1194763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194769 : Nat.Prime 1194769 := by norm_num
theorem hc11194769 : (K28Cubic.c1 : ZMod 1194769) ≠ 0 := by decide
theorem hpExp1194769 : ¬ 1194769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194797 : Nat.Prime 1194797 := by norm_num
theorem hc11194797 : (K28Cubic.c1 : ZMod 1194797) ≠ 0 := by decide
theorem hpExp1194797 : ¬ 1194797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194799 : Nat.Prime 1194799 := by norm_num
theorem hc11194799 : (K28Cubic.c1 : ZMod 1194799) ≠ 0 := by decide
theorem hpExp1194799 : ¬ 1194799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194803 : Nat.Prime 1194803 := by norm_num
theorem hc11194803 : (K28Cubic.c1 : ZMod 1194803) ≠ 0 := by decide
theorem hpExp1194803 : ¬ 1194803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194857 : Nat.Prime 1194857 := by norm_num
theorem hc11194857 : (K28Cubic.c1 : ZMod 1194857) ≠ 0 := by decide
theorem hpExp1194857 : ¬ 1194857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194877 : Nat.Prime 1194877 := by norm_num
theorem hc11194877 : (K28Cubic.c1 : ZMod 1194877) ≠ 0 := by decide
theorem hpExp1194877 : ¬ 1194877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194883 : Nat.Prime 1194883 := by norm_num
theorem hc11194883 : (K28Cubic.c1 : ZMod 1194883) ≠ 0 := by decide
theorem hpExp1194883 : ¬ 1194883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194889 : Nat.Prime 1194889 := by norm_num
theorem hc11194889 : (K28Cubic.c1 : ZMod 1194889) ≠ 0 := by decide
theorem hpExp1194889 : ¬ 1194889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194899 : Nat.Prime 1194899 := by norm_num
theorem hc11194899 : (K28Cubic.c1 : ZMod 1194899) ≠ 0 := by decide
theorem hpExp1194899 : ¬ 1194899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194901 : Nat.Prime 1194901 := by norm_num
theorem hc11194901 : (K28Cubic.c1 : ZMod 1194901) ≠ 0 := by decide
theorem hpExp1194901 : ¬ 1194901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194923 : Nat.Prime 1194923 := by norm_num
theorem hc11194923 : (K28Cubic.c1 : ZMod 1194923) ≠ 0 := by decide
theorem hpExp1194923 : ¬ 1194923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194959 : Nat.Prime 1194959 := by norm_num
theorem hc11194959 : (K28Cubic.c1 : ZMod 1194959) ≠ 0 := by decide
theorem hpExp1194959 : ¬ 1194959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194961 : Nat.Prime 1194961 := by norm_num
theorem hc11194961 : (K28Cubic.c1 : ZMod 1194961) ≠ 0 := by decide
theorem hpExp1194961 : ¬ 1194961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194971 : Nat.Prime 1194971 := by norm_num
theorem hc11194971 : (K28Cubic.c1 : ZMod 1194971) ≠ 0 := by decide
theorem hpExp1194971 : ¬ 1194971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194979 : Nat.Prime 1194979 := by norm_num
theorem hc11194979 : (K28Cubic.c1 : ZMod 1194979) ≠ 0 := by decide
theorem hpExp1194979 : ¬ 1194979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1194997 : Nat.Prime 1194997 := by norm_num
theorem hc11194997 : (K28Cubic.c1 : ZMod 1194997) ≠ 0 := by decide
theorem hpExp1194997 : ¬ 1194997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1194997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195021 : Nat.Prime 1195021 := by norm_num
theorem hc11195021 : (K28Cubic.c1 : ZMod 1195021) ≠ 0 := by decide
theorem hpExp1195021 : ¬ 1195021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195031 : Nat.Prime 1195031 := by norm_num
theorem hc11195031 : (K28Cubic.c1 : ZMod 1195031) ≠ 0 := by decide
theorem hpExp1195031 : ¬ 1195031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195067 : Nat.Prime 1195067 := by norm_num
theorem hc11195067 : (K28Cubic.c1 : ZMod 1195067) ≠ 0 := by decide
theorem hpExp1195067 : ¬ 1195067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195091 : Nat.Prime 1195091 := by norm_num
theorem hc11195091 : (K28Cubic.c1 : ZMod 1195091) ≠ 0 := by decide
theorem hpExp1195091 : ¬ 1195091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195123 : Nat.Prime 1195123 := by norm_num
theorem hc11195123 : (K28Cubic.c1 : ZMod 1195123) ≠ 0 := by decide
theorem hpExp1195123 : ¬ 1195123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195127 : Nat.Prime 1195127 := by norm_num
theorem hc11195127 : (K28Cubic.c1 : ZMod 1195127) ≠ 0 := by decide
theorem hpExp1195127 : ¬ 1195127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195141 : Nat.Prime 1195141 := by norm_num
theorem hc11195141 : (K28Cubic.c1 : ZMod 1195141) ≠ 0 := by decide
theorem hpExp1195141 : ¬ 1195141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195153 : Nat.Prime 1195153 := by norm_num
theorem hc11195153 : (K28Cubic.c1 : ZMod 1195153) ≠ 0 := by decide
theorem hpExp1195153 : ¬ 1195153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195169 : Nat.Prime 1195169 := by norm_num
theorem hc11195169 : (K28Cubic.c1 : ZMod 1195169) ≠ 0 := by decide
theorem hpExp1195169 : ¬ 1195169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195189 : Nat.Prime 1195189 := by norm_num
theorem hc11195189 : (K28Cubic.c1 : ZMod 1195189) ≠ 0 := by decide
theorem hpExp1195189 : ¬ 1195189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195217 : Nat.Prime 1195217 := by norm_num
theorem hc11195217 : (K28Cubic.c1 : ZMod 1195217) ≠ 0 := by decide
theorem hpExp1195217 : ¬ 1195217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195223 : Nat.Prime 1195223 := by norm_num
theorem hc11195223 : (K28Cubic.c1 : ZMod 1195223) ≠ 0 := by decide
theorem hpExp1195223 : ¬ 1195223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195231 : Nat.Prime 1195231 := by norm_num
theorem hc11195231 : (K28Cubic.c1 : ZMod 1195231) ≠ 0 := by decide
theorem hpExp1195231 : ¬ 1195231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195237 : Nat.Prime 1195237 := by norm_num
theorem hc11195237 : (K28Cubic.c1 : ZMod 1195237) ≠ 0 := by decide
theorem hpExp1195237 : ¬ 1195237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195247 : Nat.Prime 1195247 := by norm_num
theorem hc11195247 : (K28Cubic.c1 : ZMod 1195247) ≠ 0 := by decide
theorem hpExp1195247 : ¬ 1195247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1195361 : Nat.Prime 1195361 := by norm_num
theorem hc11195361 : (K28Cubic.c1 : ZMod 1195361) ≠ 0 := by decide
theorem hpExp1195361 : ¬ 1195361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1195361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block92160

/-- Raw-root certificates 92160 through 92415; original columns are stored explicitly. -/
def cert92160 : Fin 256 → RootCert := ![
  { original := ⟨92177, by norm_num⟩, p := 1191767, hp := Block92160.hp1191767, r := 454149, t := 737867, hrt := by decide, hc1 := Block92160.hc11191767, hpExp := Block92160.hpExp1191767, ht := by decide },
  { original := ⟨92178, by norm_num⟩, p := 1191781, hp := Block92160.hp1191781, r := 249871, t := 447300, hrt := by decide, hc1 := Block92160.hc11191781, hpExp := Block92160.hpExp1191781, ht := by decide },
  { original := ⟨92179, by norm_num⟩, p := 1191781, hp := Block92160.hp1191781, r := 253955, t := 1174736, hrt := by decide, hc1 := Block92160.hc11191781, hpExp := Block92160.hpExp1191781, ht := by decide },
  { original := ⟨92180, by norm_num⟩, p := 1191781, hp := Block92160.hp1191781, r := 270974, t := 761526, hrt := by decide, hc1 := Block92160.hc11191781, hpExp := Block92160.hpExp1191781, ht := by decide },
  { original := ⟨92181, by norm_num⟩, p := 1191809, hp := Block92160.hp1191809, r := 153830, t := 548841, hrt := by decide, hc1 := Block92160.hc11191809, hpExp := Block92160.hpExp1191809, ht := by decide },
  { original := ⟨92182, by norm_num⟩, p := 1191899, hp := Block92160.hp1191899, r := 742094, t := 411851, hrt := by decide, hc1 := Block92160.hc11191899, hpExp := Block92160.hpExp1191899, ht := by decide },
  { original := ⟨92183, by norm_num⟩, p := 1191923, hp := Block92160.hp1191923, r := 429598, t := 948119, hrt := by decide, hc1 := Block92160.hc11191923, hpExp := Block92160.hpExp1191923, ht := by decide },
  { original := ⟨92184, by norm_num⟩, p := 1191937, hp := Block92160.hp1191937, r := 733795, t := 131943, hrt := by decide, hc1 := Block92160.hc11191937, hpExp := Block92160.hpExp1191937, ht := by decide },
  { original := ⟨92185, by norm_num⟩, p := 1191941, hp := Block92160.hp1191941, r := 71506, t := 91943, hrt := by decide, hc1 := Block92160.hc11191941, hpExp := Block92160.hpExp1191941, ht := by decide },
  { original := ⟨92186, by norm_num⟩, p := 1191941, hp := Block92160.hp1191941, r := 1090237, t := 1047976, hrt := by decide, hc1 := Block92160.hc11191941, hpExp := Block92160.hpExp1191941, ht := by decide },
  { original := ⟨92187, by norm_num⟩, p := 1191941, hp := Block92160.hp1191941, r := 1187238, t := 52022, hrt := by decide, hc1 := Block92160.hc11191941, hpExp := Block92160.hpExp1191941, ht := by decide },
  { original := ⟨92188, by norm_num⟩, p := 1191947, hp := Block92160.hp1191947, r := 929473, t := 452981, hrt := by decide, hc1 := Block92160.hc11191947, hpExp := Block92160.hpExp1191947, ht := by decide },
  { original := ⟨92189, by norm_num⟩, p := 1191973, hp := Block92160.hp1191973, r := 34446, t := 749480, hrt := by decide, hc1 := Block92160.hc11191973, hpExp := Block92160.hpExp1191973, ht := by decide },
  { original := ⟨92190, by norm_num⟩, p := 1191979, hp := Block92160.hp1191979, r := 130069, t := 83822, hrt := by decide, hc1 := Block92160.hc11191979, hpExp := Block92160.hpExp1191979, ht := by decide },
  { original := ⟨92191, by norm_num⟩, p := 1192039, hp := Block92160.hp1192039, r := 130747, t := 489780, hrt := by decide, hc1 := Block92160.hc11192039, hpExp := Block92160.hpExp1192039, ht := by decide },
  { original := ⟨92192, by norm_num⟩, p := 1192099, hp := Block92160.hp1192099, r := 273400, t := 235603, hrt := by decide, hc1 := Block92160.hc11192099, hpExp := Block92160.hpExp1192099, ht := by decide },
  { original := ⟨92193, by norm_num⟩, p := 1192099, hp := Block92160.hp1192099, r := 764670, t := 493187, hrt := by decide, hc1 := Block92160.hc11192099, hpExp := Block92160.hpExp1192099, ht := by decide },
  { original := ⟨92194, by norm_num⟩, p := 1192099, hp := Block92160.hp1192099, r := 793267, t := 463309, hrt := by decide, hc1 := Block92160.hc11192099, hpExp := Block92160.hpExp1192099, ht := by decide },
  { original := ⟨92195, by norm_num⟩, p := 1192127, hp := Block92160.hp1192127, r := 398892, t := 789642, hrt := by decide, hc1 := Block92160.hc11192127, hpExp := Block92160.hpExp1192127, ht := by decide },
  { original := ⟨92196, by norm_num⟩, p := 1192127, hp := Block92160.hp1192127, r := 1017478, t := 575773, hrt := by decide, hc1 := Block92160.hc11192127, hpExp := Block92160.hpExp1192127, ht := by decide },
  { original := ⟨92197, by norm_num⟩, p := 1192127, hp := Block92160.hp1192127, r := 1049932, t := 1018839, hrt := by decide, hc1 := Block92160.hc11192127, hpExp := Block92160.hpExp1192127, ht := by decide },
  { original := ⟨92198, by norm_num⟩, p := 1192151, hp := Block92160.hp1192151, r := 418450, t := 452003, hrt := by decide, hc1 := Block92160.hc11192151, hpExp := Block92160.hpExp1192151, ht := by decide },
  { original := ⟨92199, by norm_num⟩, p := 1192151, hp := Block92160.hp1192151, r := 442302, t := 350502, hrt := by decide, hc1 := Block92160.hc11192151, hpExp := Block92160.hpExp1192151, ht := by decide },
  { original := ⟨92200, by norm_num⟩, p := 1192151, hp := Block92160.hp1192151, r := 960628, t := 389646, hrt := by decide, hc1 := Block92160.hc11192151, hpExp := Block92160.hpExp1192151, ht := by decide },
  { original := ⟨92201, by norm_num⟩, p := 1192171, hp := Block92160.hp1192171, r := 501532, t := 842949, hrt := by decide, hc1 := Block92160.hc11192171, hpExp := Block92160.hpExp1192171, ht := by decide },
  { original := ⟨92202, by norm_num⟩, p := 1192181, hp := Block92160.hp1192181, r := 969583, t := 193331, hrt := by decide, hc1 := Block92160.hc11192181, hpExp := Block92160.hpExp1192181, ht := by decide },
  { original := ⟨92203, by norm_num⟩, p := 1192183, hp := Block92160.hp1192183, r := 780534, t := 399281, hrt := by decide, hc1 := Block92160.hc11192183, hpExp := Block92160.hpExp1192183, ht := by decide },
  { original := ⟨92204, by norm_num⟩, p := 1192183, hp := Block92160.hp1192183, r := 1016581, t := 481237, hrt := by decide, hc1 := Block92160.hc11192183, hpExp := Block92160.hpExp1192183, ht := by decide },
  { original := ⟨92205, by norm_num⟩, p := 1192183, hp := Block92160.hp1192183, r := 1086601, t := 311665, hrt := by decide, hc1 := Block92160.hc11192183, hpExp := Block92160.hpExp1192183, ht := by decide },
  { original := ⟨92206, by norm_num⟩, p := 1192201, hp := Block92160.hp1192201, r := 65559, t := 260624, hrt := by decide, hc1 := Block92160.hc11192201, hpExp := Block92160.hpExp1192201, ht := by decide },
  { original := ⟨92207, by norm_num⟩, p := 1192207, hp := Block92160.hp1192207, r := 553586, t := 765171, hrt := by decide, hc1 := Block92160.hc11192207, hpExp := Block92160.hpExp1192207, ht := by decide },
  { original := ⟨92208, by norm_num⟩, p := 1192241, hp := Block92160.hp1192241, r := 1142571, t := 51181, hrt := by decide, hc1 := Block92160.hc11192241, hpExp := Block92160.hpExp1192241, ht := by decide },
  { original := ⟨92209, by norm_num⟩, p := 1192253, hp := Block92160.hp1192253, r := 1044848, t := 590334, hrt := by decide, hc1 := Block92160.hc11192253, hpExp := Block92160.hpExp1192253, ht := by decide },
  { original := ⟨92210, by norm_num⟩, p := 1192259, hp := Block92160.hp1192259, r := 295359, t := 300926, hrt := by decide, hc1 := Block92160.hc11192259, hpExp := Block92160.hpExp1192259, ht := by decide },
  { original := ⟨92211, by norm_num⟩, p := 1192267, hp := Block92160.hp1192267, r := 731423, t := 278451, hrt := by decide, hc1 := Block92160.hc11192267, hpExp := Block92160.hpExp1192267, ht := by decide },
  { original := ⟨92212, by norm_num⟩, p := 1192337, hp := Block92160.hp1192337, r := 3312, t := 374385, hrt := by decide, hc1 := Block92160.hc11192337, hpExp := Block92160.hpExp1192337, ht := by decide },
  { original := ⟨92213, by norm_num⟩, p := 1192357, hp := Block92160.hp1192357, r := 72904, t := 132728, hrt := by decide, hc1 := Block92160.hc11192357, hpExp := Block92160.hpExp1192357, ht := by decide },
  { original := ⟨92214, by norm_num⟩, p := 1192357, hp := Block92160.hp1192357, r := 494439, t := 309105, hrt := by decide, hc1 := Block92160.hc11192357, hpExp := Block92160.hpExp1192357, ht := by decide },
  { original := ⟨92215, by norm_num⟩, p := 1192357, hp := Block92160.hp1192357, r := 1003442, t := 750524, hrt := by decide, hc1 := Block92160.hc11192357, hpExp := Block92160.hpExp1192357, ht := by decide },
  { original := ⟨92216, by norm_num⟩, p := 1192369, hp := Block92160.hp1192369, r := 93278, t := 656158, hrt := by decide, hc1 := Block92160.hc11192369, hpExp := Block92160.hpExp1192369, ht := by decide },
  { original := ⟨92217, by norm_num⟩, p := 1192391, hp := Block92160.hp1192391, r := 482875, t := 790975, hrt := by decide, hc1 := Block92160.hc11192391, hpExp := Block92160.hpExp1192391, ht := by decide },
  { original := ⟨92218, by norm_num⟩, p := 1192427, hp := Block92160.hp1192427, r := 65950, t := 673308, hrt := by decide, hc1 := Block92160.hc11192427, hpExp := Block92160.hpExp1192427, ht := by decide },
  { original := ⟨92219, by norm_num⟩, p := 1192469, hp := Block92160.hp1192469, r := 613756, t := 182408, hrt := by decide, hc1 := Block92160.hc11192469, hpExp := Block92160.hpExp1192469, ht := by decide },
  { original := ⟨92220, by norm_num⟩, p := 1192483, hp := Block92160.hp1192483, r := 782494, t := 177458, hrt := by decide, hc1 := Block92160.hc11192483, hpExp := Block92160.hpExp1192483, ht := by decide },
  { original := ⟨92221, by norm_num⟩, p := 1192517, hp := Block92160.hp1192517, r := 873436, t := 50514, hrt := by decide, hc1 := Block92160.hc11192517, hpExp := Block92160.hpExp1192517, ht := by decide },
  { original := ⟨92222, by norm_num⟩, p := 1192549, hp := Block92160.hp1192549, r := 770844, t := 892601, hrt := by decide, hc1 := Block92160.hc11192549, hpExp := Block92160.hpExp1192549, ht := by decide },
  { original := ⟨92223, by norm_num⟩, p := 1192559, hp := Block92160.hp1192559, r := 554143, t := 74097, hrt := by decide, hc1 := Block92160.hc11192559, hpExp := Block92160.hpExp1192559, ht := by decide },
  { original := ⟨92224, by norm_num⟩, p := 1192561, hp := Block92160.hp1192561, r := 693185, t := 147739, hrt := by decide, hc1 := Block92160.hc11192561, hpExp := Block92160.hpExp1192561, ht := by decide },
  { original := ⟨92225, by norm_num⟩, p := 1192561, hp := Block92160.hp1192561, r := 1000405, t := 188850, hrt := by decide, hc1 := Block92160.hc11192561, hpExp := Block92160.hpExp1192561, ht := by decide },
  { original := ⟨92226, by norm_num⟩, p := 1192561, hp := Block92160.hp1192561, r := 1075732, t := 855972, hrt := by decide, hc1 := Block92160.hc11192561, hpExp := Block92160.hpExp1192561, ht := by decide },
  { original := ⟨92227, by norm_num⟩, p := 1192571, hp := Block92160.hp1192571, r := 1052081, t := 904022, hrt := by decide, hc1 := Block92160.hc11192571, hpExp := Block92160.hpExp1192571, ht := by decide },
  { original := ⟨92228, by norm_num⟩, p := 1192579, hp := Block92160.hp1192579, r := 849609, t := 135384, hrt := by decide, hc1 := Block92160.hc11192579, hpExp := Block92160.hpExp1192579, ht := by decide },
  { original := ⟨92229, by norm_num⟩, p := 1192589, hp := Block92160.hp1192589, r := 519952, t := 591951, hrt := by decide, hc1 := Block92160.hc11192589, hpExp := Block92160.hpExp1192589, ht := by decide },
  { original := ⟨92230, by norm_num⟩, p := 1192603, hp := Block92160.hp1192603, r := 569355, t := 900055, hrt := by decide, hc1 := Block92160.hc11192603, hpExp := Block92160.hpExp1192603, ht := by decide },
  { original := ⟨92231, by norm_num⟩, p := 1192673, hp := Block92160.hp1192673, r := 383653, t := 1047216, hrt := by decide, hc1 := Block92160.hc11192673, hpExp := Block92160.hpExp1192673, ht := by decide },
  { original := ⟨92232, by norm_num⟩, p := 1192679, hp := Block92160.hp1192679, r := 1151979, t := 796734, hrt := by decide, hc1 := Block92160.hc11192679, hpExp := Block92160.hpExp1192679, ht := by decide },
  { original := ⟨92233, by norm_num⟩, p := 1192699, hp := Block92160.hp1192699, r := 941220, t := 62250, hrt := by decide, hc1 := Block92160.hc11192699, hpExp := Block92160.hpExp1192699, ht := by decide },
  { original := ⟨92234, by norm_num⟩, p := 1192781, hp := Block92160.hp1192781, r := 633038, t := 1177553, hrt := by decide, hc1 := Block92160.hc11192781, hpExp := Block92160.hpExp1192781, ht := by decide },
  { original := ⟨92235, by norm_num⟩, p := 1192781, hp := Block92160.hp1192781, r := 1037298, t := 14135, hrt := by decide, hc1 := Block92160.hc11192781, hpExp := Block92160.hpExp1192781, ht := by decide },
  { original := ⟨92236, by norm_num⟩, p := 1192781, hp := Block92160.hp1192781, r := 1162445, t := 1093, hrt := by decide, hc1 := Block92160.hc11192781, hpExp := Block92160.hpExp1192781, ht := by decide },
  { original := ⟨92237, by norm_num⟩, p := 1192811, hp := Block92160.hp1192811, r := 806081, t := 419531, hrt := by decide, hc1 := Block92160.hc11192811, hpExp := Block92160.hpExp1192811, ht := by decide },
  { original := ⟨92238, by norm_num⟩, p := 1192817, hp := Block92160.hp1192817, r := 581466, t := 854507, hrt := by decide, hc1 := Block92160.hc11192817, hpExp := Block92160.hpExp1192817, ht := by decide },
  { original := ⟨92239, by norm_num⟩, p := 1192823, hp := Block92160.hp1192823, r := 1124755, t := 536565, hrt := by decide, hc1 := Block92160.hc11192823, hpExp := Block92160.hpExp1192823, ht := by decide },
  { original := ⟨92240, by norm_num⟩, p := 1192837, hp := Block92160.hp1192837, r := 1174255, t := 645303, hrt := by decide, hc1 := Block92160.hc11192837, hpExp := Block92160.hpExp1192837, ht := by decide },
  { original := ⟨92241, by norm_num⟩, p := 1192847, hp := Block92160.hp1192847, r := 117711, t := 554863, hrt := by decide, hc1 := Block92160.hc11192847, hpExp := Block92160.hpExp1192847, ht := by decide },
  { original := ⟨92242, by norm_num⟩, p := 1192883, hp := Block92160.hp1192883, r := 293162, t := 278388, hrt := by decide, hc1 := Block92160.hc11192883, hpExp := Block92160.hpExp1192883, ht := by decide },
  { original := ⟨92243, by norm_num⟩, p := 1192889, hp := Block92160.hp1192889, r := 129983, t := 525395, hrt := by decide, hc1 := Block92160.hc11192889, hpExp := Block92160.hpExp1192889, ht := by decide },
  { original := ⟨92244, by norm_num⟩, p := 1192889, hp := Block92160.hp1192889, r := 387786, t := 1057000, hrt := by decide, hc1 := Block92160.hc11192889, hpExp := Block92160.hpExp1192889, ht := by decide },
  { original := ⟨92245, by norm_num⟩, p := 1192889, hp := Block92160.hp1192889, r := 660499, t := 803383, hrt := by decide, hc1 := Block92160.hc11192889, hpExp := Block92160.hpExp1192889, ht := by decide },
  { original := ⟨92246, by norm_num⟩, p := 1192897, hp := Block92160.hp1192897, r := 626948, t := 359745, hrt := by decide, hc1 := Block92160.hc11192897, hpExp := Block92160.hpExp1192897, ht := by decide },
  { original := ⟨92247, by norm_num⟩, p := 1192903, hp := Block92160.hp1192903, r := 1171111, t := 535746, hrt := by decide, hc1 := Block92160.hc11192903, hpExp := Block92160.hpExp1192903, ht := by decide },
  { original := ⟨92248, by norm_num⟩, p := 1192909, hp := Block92160.hp1192909, r := 160114, t := 655181, hrt := by decide, hc1 := Block92160.hc11192909, hpExp := Block92160.hpExp1192909, ht := by decide },
  { original := ⟨92249, by norm_num⟩, p := 1192927, hp := Block92160.hp1192927, r := 1146006, t := 529984, hrt := by decide, hc1 := Block92160.hc11192927, hpExp := Block92160.hpExp1192927, ht := by decide },
  { original := ⟨92250, by norm_num⟩, p := 1192937, hp := Block92160.hp1192937, r := 990192, t := 720742, hrt := by decide, hc1 := Block92160.hc11192937, hpExp := Block92160.hpExp1192937, ht := by decide },
  { original := ⟨92251, by norm_num⟩, p := 1192967, hp := Block92160.hp1192967, r := 84062, t := 771406, hrt := by decide, hc1 := Block92160.hc11192967, hpExp := Block92160.hpExp1192967, ht := by decide },
  { original := ⟨92252, by norm_num⟩, p := 1192969, hp := Block92160.hp1192969, r := 230651, t := 292350, hrt := by decide, hc1 := Block92160.hc11192969, hpExp := Block92160.hpExp1192969, ht := by decide },
  { original := ⟨92253, by norm_num⟩, p := 1193047, hp := Block92160.hp1193047, r := 860130, t := 505391, hrt := by decide, hc1 := Block92160.hc11193047, hpExp := Block92160.hpExp1193047, ht := by decide },
  { original := ⟨92254, by norm_num⟩, p := 1193057, hp := Block92160.hp1193057, r := 368691, t := 820889, hrt := by decide, hc1 := Block92160.hc11193057, hpExp := Block92160.hpExp1193057, ht := by decide },
  { original := ⟨92255, by norm_num⟩, p := 1193081, hp := Block92160.hp1193081, r := 208723, t := 523959, hrt := by decide, hc1 := Block92160.hc11193081, hpExp := Block92160.hpExp1193081, ht := by decide },
  { original := ⟨92256, by norm_num⟩, p := 1193081, hp := Block92160.hp1193081, r := 594703, t := 440133, hrt := by decide, hc1 := Block92160.hc11193081, hpExp := Block92160.hpExp1193081, ht := by decide },
  { original := ⟨92257, by norm_num⟩, p := 1193081, hp := Block92160.hp1193081, r := 862484, t := 228989, hrt := by decide, hc1 := Block92160.hc11193081, hpExp := Block92160.hpExp1193081, ht := by decide },
  { original := ⟨92258, by norm_num⟩, p := 1193107, hp := Block92160.hp1193107, r := 618025, t := 760938, hrt := by decide, hc1 := Block92160.hc11193107, hpExp := Block92160.hpExp1193107, ht := by decide },
  { original := ⟨92259, by norm_num⟩, p := 1193119, hp := Block92160.hp1193119, r := 1162608, t := 1058126, hrt := by decide, hc1 := Block92160.hc11193119, hpExp := Block92160.hpExp1193119, ht := by decide },
  { original := ⟨92260, by norm_num⟩, p := 1193123, hp := Block92160.hp1193123, r := 423719, t := 567142, hrt := by decide, hc1 := Block92160.hc11193123, hpExp := Block92160.hpExp1193123, ht := by decide },
  { original := ⟨92261, by norm_num⟩, p := 1193131, hp := Block92160.hp1193131, r := 83785, t := 866956, hrt := by decide, hc1 := Block92160.hc11193131, hpExp := Block92160.hpExp1193131, ht := by decide },
  { original := ⟨92262, by norm_num⟩, p := 1193131, hp := Block92160.hp1193131, r := 1003963, t := 296196, hrt := by decide, hc1 := Block92160.hc11193131, hpExp := Block92160.hpExp1193131, ht := by decide },
  { original := ⟨92263, by norm_num⟩, p := 1193131, hp := Block92160.hp1193131, r := 1143412, t := 29979, hrt := by decide, hc1 := Block92160.hc11193131, hpExp := Block92160.hpExp1193131, ht := by decide },
  { original := ⟨92264, by norm_num⟩, p := 1193149, hp := Block92160.hp1193149, r := 443538, t := 702081, hrt := by decide, hc1 := Block92160.hc11193149, hpExp := Block92160.hpExp1193149, ht := by decide },
  { original := ⟨92265, by norm_num⟩, p := 1193161, hp := Block92160.hp1193161, r := 700832, t := 1132161, hrt := by decide, hc1 := Block92160.hc11193161, hpExp := Block92160.hpExp1193161, ht := by decide },
  { original := ⟨92266, by norm_num⟩, p := 1193173, hp := Block92160.hp1193173, r := 196722, t := 1077352, hrt := by decide, hc1 := Block92160.hc11193173, hpExp := Block92160.hpExp1193173, ht := by decide },
  { original := ⟨92267, by norm_num⟩, p := 1193239, hp := Block92160.hp1193239, r := 162586, t := 476376, hrt := by decide, hc1 := Block92160.hc11193239, hpExp := Block92160.hpExp1193239, ht := by decide },
  { original := ⟨92268, by norm_num⟩, p := 1193243, hp := Block92160.hp1193243, r := 1095371, t := 854575, hrt := by decide, hc1 := Block92160.hc11193243, hpExp := Block92160.hpExp1193243, ht := by decide },
  { original := ⟨92269, by norm_num⟩, p := 1193299, hp := Block92160.hp1193299, r := 537492, t := 70346, hrt := by decide, hc1 := Block92160.hc11193299, hpExp := Block92160.hpExp1193299, ht := by decide },
  { original := ⟨92270, by norm_num⟩, p := 1193299, hp := Block92160.hp1193299, r := 1185900, t := 1019204, hrt := by decide, hc1 := Block92160.hc11193299, hpExp := Block92160.hpExp1193299, ht := by decide },
  { original := ⟨92271, by norm_num⟩, p := 1193299, hp := Block92160.hp1193299, r := 1186460, t := 103749, hrt := by decide, hc1 := Block92160.hc11193299, hpExp := Block92160.hpExp1193299, ht := by decide },
  { original := ⟨92272, by norm_num⟩, p := 1193329, hp := Block92160.hp1193329, r := 668191, t := 972344, hrt := by decide, hc1 := Block92160.hc11193329, hpExp := Block92160.hpExp1193329, ht := by decide },
  { original := ⟨92273, by norm_num⟩, p := 1193351, hp := Block92160.hp1193351, r := 693891, t := 163305, hrt := by decide, hc1 := Block92160.hc11193351, hpExp := Block92160.hpExp1193351, ht := by decide },
  { original := ⟨92274, by norm_num⟩, p := 1193363, hp := Block92160.hp1193363, r := 562372, t := 288748, hrt := by decide, hc1 := Block92160.hc11193363, hpExp := Block92160.hpExp1193363, ht := by decide },
  { original := ⟨92275, by norm_num⟩, p := 1193369, hp := Block92160.hp1193369, r := 1119019, t := 345563, hrt := by decide, hc1 := Block92160.hc11193369, hpExp := Block92160.hpExp1193369, ht := by decide },
  { original := ⟨92276, by norm_num⟩, p := 1193399, hp := Block92160.hp1193399, r := 794388, t := 177260, hrt := by decide, hc1 := Block92160.hc11193399, hpExp := Block92160.hpExp1193399, ht := by decide },
  { original := ⟨92277, by norm_num⟩, p := 1193429, hp := Block92160.hp1193429, r := 123925, t := 1070680, hrt := by decide, hc1 := Block92160.hc11193429, hpExp := Block92160.hpExp1193429, ht := by decide },
  { original := ⟨92278, by norm_num⟩, p := 1193431, hp := Block92160.hp1193431, r := 659623, t := 1173256, hrt := by decide, hc1 := Block92160.hc11193431, hpExp := Block92160.hpExp1193431, ht := by decide },
  { original := ⟨92279, by norm_num⟩, p := 1193473, hp := Block92160.hp1193473, r := 664187, t := 836035, hrt := by decide, hc1 := Block92160.hc11193473, hpExp := Block92160.hpExp1193473, ht := by decide },
  { original := ⟨92280, by norm_num⟩, p := 1193483, hp := Block92160.hp1193483, r := 442511, t := 642699, hrt := by decide, hc1 := Block92160.hc11193483, hpExp := Block92160.hpExp1193483, ht := by decide },
  { original := ⟨92281, by norm_num⟩, p := 1193483, hp := Block92160.hp1193483, r := 574719, t := 789289, hrt := by decide, hc1 := Block92160.hc11193483, hpExp := Block92160.hpExp1193483, ht := by decide },
  { original := ⟨92282, by norm_num⟩, p := 1193483, hp := Block92160.hp1193483, r := 939466, t := 954978, hrt := by decide, hc1 := Block92160.hc11193483, hpExp := Block92160.hpExp1193483, ht := by decide },
  { original := ⟨92283, by norm_num⟩, p := 1193497, hp := Block92160.hp1193497, r := 1014752, t := 794699, hrt := by decide, hc1 := Block92160.hc11193497, hpExp := Block92160.hpExp1193497, ht := by decide },
  { original := ⟨92284, by norm_num⟩, p := 1193501, hp := Block92160.hp1193501, r := 55538, t := 495594, hrt := by decide, hc1 := Block92160.hc11193501, hpExp := Block92160.hpExp1193501, ht := by decide },
  { original := ⟨92285, by norm_num⟩, p := 1193501, hp := Block92160.hp1193501, r := 164435, t := 1181848, hrt := by decide, hc1 := Block92160.hc11193501, hpExp := Block92160.hpExp1193501, ht := by decide },
  { original := ⟨92286, by norm_num⟩, p := 1193501, hp := Block92160.hp1193501, r := 603195, t := 709560, hrt := by decide, hc1 := Block92160.hc11193501, hpExp := Block92160.hpExp1193501, ht := by decide },
  { original := ⟨92287, by norm_num⟩, p := 1193503, hp := Block92160.hp1193503, r := 666345, t := 344057, hrt := by decide, hc1 := Block92160.hc11193503, hpExp := Block92160.hpExp1193503, ht := by decide },
  { original := ⟨92288, by norm_num⟩, p := 1193513, hp := Block92160.hp1193513, r := 863717, t := 471182, hrt := by decide, hc1 := Block92160.hc11193513, hpExp := Block92160.hpExp1193513, ht := by decide },
  { original := ⟨92289, by norm_num⟩, p := 1193513, hp := Block92160.hp1193513, r := 932660, t := 635219, hrt := by decide, hc1 := Block92160.hc11193513, hpExp := Block92160.hpExp1193513, ht := by decide },
  { original := ⟨92290, by norm_num⟩, p := 1193513, hp := Block92160.hp1193513, r := 959928, t := 87112, hrt := by decide, hc1 := Block92160.hc11193513, hpExp := Block92160.hpExp1193513, ht := by decide },
  { original := ⟨92291, by norm_num⟩, p := 1193557, hp := Block92160.hp1193557, r := 85358, t := 1005130, hrt := by decide, hc1 := Block92160.hc11193557, hpExp := Block92160.hpExp1193557, ht := by decide },
  { original := ⟨92292, by norm_num⟩, p := 1193567, hp := Block92160.hp1193567, r := 186553, t := 1113735, hrt := by decide, hc1 := Block92160.hc11193567, hpExp := Block92160.hpExp1193567, ht := by decide },
  { original := ⟨92293, by norm_num⟩, p := 1193573, hp := Block92160.hp1193573, r := 509505, t := 1108855, hrt := by decide, hc1 := Block92160.hc11193573, hpExp := Block92160.hpExp1193573, ht := by decide },
  { original := ⟨92294, by norm_num⟩, p := 1193603, hp := Block92160.hp1193603, r := 25754, t := 448322, hrt := by decide, hc1 := Block92160.hc11193603, hpExp := Block92160.hpExp1193603, ht := by decide },
  { original := ⟨92295, by norm_num⟩, p := 1193609, hp := Block92160.hp1193609, r := 1011951, t := 253729, hrt := by decide, hc1 := Block92160.hc11193609, hpExp := Block92160.hpExp1193609, ht := by decide },
  { original := ⟨92296, by norm_num⟩, p := 1193617, hp := Block92160.hp1193617, r := 758325, t := 351437, hrt := by decide, hc1 := Block92160.hc11193617, hpExp := Block92160.hpExp1193617, ht := by decide },
  { original := ⟨92297, by norm_num⟩, p := 1193653, hp := Block92160.hp1193653, r := 163744, t := 922786, hrt := by decide, hc1 := Block92160.hc11193653, hpExp := Block92160.hpExp1193653, ht := by decide },
  { original := ⟨92298, by norm_num⟩, p := 1193653, hp := Block92160.hp1193653, r := 362446, t := 437688, hrt := by decide, hc1 := Block92160.hc11193653, hpExp := Block92160.hpExp1193653, ht := by decide },
  { original := ⟨92299, by norm_num⟩, p := 1193653, hp := Block92160.hp1193653, r := 724298, t := 1026832, hrt := by decide, hc1 := Block92160.hc11193653, hpExp := Block92160.hpExp1193653, ht := by decide },
  { original := ⟨92300, by norm_num⟩, p := 1193663, hp := Block92160.hp1193663, r := 667165, t := 86969, hrt := by decide, hc1 := Block92160.hc11193663, hpExp := Block92160.hpExp1193663, ht := by decide },
  { original := ⟨92301, by norm_num⟩, p := 1193683, hp := Block92160.hp1193683, r := 1093258, t := 933544, hrt := by decide, hc1 := Block92160.hc11193683, hpExp := Block92160.hpExp1193683, ht := by decide },
  { original := ⟨92302, by norm_num⟩, p := 1193693, hp := Block92160.hp1193693, r := 511475, t := 1089509, hrt := by decide, hc1 := Block92160.hc11193693, hpExp := Block92160.hpExp1193693, ht := by decide },
  { original := ⟨92303, by norm_num⟩, p := 1193701, hp := Block92160.hp1193701, r := 376894, t := 233892, hrt := by decide, hc1 := Block92160.hc11193701, hpExp := Block92160.hpExp1193701, ht := by decide },
  { original := ⟨92304, by norm_num⟩, p := 1193707, hp := Block92160.hp1193707, r := 56371, t := 454554, hrt := by decide, hc1 := Block92160.hc11193707, hpExp := Block92160.hpExp1193707, ht := by decide },
  { original := ⟨92305, by norm_num⟩, p := 1193707, hp := Block92160.hp1193707, r := 295367, t := 270827, hrt := by decide, hc1 := Block92160.hc11193707, hpExp := Block92160.hpExp1193707, ht := by decide },
  { original := ⟨92306, by norm_num⟩, p := 1193707, hp := Block92160.hp1193707, r := 364426, t := 468326, hrt := by decide, hc1 := Block92160.hc11193707, hpExp := Block92160.hpExp1193707, ht := by decide },
  { original := ⟨92307, by norm_num⟩, p := 1193711, hp := Block92160.hp1193711, r := 1134918, t := 1166062, hrt := by decide, hc1 := Block92160.hc11193711, hpExp := Block92160.hpExp1193711, ht := by decide },
  { original := ⟨92308, by norm_num⟩, p := 1193729, hp := Block92160.hp1193729, r := 1008356, t := 768186, hrt := by decide, hc1 := Block92160.hc11193729, hpExp := Block92160.hpExp1193729, ht := by decide },
  { original := ⟨92309, by norm_num⟩, p := 1193737, hp := Block92160.hp1193737, r := 420473, t := 978680, hrt := by decide, hc1 := Block92160.hc11193737, hpExp := Block92160.hpExp1193737, ht := by decide },
  { original := ⟨92310, by norm_num⟩, p := 1193737, hp := Block92160.hp1193737, r := 919168, t := 785474, hrt := by decide, hc1 := Block92160.hc11193737, hpExp := Block92160.hpExp1193737, ht := by decide },
  { original := ⟨92311, by norm_num⟩, p := 1193737, hp := Block92160.hp1193737, r := 1126690, t := 623320, hrt := by decide, hc1 := Block92160.hc11193737, hpExp := Block92160.hpExp1193737, ht := by decide },
  { original := ⟨92312, by norm_num⟩, p := 1193741, hp := Block92160.hp1193741, r := 513029, t := 716221, hrt := by decide, hc1 := Block92160.hc11193741, hpExp := Block92160.hpExp1193741, ht := by decide },
  { original := ⟨92313, by norm_num⟩, p := 1193771, hp := Block92160.hp1193771, r := 1050444, t := 511861, hrt := by decide, hc1 := Block92160.hc11193771, hpExp := Block92160.hpExp1193771, ht := by decide },
  { original := ⟨92314, by norm_num⟩, p := 1193783, hp := Block92160.hp1193783, r := 864100, t := 1188236, hrt := by decide, hc1 := Block92160.hc11193783, hpExp := Block92160.hpExp1193783, ht := by decide },
  { original := ⟨92315, by norm_num⟩, p := 1193837, hp := Block92160.hp1193837, r := 37117, t := 383624, hrt := by decide, hc1 := Block92160.hc11193837, hpExp := Block92160.hpExp1193837, ht := by decide },
  { original := ⟨92316, by norm_num⟩, p := 1193839, hp := Block92160.hp1193839, r := 591149, t := 959927, hrt := by decide, hc1 := Block92160.hc11193839, hpExp := Block92160.hpExp1193839, ht := by decide },
  { original := ⟨92317, by norm_num⟩, p := 1193867, hp := Block92160.hp1193867, r := 518987, t := 932576, hrt := by decide, hc1 := Block92160.hc11193867, hpExp := Block92160.hpExp1193867, ht := by decide },
  { original := ⟨92318, by norm_num⟩, p := 1193939, hp := Block92160.hp1193939, r := 340378, t := 756959, hrt := by decide, hc1 := Block92160.hc11193939, hpExp := Block92160.hpExp1193939, ht := by decide },
  { original := ⟨92319, by norm_num⟩, p := 1193939, hp := Block92160.hp1193939, r := 575785, t := 532460, hrt := by decide, hc1 := Block92160.hc11193939, hpExp := Block92160.hpExp1193939, ht := by decide },
  { original := ⟨92320, by norm_num⟩, p := 1193939, hp := Block92160.hp1193939, r := 603434, t := 1098459, hrt := by decide, hc1 := Block92160.hc11193939, hpExp := Block92160.hpExp1193939, ht := by decide },
  { original := ⟨92321, by norm_num⟩, p := 1193963, hp := Block92160.hp1193963, r := 585588, t := 684751, hrt := by decide, hc1 := Block92160.hc11193963, hpExp := Block92160.hpExp1193963, ht := by decide },
  { original := ⟨92322, by norm_num⟩, p := 1193989, hp := Block92160.hp1193989, r := 406366, t := 724578, hrt := by decide, hc1 := Block92160.hc11193989, hpExp := Block92160.hpExp1193989, ht := by decide },
  { original := ⟨92323, by norm_num⟩, p := 1193993, hp := Block92160.hp1193993, r := 161448, t := 985127, hrt := by decide, hc1 := Block92160.hc11193993, hpExp := Block92160.hpExp1193993, ht := by decide },
  { original := ⟨92324, by norm_num⟩, p := 1194019, hp := Block92160.hp1194019, r := 287345, t := 1129096, hrt := by decide, hc1 := Block92160.hc11194019, hpExp := Block92160.hpExp1194019, ht := by decide },
  { original := ⟨92325, by norm_num⟩, p := 1194031, hp := Block92160.hp1194031, r := 402922, t := 144399, hrt := by decide, hc1 := Block92160.hc11194031, hpExp := Block92160.hpExp1194031, ht := by decide },
  { original := ⟨92326, by norm_num⟩, p := 1194041, hp := Block92160.hp1194041, r := 910742, t := 98668, hrt := by decide, hc1 := Block92160.hc11194041, hpExp := Block92160.hpExp1194041, ht := by decide },
  { original := ⟨92327, by norm_num⟩, p := 1194103, hp := Block92160.hp1194103, r := 703569, t := 519860, hrt := by decide, hc1 := Block92160.hc11194103, hpExp := Block92160.hpExp1194103, ht := by decide },
  { original := ⟨92328, by norm_num⟩, p := 1194157, hp := Block92160.hp1194157, r := 30696, t := 995678, hrt := by decide, hc1 := Block92160.hc11194157, hpExp := Block92160.hpExp1194157, ht := by decide },
  { original := ⟨92329, by norm_num⟩, p := 1194161, hp := Block92160.hp1194161, r := 405909, t := 179923, hrt := by decide, hc1 := Block92160.hc11194161, hpExp := Block92160.hpExp1194161, ht := by decide },
  { original := ⟨92330, by norm_num⟩, p := 1194163, hp := Block92160.hp1194163, r := 637360, t := 1018290, hrt := by decide, hc1 := Block92160.hc11194163, hpExp := Block92160.hpExp1194163, ht := by decide },
  { original := ⟨92331, by norm_num⟩, p := 1194203, hp := Block92160.hp1194203, r := 1149162, t := 1108471, hrt := by decide, hc1 := Block92160.hc11194203, hpExp := Block92160.hpExp1194203, ht := by decide },
  { original := ⟨92332, by norm_num⟩, p := 1194211, hp := Block92160.hp1194211, r := 143227, t := 802752, hrt := by decide, hc1 := Block92160.hc11194211, hpExp := Block92160.hpExp1194211, ht := by decide },
  { original := ⟨92333, by norm_num⟩, p := 1194241, hp := Block92160.hp1194241, r := 92188, t := 450984, hrt := by decide, hc1 := Block92160.hc11194241, hpExp := Block92160.hpExp1194241, ht := by decide },
  { original := ⟨92334, by norm_num⟩, p := 1194241, hp := Block92160.hp1194241, r := 1049678, t := 570181, hrt := by decide, hc1 := Block92160.hc11194241, hpExp := Block92160.hpExp1194241, ht := by decide },
  { original := ⟨92335, by norm_num⟩, p := 1194241, hp := Block92160.hp1194241, r := 1114117, t := 173076, hrt := by decide, hc1 := Block92160.hc11194241, hpExp := Block92160.hpExp1194241, ht := by decide },
  { original := ⟨92336, by norm_num⟩, p := 1194251, hp := Block92160.hp1194251, r := 1125573, t := 1006656, hrt := by decide, hc1 := Block92160.hc11194251, hpExp := Block92160.hpExp1194251, ht := by decide },
  { original := ⟨92337, by norm_num⟩, p := 1194253, hp := Block92160.hp1194253, r := 700444, t := 981194, hrt := by decide, hc1 := Block92160.hc11194253, hpExp := Block92160.hpExp1194253, ht := by decide },
  { original := ⟨92338, by norm_num⟩, p := 1194253, hp := Block92160.hp1194253, r := 1116437, t := 610902, hrt := by decide, hc1 := Block92160.hc11194253, hpExp := Block92160.hpExp1194253, ht := by decide },
  { original := ⟨92339, by norm_num⟩, p := 1194253, hp := Block92160.hp1194253, r := 1123849, t := 796410, hrt := by decide, hc1 := Block92160.hc11194253, hpExp := Block92160.hpExp1194253, ht := by decide },
  { original := ⟨92340, by norm_num⟩, p := 1194269, hp := Block92160.hp1194269, r := 1124430, t := 792816, hrt := by decide, hc1 := Block92160.hc11194269, hpExp := Block92160.hpExp1194269, ht := by decide },
  { original := ⟨92341, by norm_num⟩, p := 1194311, hp := Block92160.hp1194311, r := 489666, t := 963863, hrt := by decide, hc1 := Block92160.hc11194311, hpExp := Block92160.hpExp1194311, ht := by decide },
  { original := ⟨92342, by norm_num⟩, p := 1194329, hp := Block92160.hp1194329, r := 516588, t := 181224, hrt := by decide, hc1 := Block92160.hc11194329, hpExp := Block92160.hpExp1194329, ht := by decide },
  { original := ⟨92343, by norm_num⟩, p := 1194329, hp := Block92160.hp1194329, r := 865448, t := 197342, hrt := by decide, hc1 := Block92160.hc11194329, hpExp := Block92160.hpExp1194329, ht := by decide },
  { original := ⟨92344, by norm_num⟩, p := 1194329, hp := Block92160.hp1194329, r := 1174957, t := 815763, hrt := by decide, hc1 := Block92160.hc11194329, hpExp := Block92160.hpExp1194329, ht := by decide },
  { original := ⟨92345, by norm_num⟩, p := 1194341, hp := Block92160.hp1194341, r := 1135341, t := 949658, hrt := by decide, hc1 := Block92160.hc11194341, hpExp := Block92160.hpExp1194341, ht := by decide },
  { original := ⟨92346, by norm_num⟩, p := 1194373, hp := Block92160.hp1194373, r := 604842, t := 574734, hrt := by decide, hc1 := Block92160.hc11194373, hpExp := Block92160.hpExp1194373, ht := by decide },
  { original := ⟨92347, by norm_num⟩, p := 1194373, hp := Block92160.hp1194373, r := 866372, t := 902199, hrt := by decide, hc1 := Block92160.hc11194373, hpExp := Block92160.hpExp1194373, ht := by decide },
  { original := ⟨92348, by norm_num⟩, p := 1194373, hp := Block92160.hp1194373, r := 1134269, t := 911813, hrt := by decide, hc1 := Block92160.hc11194373, hpExp := Block92160.hpExp1194373, ht := by decide },
  { original := ⟨92349, by norm_num⟩, p := 1194379, hp := Block92160.hp1194379, r := 224048, t := 263110, hrt := by decide, hc1 := Block92160.hc11194379, hpExp := Block92160.hpExp1194379, ht := by decide },
  { original := ⟨92350, by norm_num⟩, p := 1194383, hp := Block92160.hp1194383, r := 369504, t := 31493, hrt := by decide, hc1 := Block92160.hc11194383, hpExp := Block92160.hpExp1194383, ht := by decide },
  { original := ⟨92351, by norm_num⟩, p := 1194407, hp := Block92160.hp1194407, r := 147375, t := 314170, hrt := by decide, hc1 := Block92160.hc11194407, hpExp := Block92160.hpExp1194407, ht := by decide },
  { original := ⟨92352, by norm_num⟩, p := 1194439, hp := Block92160.hp1194439, r := 460974, t := 892212, hrt := by decide, hc1 := Block92160.hc11194439, hpExp := Block92160.hpExp1194439, ht := by decide },
  { original := ⟨92353, by norm_num⟩, p := 1194443, hp := Block92160.hp1194443, r := 370884, t := 218455, hrt := by decide, hc1 := Block92160.hc11194443, hpExp := Block92160.hpExp1194443, ht := by decide },
  { original := ⟨92354, by norm_num⟩, p := 1194463, hp := Block92160.hp1194463, r := 311156, t := 1031775, hrt := by decide, hc1 := Block92160.hc11194463, hpExp := Block92160.hpExp1194463, ht := by decide },
  { original := ⟨92355, by norm_num⟩, p := 1194493, hp := Block92160.hp1194493, r := 490400, t := 180257, hrt := by decide, hc1 := Block92160.hc11194493, hpExp := Block92160.hpExp1194493, ht := by decide },
  { original := ⟨92356, by norm_num⟩, p := 1194493, hp := Block92160.hp1194493, r := 882200, t := 147965, hrt := by decide, hc1 := Block92160.hc11194493, hpExp := Block92160.hpExp1194493, ht := by decide },
  { original := ⟨92357, by norm_num⟩, p := 1194493, hp := Block92160.hp1194493, r := 956323, t := 866271, hrt := by decide, hc1 := Block92160.hc11194493, hpExp := Block92160.hpExp1194493, ht := by decide },
  { original := ⟨92358, by norm_num⟩, p := 1194521, hp := Block92160.hp1194521, r := 868696, t := 7562, hrt := by decide, hc1 := Block92160.hc11194521, hpExp := Block92160.hpExp1194521, ht := by decide },
  { original := ⟨92359, by norm_num⟩, p := 1194541, hp := Block92160.hp1194541, r := 823807, t := 178720, hrt := by decide, hc1 := Block92160.hc11194541, hpExp := Block92160.hpExp1194541, ht := by decide },
  { original := ⟨92360, by norm_num⟩, p := 1194541, hp := Block92160.hp1194541, r := 1072691, t := 314270, hrt := by decide, hc1 := Block92160.hc11194541, hpExp := Block92160.hpExp1194541, ht := by decide },
  { original := ⟨92361, by norm_num⟩, p := 1194541, hp := Block92160.hp1194541, r := 1155057, t := 701551, hrt := by decide, hc1 := Block92160.hc11194541, hpExp := Block92160.hpExp1194541, ht := by decide },
  { original := ⟨92362, by norm_num⟩, p := 1194553, hp := Block92160.hp1194553, r := 103096, t := 728409, hrt := by decide, hc1 := Block92160.hc11194553, hpExp := Block92160.hpExp1194553, ht := by decide },
  { original := ⟨92363, by norm_num⟩, p := 1194581, hp := Block92160.hp1194581, r := 202597, t := 895861, hrt := by decide, hc1 := Block92160.hc11194581, hpExp := Block92160.hpExp1194581, ht := by decide },
  { original := ⟨92364, by norm_num⟩, p := 1194593, hp := Block92160.hp1194593, r := 95947, t := 799833, hrt := by decide, hc1 := Block92160.hc11194593, hpExp := Block92160.hpExp1194593, ht := by decide },
  { original := ⟨92365, by norm_num⟩, p := 1194593, hp := Block92160.hp1194593, r := 370066, t := 69744, hrt := by decide, hc1 := Block92160.hc11194593, hpExp := Block92160.hpExp1194593, ht := by decide },
  { original := ⟨92366, by norm_num⟩, p := 1194593, hp := Block92160.hp1194593, r := 390641, t := 325016, hrt := by decide, hc1 := Block92160.hc11194593, hpExp := Block92160.hpExp1194593, ht := by decide },
  { original := ⟨92367, by norm_num⟩, p := 1194631, hp := Block92160.hp1194631, r := 462321, t := 449268, hrt := by decide, hc1 := Block92160.hc11194631, hpExp := Block92160.hpExp1194631, ht := by decide },
  { original := ⟨92368, by norm_num⟩, p := 1194659, hp := Block92160.hp1194659, r := 72800, t := 734294, hrt := by decide, hc1 := Block92160.hc11194659, hpExp := Block92160.hpExp1194659, ht := by decide },
  { original := ⟨92369, by norm_num⟩, p := 1194667, hp := Block92160.hp1194667, r := 140452, t := 937640, hrt := by decide, hc1 := Block92160.hc11194667, hpExp := Block92160.hpExp1194667, ht := by decide },
  { original := ⟨92370, by norm_num⟩, p := 1194667, hp := Block92160.hp1194667, r := 184648, t := 1144456, hrt := by decide, hc1 := Block92160.hc11194667, hpExp := Block92160.hpExp1194667, ht := by decide },
  { original := ⟨92371, by norm_num⟩, p := 1194667, hp := Block92160.hp1194667, r := 742861, t := 307238, hrt := by decide, hc1 := Block92160.hc11194667, hpExp := Block92160.hpExp1194667, ht := by decide },
  { original := ⟨92372, by norm_num⟩, p := 1194671, hp := Block92160.hp1194671, r := 385083, t := 294141, hrt := by decide, hc1 := Block92160.hc11194671, hpExp := Block92160.hpExp1194671, ht := by decide },
  { original := ⟨92373, by norm_num⟩, p := 1194679, hp := Block92160.hp1194679, r := 50761, t := 86432, hrt := by decide, hc1 := Block92160.hc11194679, hpExp := Block92160.hpExp1194679, ht := by decide },
  { original := ⟨92374, by norm_num⟩, p := 1194731, hp := Block92160.hp1194731, r := 255815, t := 121216, hrt := by decide, hc1 := Block92160.hc11194731, hpExp := Block92160.hpExp1194731, ht := by decide },
  { original := ⟨92375, by norm_num⟩, p := 1194733, hp := Block92160.hp1194733, r := 905068, t := 66399, hrt := by decide, hc1 := Block92160.hc11194733, hpExp := Block92160.hpExp1194733, ht := by decide },
  { original := ⟨92376, by norm_num⟩, p := 1194751, hp := Block92160.hp1194751, r := 273821, t := 407809, hrt := by decide, hc1 := Block92160.hc11194751, hpExp := Block92160.hpExp1194751, ht := by decide },
  { original := ⟨92377, by norm_num⟩, p := 1194757, hp := Block92160.hp1194757, r := 512396, t := 92574, hrt := by decide, hc1 := Block92160.hc11194757, hpExp := Block92160.hpExp1194757, ht := by decide },
  { original := ⟨92378, by norm_num⟩, p := 1194763, hp := Block92160.hp1194763, r := 1053006, t := 629775, hrt := by decide, hc1 := Block92160.hc11194763, hpExp := Block92160.hpExp1194763, ht := by decide },
  { original := ⟨92379, by norm_num⟩, p := 1194769, hp := Block92160.hp1194769, r := 581218, t := 192114, hrt := by decide, hc1 := Block92160.hc11194769, hpExp := Block92160.hpExp1194769, ht := by decide },
  { original := ⟨92380, by norm_num⟩, p := 1194769, hp := Block92160.hp1194769, r := 1081238, t := 858086, hrt := by decide, hc1 := Block92160.hc11194769, hpExp := Block92160.hpExp1194769, ht := by decide },
  { original := ⟨92381, by norm_num⟩, p := 1194769, hp := Block92160.hp1194769, r := 1101883, t := 144569, hrt := by decide, hc1 := Block92160.hc11194769, hpExp := Block92160.hpExp1194769, ht := by decide },
  { original := ⟨92382, by norm_num⟩, p := 1194797, hp := Block92160.hp1194797, r := 217073, t := 1082015, hrt := by decide, hc1 := Block92160.hc11194797, hpExp := Block92160.hpExp1194797, ht := by decide },
  { original := ⟨92383, by norm_num⟩, p := 1194797, hp := Block92160.hp1194797, r := 617654, t := 458212, hrt := by decide, hc1 := Block92160.hc11194797, hpExp := Block92160.hpExp1194797, ht := by decide },
  { original := ⟨92384, by norm_num⟩, p := 1194797, hp := Block92160.hp1194797, r := 720914, t := 849367, hrt := by decide, hc1 := Block92160.hc11194797, hpExp := Block92160.hpExp1194797, ht := by decide },
  { original := ⟨92385, by norm_num⟩, p := 1194799, hp := Block92160.hp1194799, r := 321261, t := 890776, hrt := by decide, hc1 := Block92160.hc11194799, hpExp := Block92160.hpExp1194799, ht := by decide },
  { original := ⟨92386, by norm_num⟩, p := 1194803, hp := Block92160.hp1194803, r := 166011, t := 712009, hrt := by decide, hc1 := Block92160.hc11194803, hpExp := Block92160.hpExp1194803, ht := by decide },
  { original := ⟨92387, by norm_num⟩, p := 1194857, hp := Block92160.hp1194857, r := 529114, t := 807139, hrt := by decide, hc1 := Block92160.hc11194857, hpExp := Block92160.hpExp1194857, ht := by decide },
  { original := ⟨92388, by norm_num⟩, p := 1194857, hp := Block92160.hp1194857, r := 811220, t := 658712, hrt := by decide, hc1 := Block92160.hc11194857, hpExp := Block92160.hpExp1194857, ht := by decide },
  { original := ⟨92389, by norm_num⟩, p := 1194857, hp := Block92160.hp1194857, r := 1114338, t := 923863, hrt := by decide, hc1 := Block92160.hc11194857, hpExp := Block92160.hpExp1194857, ht := by decide },
  { original := ⟨92390, by norm_num⟩, p := 1194877, hp := Block92160.hp1194877, r := 157504, t := 791844, hrt := by decide, hc1 := Block92160.hc11194877, hpExp := Block92160.hpExp1194877, ht := by decide },
  { original := ⟨92391, by norm_num⟩, p := 1194877, hp := Block92160.hp1194877, r := 353642, t := 929852, hrt := by decide, hc1 := Block92160.hc11194877, hpExp := Block92160.hpExp1194877, ht := by decide },
  { original := ⟨92392, by norm_num⟩, p := 1194877, hp := Block92160.hp1194877, r := 591623, t := 668058, hrt := by decide, hc1 := Block92160.hc11194877, hpExp := Block92160.hpExp1194877, ht := by decide },
  { original := ⟨92393, by norm_num⟩, p := 1194883, hp := Block92160.hp1194883, r := 173075, t := 1132590, hrt := by decide, hc1 := Block92160.hc11194883, hpExp := Block92160.hpExp1194883, ht := by decide },
  { original := ⟨92394, by norm_num⟩, p := 1194889, hp := Block92160.hp1194889, r := 1023403, t := 490938, hrt := by decide, hc1 := Block92160.hc11194889, hpExp := Block92160.hpExp1194889, ht := by decide },
  { original := ⟨92395, by norm_num⟩, p := 1194899, hp := Block92160.hp1194899, r := 126902, t := 685117, hrt := by decide, hc1 := Block92160.hc11194899, hpExp := Block92160.hpExp1194899, ht := by decide },
  { original := ⟨92396, by norm_num⟩, p := 1194899, hp := Block92160.hp1194899, r := 566567, t := 679188, hrt := by decide, hc1 := Block92160.hc11194899, hpExp := Block92160.hpExp1194899, ht := by decide },
  { original := ⟨92397, by norm_num⟩, p := 1194899, hp := Block92160.hp1194899, r := 956440, t := 1025493, hrt := by decide, hc1 := Block92160.hc11194899, hpExp := Block92160.hpExp1194899, ht := by decide },
  { original := ⟨92398, by norm_num⟩, p := 1194901, hp := Block92160.hp1194901, r := 642411, t := 594160, hrt := by decide, hc1 := Block92160.hc11194901, hpExp := Block92160.hpExp1194901, ht := by decide },
  { original := ⟨92399, by norm_num⟩, p := 1194923, hp := Block92160.hp1194923, r := 1144262, t := 171738, hrt := by decide, hc1 := Block92160.hc11194923, hpExp := Block92160.hpExp1194923, ht := by decide },
  { original := ⟨92400, by norm_num⟩, p := 1194959, hp := Block92160.hp1194959, r := 728627, t := 1184086, hrt := by decide, hc1 := Block92160.hc11194959, hpExp := Block92160.hpExp1194959, ht := by decide },
  { original := ⟨92401, by norm_num⟩, p := 1194961, hp := Block92160.hp1194961, r := 250614, t := 659791, hrt := by decide, hc1 := Block92160.hc11194961, hpExp := Block92160.hpExp1194961, ht := by decide },
  { original := ⟨92402, by norm_num⟩, p := 1194971, hp := Block92160.hp1194971, r := 142843, t := 691851, hrt := by decide, hc1 := Block92160.hc11194971, hpExp := Block92160.hpExp1194971, ht := by decide },
  { original := ⟨92403, by norm_num⟩, p := 1194971, hp := Block92160.hp1194971, r := 819949, t := 1127497, hrt := by decide, hc1 := Block92160.hc11194971, hpExp := Block92160.hpExp1194971, ht := by decide },
  { original := ⟨92404, by norm_num⟩, p := 1194971, hp := Block92160.hp1194971, r := 1140517, t := 570594, hrt := by decide, hc1 := Block92160.hc11194971, hpExp := Block92160.hpExp1194971, ht := by decide },
  { original := ⟨92405, by norm_num⟩, p := 1194979, hp := Block92160.hp1194979, r := 942421, t := 47067, hrt := by decide, hc1 := Block92160.hc11194979, hpExp := Block92160.hpExp1194979, ht := by decide },
  { original := ⟨92406, by norm_num⟩, p := 1194997, hp := Block92160.hp1194997, r := 197952, t := 410347, hrt := by decide, hc1 := Block92160.hc11194997, hpExp := Block92160.hpExp1194997, ht := by decide },
  { original := ⟨92407, by norm_num⟩, p := 1195021, hp := Block92160.hp1195021, r := 182199, t := 1059381, hrt := by decide, hc1 := Block92160.hc11195021, hpExp := Block92160.hpExp1195021, ht := by decide },
  { original := ⟨92408, by norm_num⟩, p := 1195021, hp := Block92160.hp1195021, r := 855932, t := 1168935, hrt := by decide, hc1 := Block92160.hc11195021, hpExp := Block92160.hpExp1195021, ht := by decide },
  { original := ⟨92409, by norm_num⟩, p := 1195021, hp := Block92160.hp1195021, r := 946352, t := 161726, hrt := by decide, hc1 := Block92160.hc11195021, hpExp := Block92160.hpExp1195021, ht := by decide },
  { original := ⟨92410, by norm_num⟩, p := 1195031, hp := Block92160.hp1195031, r := 1127023, t := 112033, hrt := by decide, hc1 := Block92160.hc11195031, hpExp := Block92160.hpExp1195031, ht := by decide },
  { original := ⟨92411, by norm_num⟩, p := 1195067, hp := Block92160.hp1195067, r := 328895, t := 146790, hrt := by decide, hc1 := Block92160.hc11195067, hpExp := Block92160.hpExp1195067, ht := by decide },
  { original := ⟨92412, by norm_num⟩, p := 1195067, hp := Block92160.hp1195067, r := 647842, t := 283085, hrt := by decide, hc1 := Block92160.hc11195067, hpExp := Block92160.hpExp1195067, ht := by decide },
  { original := ⟨92413, by norm_num⟩, p := 1195067, hp := Block92160.hp1195067, r := 892044, t := 765192, hrt := by decide, hc1 := Block92160.hc11195067, hpExp := Block92160.hpExp1195067, ht := by decide },
  { original := ⟨92414, by norm_num⟩, p := 1195091, hp := Block92160.hp1195091, r := 1054061, t := 215926, hrt := by decide, hc1 := Block92160.hc11195091, hpExp := Block92160.hpExp1195091, ht := by decide },
  { original := ⟨92415, by norm_num⟩, p := 1195123, hp := Block92160.hp1195123, r := 379075, t := 470280, hrt := by decide, hc1 := Block92160.hc11195123, hpExp := Block92160.hpExp1195123, ht := by decide },
  { original := ⟨92416, by norm_num⟩, p := 1195123, hp := Block92160.hp1195123, r := 1047787, t := 68460, hrt := by decide, hc1 := Block92160.hc11195123, hpExp := Block92160.hpExp1195123, ht := by decide },
  { original := ⟨92417, by norm_num⟩, p := 1195123, hp := Block92160.hp1195123, r := 1055904, t := 656383, hrt := by decide, hc1 := Block92160.hc11195123, hpExp := Block92160.hpExp1195123, ht := by decide },
  { original := ⟨92418, by norm_num⟩, p := 1195127, hp := Block92160.hp1195127, r := 1151241, t := 824117, hrt := by decide, hc1 := Block92160.hc11195127, hpExp := Block92160.hpExp1195127, ht := by decide },
  { original := ⟨92419, by norm_num⟩, p := 1195141, hp := Block92160.hp1195141, r := 1162475, t := 1135085, hrt := by decide, hc1 := Block92160.hc11195141, hpExp := Block92160.hpExp1195141, ht := by decide },
  { original := ⟨92420, by norm_num⟩, p := 1195153, hp := Block92160.hp1195153, r := 247989, t := 171119, hrt := by decide, hc1 := Block92160.hc11195153, hpExp := Block92160.hpExp1195153, ht := by decide },
  { original := ⟨92421, by norm_num⟩, p := 1195153, hp := Block92160.hp1195153, r := 277161, t := 1145431, hrt := by decide, hc1 := Block92160.hc11195153, hpExp := Block92160.hpExp1195153, ht := by decide },
  { original := ⟨92422, by norm_num⟩, p := 1195153, hp := Block92160.hp1195153, r := 748512, t := 1073756, hrt := by decide, hc1 := Block92160.hc11195153, hpExp := Block92160.hpExp1195153, ht := by decide },
  { original := ⟨92423, by norm_num⟩, p := 1195169, hp := Block92160.hp1195169, r := 1040746, t := 996116, hrt := by decide, hc1 := Block92160.hc11195169, hpExp := Block92160.hpExp1195169, ht := by decide },
  { original := ⟨92424, by norm_num⟩, p := 1195189, hp := Block92160.hp1195189, r := 1074618, t := 73632, hrt := by decide, hc1 := Block92160.hc11195189, hpExp := Block92160.hpExp1195189, ht := by decide },
  { original := ⟨92425, by norm_num⟩, p := 1195217, hp := Block92160.hp1195217, r := 154468, t := 292658, hrt := by decide, hc1 := Block92160.hc11195217, hpExp := Block92160.hpExp1195217, ht := by decide },
  { original := ⟨92426, by norm_num⟩, p := 1195217, hp := Block92160.hp1195217, r := 805763, t := 373377, hrt := by decide, hc1 := Block92160.hc11195217, hpExp := Block92160.hpExp1195217, ht := by decide },
  { original := ⟨92427, by norm_num⟩, p := 1195217, hp := Block92160.hp1195217, r := 1048732, t := 529182, hrt := by decide, hc1 := Block92160.hc11195217, hpExp := Block92160.hpExp1195217, ht := by decide },
  { original := ⟨92428, by norm_num⟩, p := 1195223, hp := Block92160.hp1195223, r := 308209, t := 1145540, hrt := by decide, hc1 := Block92160.hc11195223, hpExp := Block92160.hpExp1195223, ht := by decide },
  { original := ⟨92429, by norm_num⟩, p := 1195231, hp := Block92160.hp1195231, r := 816725, t := 605135, hrt := by decide, hc1 := Block92160.hc11195231, hpExp := Block92160.hpExp1195231, ht := by decide },
  { original := ⟨92430, by norm_num⟩, p := 1195237, hp := Block92160.hp1195237, r := 319045, t := 391254, hrt := by decide, hc1 := Block92160.hc11195237, hpExp := Block92160.hpExp1195237, ht := by decide },
  { original := ⟨92431, by norm_num⟩, p := 1195247, hp := Block92160.hp1195247, r := 215806, t := 415828, hrt := by decide, hc1 := Block92160.hc11195247, hpExp := Block92160.hpExp1195247, ht := by decide },
  { original := ⟨92432, by norm_num⟩, p := 1195361, hp := Block92160.hp1195361, r := 1104975, t := 375758, hrt := by decide, hc1 := Block92160.hc11195361, hpExp := Block92160.hpExp1195361, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime92160 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert92160 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert92160_original : CertSeq 92160 cert92160 := by intro i; fin_cases i <;> rfl

theorem cert92160_rawRoot (i : Fin 256) : rawEval (cert92160 i).p (cert92160 i).r = 0 := by
  exact cert_rawRoot (cert92160 i)

@[simp] theorem prime92160_absNorm (i : Fin 256) :
    (prime92160 i).asIdeal.absNorm = (cert92160 i).p := by
  simp [prime92160]

@[simp] theorem prime92160_inertiaDeg (i : Fin 256) :
    (prime92160 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime92160]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert92160_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert92160_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime92160_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime92160_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
