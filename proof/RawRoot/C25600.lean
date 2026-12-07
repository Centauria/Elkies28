import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block25600
theorem hp294989 : Nat.Prime 294989 := by norm_num
theorem hc1294989 : (K28Cubic.c1 : ZMod 294989) ≠ 0 := by decide
theorem hpExp294989 : ¬ 294989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp294997 : Nat.Prime 294997 := by norm_num
theorem hc1294997 : (K28Cubic.c1 : ZMod 294997) ≠ 0 := by decide
theorem hpExp294997 : ¬ 294997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 294997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295007 : Nat.Prime 295007 := by norm_num
theorem hc1295007 : (K28Cubic.c1 : ZMod 295007) ≠ 0 := by decide
theorem hpExp295007 : ¬ 295007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295033 : Nat.Prime 295033 := by norm_num
theorem hc1295033 : (K28Cubic.c1 : ZMod 295033) ≠ 0 := by decide
theorem hpExp295033 : ¬ 295033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295039 : Nat.Prime 295039 := by norm_num
theorem hc1295039 : (K28Cubic.c1 : ZMod 295039) ≠ 0 := by decide
theorem hpExp295039 : ¬ 295039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295049 : Nat.Prime 295049 := by norm_num
theorem hc1295049 : (K28Cubic.c1 : ZMod 295049) ≠ 0 := by decide
theorem hpExp295049 : ¬ 295049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295073 : Nat.Prime 295073 := by norm_num
theorem hc1295073 : (K28Cubic.c1 : ZMod 295073) ≠ 0 := by decide
theorem hpExp295073 : ¬ 295073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295081 : Nat.Prime 295081 := by norm_num
theorem hc1295081 : (K28Cubic.c1 : ZMod 295081) ≠ 0 := by decide
theorem hpExp295081 : ¬ 295081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295123 : Nat.Prime 295123 := by norm_num
theorem hc1295123 : (K28Cubic.c1 : ZMod 295123) ≠ 0 := by decide
theorem hpExp295123 : ¬ 295123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295129 : Nat.Prime 295129 := by norm_num
theorem hc1295129 : (K28Cubic.c1 : ZMod 295129) ≠ 0 := by decide
theorem hpExp295129 : ¬ 295129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295153 : Nat.Prime 295153 := by norm_num
theorem hc1295153 : (K28Cubic.c1 : ZMod 295153) ≠ 0 := by decide
theorem hpExp295153 : ¬ 295153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295201 : Nat.Prime 295201 := by norm_num
theorem hc1295201 : (K28Cubic.c1 : ZMod 295201) ≠ 0 := by decide
theorem hpExp295201 : ¬ 295201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295219 : Nat.Prime 295219 := by norm_num
theorem hc1295219 : (K28Cubic.c1 : ZMod 295219) ≠ 0 := by decide
theorem hpExp295219 : ¬ 295219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295247 : Nat.Prime 295247 := by norm_num
theorem hc1295247 : (K28Cubic.c1 : ZMod 295247) ≠ 0 := by decide
theorem hpExp295247 : ¬ 295247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295259 : Nat.Prime 295259 := by norm_num
theorem hc1295259 : (K28Cubic.c1 : ZMod 295259) ≠ 0 := by decide
theorem hpExp295259 : ¬ 295259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295271 : Nat.Prime 295271 := by norm_num
theorem hc1295271 : (K28Cubic.c1 : ZMod 295271) ≠ 0 := by decide
theorem hpExp295271 : ¬ 295271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295291 : Nat.Prime 295291 := by norm_num
theorem hc1295291 : (K28Cubic.c1 : ZMod 295291) ≠ 0 := by decide
theorem hpExp295291 : ¬ 295291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295319 : Nat.Prime 295319 := by norm_num
theorem hc1295319 : (K28Cubic.c1 : ZMod 295319) ≠ 0 := by decide
theorem hpExp295319 : ¬ 295319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295333 : Nat.Prime 295333 := by norm_num
theorem hc1295333 : (K28Cubic.c1 : ZMod 295333) ≠ 0 := by decide
theorem hpExp295333 : ¬ 295333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295357 : Nat.Prime 295357 := by norm_num
theorem hc1295357 : (K28Cubic.c1 : ZMod 295357) ≠ 0 := by decide
theorem hpExp295357 : ¬ 295357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295363 : Nat.Prime 295363 := by norm_num
theorem hc1295363 : (K28Cubic.c1 : ZMod 295363) ≠ 0 := by decide
theorem hpExp295363 : ¬ 295363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295387 : Nat.Prime 295387 := by norm_num
theorem hc1295387 : (K28Cubic.c1 : ZMod 295387) ≠ 0 := by decide
theorem hpExp295387 : ¬ 295387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295411 : Nat.Prime 295411 := by norm_num
theorem hc1295411 : (K28Cubic.c1 : ZMod 295411) ≠ 0 := by decide
theorem hpExp295411 : ¬ 295411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295433 : Nat.Prime 295433 := by norm_num
theorem hc1295433 : (K28Cubic.c1 : ZMod 295433) ≠ 0 := by decide
theorem hpExp295433 : ¬ 295433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295513 : Nat.Prime 295513 := by norm_num
theorem hc1295513 : (K28Cubic.c1 : ZMod 295513) ≠ 0 := by decide
theorem hpExp295513 : ¬ 295513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295517 : Nat.Prime 295517 := by norm_num
theorem hc1295517 : (K28Cubic.c1 : ZMod 295517) ≠ 0 := by decide
theorem hpExp295517 : ¬ 295517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295541 : Nat.Prime 295541 := by norm_num
theorem hc1295541 : (K28Cubic.c1 : ZMod 295541) ≠ 0 := by decide
theorem hpExp295541 : ¬ 295541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295591 : Nat.Prime 295591 := by norm_num
theorem hc1295591 : (K28Cubic.c1 : ZMod 295591) ≠ 0 := by decide
theorem hpExp295591 : ¬ 295591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295663 : Nat.Prime 295663 := by norm_num
theorem hc1295663 : (K28Cubic.c1 : ZMod 295663) ≠ 0 := by decide
theorem hpExp295663 : ¬ 295663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295693 : Nat.Prime 295693 := by norm_num
theorem hc1295693 : (K28Cubic.c1 : ZMod 295693) ≠ 0 := by decide
theorem hpExp295693 : ¬ 295693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295703 : Nat.Prime 295703 := by norm_num
theorem hc1295703 : (K28Cubic.c1 : ZMod 295703) ≠ 0 := by decide
theorem hpExp295703 : ¬ 295703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295727 : Nat.Prime 295727 := by norm_num
theorem hc1295727 : (K28Cubic.c1 : ZMod 295727) ≠ 0 := by decide
theorem hpExp295727 : ¬ 295727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295751 : Nat.Prime 295751 := by norm_num
theorem hc1295751 : (K28Cubic.c1 : ZMod 295751) ≠ 0 := by decide
theorem hpExp295751 : ¬ 295751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295759 : Nat.Prime 295759 := by norm_num
theorem hc1295759 : (K28Cubic.c1 : ZMod 295759) ≠ 0 := by decide
theorem hpExp295759 : ¬ 295759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295769 : Nat.Prime 295769 := by norm_num
theorem hc1295769 : (K28Cubic.c1 : ZMod 295769) ≠ 0 := by decide
theorem hpExp295769 : ¬ 295769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295777 : Nat.Prime 295777 := by norm_num
theorem hc1295777 : (K28Cubic.c1 : ZMod 295777) ≠ 0 := by decide
theorem hpExp295777 : ¬ 295777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295787 : Nat.Prime 295787 := by norm_num
theorem hc1295787 : (K28Cubic.c1 : ZMod 295787) ≠ 0 := by decide
theorem hpExp295787 : ¬ 295787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295819 : Nat.Prime 295819 := by norm_num
theorem hc1295819 : (K28Cubic.c1 : ZMod 295819) ≠ 0 := by decide
theorem hpExp295819 : ¬ 295819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295837 : Nat.Prime 295837 := by norm_num
theorem hc1295837 : (K28Cubic.c1 : ZMod 295837) ≠ 0 := by decide
theorem hpExp295837 : ¬ 295837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295871 : Nat.Prime 295871 := by norm_num
theorem hc1295871 : (K28Cubic.c1 : ZMod 295871) ≠ 0 := by decide
theorem hpExp295871 : ¬ 295871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295873 : Nat.Prime 295873 := by norm_num
theorem hc1295873 : (K28Cubic.c1 : ZMod 295873) ≠ 0 := by decide
theorem hpExp295873 : ¬ 295873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295877 : Nat.Prime 295877 := by norm_num
theorem hc1295877 : (K28Cubic.c1 : ZMod 295877) ≠ 0 := by decide
theorem hpExp295877 : ¬ 295877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295901 : Nat.Prime 295901 := by norm_num
theorem hc1295901 : (K28Cubic.c1 : ZMod 295901) ≠ 0 := by decide
theorem hpExp295901 : ¬ 295901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295903 : Nat.Prime 295903 := by norm_num
theorem hc1295903 : (K28Cubic.c1 : ZMod 295903) ≠ 0 := by decide
theorem hpExp295903 : ¬ 295903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295937 : Nat.Prime 295937 := by norm_num
theorem hc1295937 : (K28Cubic.c1 : ZMod 295937) ≠ 0 := by decide
theorem hpExp295937 : ¬ 295937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295943 : Nat.Prime 295943 := by norm_num
theorem hc1295943 : (K28Cubic.c1 : ZMod 295943) ≠ 0 := by decide
theorem hpExp295943 : ¬ 295943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295949 : Nat.Prime 295949 := by norm_num
theorem hc1295949 : (K28Cubic.c1 : ZMod 295949) ≠ 0 := by decide
theorem hpExp295949 : ¬ 295949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295961 : Nat.Prime 295961 := by norm_num
theorem hc1295961 : (K28Cubic.c1 : ZMod 295961) ≠ 0 := by decide
theorem hpExp295961 : ¬ 295961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp295973 : Nat.Prime 295973 := by norm_num
theorem hc1295973 : (K28Cubic.c1 : ZMod 295973) ≠ 0 := by decide
theorem hpExp295973 : ¬ 295973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 295973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296027 : Nat.Prime 296027 := by norm_num
theorem hc1296027 : (K28Cubic.c1 : ZMod 296027) ≠ 0 := by decide
theorem hpExp296027 : ¬ 296027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296041 : Nat.Prime 296041 := by norm_num
theorem hc1296041 : (K28Cubic.c1 : ZMod 296041) ≠ 0 := by decide
theorem hpExp296041 : ¬ 296041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296047 : Nat.Prime 296047 := by norm_num
theorem hc1296047 : (K28Cubic.c1 : ZMod 296047) ≠ 0 := by decide
theorem hpExp296047 : ¬ 296047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296071 : Nat.Prime 296071 := by norm_num
theorem hc1296071 : (K28Cubic.c1 : ZMod 296071) ≠ 0 := by decide
theorem hpExp296071 : ¬ 296071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296083 : Nat.Prime 296083 := by norm_num
theorem hc1296083 : (K28Cubic.c1 : ZMod 296083) ≠ 0 := by decide
theorem hpExp296083 : ¬ 296083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296099 : Nat.Prime 296099 := by norm_num
theorem hc1296099 : (K28Cubic.c1 : ZMod 296099) ≠ 0 := by decide
theorem hpExp296099 : ¬ 296099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296117 : Nat.Prime 296117 := by norm_num
theorem hc1296117 : (K28Cubic.c1 : ZMod 296117) ≠ 0 := by decide
theorem hpExp296117 : ¬ 296117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296129 : Nat.Prime 296129 := by norm_num
theorem hc1296129 : (K28Cubic.c1 : ZMod 296129) ≠ 0 := by decide
theorem hpExp296129 : ¬ 296129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296159 : Nat.Prime 296159 := by norm_num
theorem hc1296159 : (K28Cubic.c1 : ZMod 296159) ≠ 0 := by decide
theorem hpExp296159 : ¬ 296159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296183 : Nat.Prime 296183 := by norm_num
theorem hc1296183 : (K28Cubic.c1 : ZMod 296183) ≠ 0 := by decide
theorem hpExp296183 : ¬ 296183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296201 : Nat.Prime 296201 := by norm_num
theorem hc1296201 : (K28Cubic.c1 : ZMod 296201) ≠ 0 := by decide
theorem hpExp296201 : ¬ 296201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296213 : Nat.Prime 296213 := by norm_num
theorem hc1296213 : (K28Cubic.c1 : ZMod 296213) ≠ 0 := by decide
theorem hpExp296213 : ¬ 296213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296221 : Nat.Prime 296221 := by norm_num
theorem hc1296221 : (K28Cubic.c1 : ZMod 296221) ≠ 0 := by decide
theorem hpExp296221 : ¬ 296221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296237 : Nat.Prime 296237 := by norm_num
theorem hc1296237 : (K28Cubic.c1 : ZMod 296237) ≠ 0 := by decide
theorem hpExp296237 : ¬ 296237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296243 : Nat.Prime 296243 := by norm_num
theorem hc1296243 : (K28Cubic.c1 : ZMod 296243) ≠ 0 := by decide
theorem hpExp296243 : ¬ 296243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296249 : Nat.Prime 296249 := by norm_num
theorem hc1296249 : (K28Cubic.c1 : ZMod 296249) ≠ 0 := by decide
theorem hpExp296249 : ¬ 296249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296251 : Nat.Prime 296251 := by norm_num
theorem hc1296251 : (K28Cubic.c1 : ZMod 296251) ≠ 0 := by decide
theorem hpExp296251 : ¬ 296251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296269 : Nat.Prime 296269 := by norm_num
theorem hc1296269 : (K28Cubic.c1 : ZMod 296269) ≠ 0 := by decide
theorem hpExp296269 : ¬ 296269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296279 : Nat.Prime 296279 := by norm_num
theorem hc1296279 : (K28Cubic.c1 : ZMod 296279) ≠ 0 := by decide
theorem hpExp296279 : ¬ 296279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296287 : Nat.Prime 296287 := by norm_num
theorem hc1296287 : (K28Cubic.c1 : ZMod 296287) ≠ 0 := by decide
theorem hpExp296287 : ¬ 296287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296347 : Nat.Prime 296347 := by norm_num
theorem hc1296347 : (K28Cubic.c1 : ZMod 296347) ≠ 0 := by decide
theorem hpExp296347 : ¬ 296347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296353 : Nat.Prime 296353 := by norm_num
theorem hc1296353 : (K28Cubic.c1 : ZMod 296353) ≠ 0 := by decide
theorem hpExp296353 : ¬ 296353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296377 : Nat.Prime 296377 := by norm_num
theorem hc1296377 : (K28Cubic.c1 : ZMod 296377) ≠ 0 := by decide
theorem hpExp296377 : ¬ 296377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296437 : Nat.Prime 296437 := by norm_num
theorem hc1296437 : (K28Cubic.c1 : ZMod 296437) ≠ 0 := by decide
theorem hpExp296437 : ¬ 296437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296441 : Nat.Prime 296441 := by norm_num
theorem hc1296441 : (K28Cubic.c1 : ZMod 296441) ≠ 0 := by decide
theorem hpExp296441 : ¬ 296441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296477 : Nat.Prime 296477 := by norm_num
theorem hc1296477 : (K28Cubic.c1 : ZMod 296477) ≠ 0 := by decide
theorem hpExp296477 : ¬ 296477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296479 : Nat.Prime 296479 := by norm_num
theorem hc1296479 : (K28Cubic.c1 : ZMod 296479) ≠ 0 := by decide
theorem hpExp296479 : ¬ 296479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296489 : Nat.Prime 296489 := by norm_num
theorem hc1296489 : (K28Cubic.c1 : ZMod 296489) ≠ 0 := by decide
theorem hpExp296489 : ¬ 296489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296503 : Nat.Prime 296503 := by norm_num
theorem hc1296503 : (K28Cubic.c1 : ZMod 296503) ≠ 0 := by decide
theorem hpExp296503 : ¬ 296503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296507 : Nat.Prime 296507 := by norm_num
theorem hc1296507 : (K28Cubic.c1 : ZMod 296507) ≠ 0 := by decide
theorem hpExp296507 : ¬ 296507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296509 : Nat.Prime 296509 := by norm_num
theorem hc1296509 : (K28Cubic.c1 : ZMod 296509) ≠ 0 := by decide
theorem hpExp296509 : ¬ 296509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296519 : Nat.Prime 296519 := by norm_num
theorem hc1296519 : (K28Cubic.c1 : ZMod 296519) ≠ 0 := by decide
theorem hpExp296519 : ¬ 296519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296551 : Nat.Prime 296551 := by norm_num
theorem hc1296551 : (K28Cubic.c1 : ZMod 296551) ≠ 0 := by decide
theorem hpExp296551 : ¬ 296551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296557 : Nat.Prime 296557 := by norm_num
theorem hc1296557 : (K28Cubic.c1 : ZMod 296557) ≠ 0 := by decide
theorem hpExp296557 : ¬ 296557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296561 : Nat.Prime 296561 := by norm_num
theorem hc1296561 : (K28Cubic.c1 : ZMod 296561) ≠ 0 := by decide
theorem hpExp296561 : ¬ 296561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296563 : Nat.Prime 296563 := by norm_num
theorem hc1296563 : (K28Cubic.c1 : ZMod 296563) ≠ 0 := by decide
theorem hpExp296563 : ¬ 296563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296579 : Nat.Prime 296579 := by norm_num
theorem hc1296579 : (K28Cubic.c1 : ZMod 296579) ≠ 0 := by decide
theorem hpExp296579 : ¬ 296579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296581 : Nat.Prime 296581 := by norm_num
theorem hc1296581 : (K28Cubic.c1 : ZMod 296581) ≠ 0 := by decide
theorem hpExp296581 : ¬ 296581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296587 : Nat.Prime 296587 := by norm_num
theorem hc1296587 : (K28Cubic.c1 : ZMod 296587) ≠ 0 := by decide
theorem hpExp296587 : ¬ 296587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296591 : Nat.Prime 296591 := by norm_num
theorem hc1296591 : (K28Cubic.c1 : ZMod 296591) ≠ 0 := by decide
theorem hpExp296591 : ¬ 296591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296669 : Nat.Prime 296669 := by norm_num
theorem hc1296669 : (K28Cubic.c1 : ZMod 296669) ≠ 0 := by decide
theorem hpExp296669 : ¬ 296669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296687 : Nat.Prime 296687 := by norm_num
theorem hc1296687 : (K28Cubic.c1 : ZMod 296687) ≠ 0 := by decide
theorem hpExp296687 : ¬ 296687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296693 : Nat.Prime 296693 := by norm_num
theorem hc1296693 : (K28Cubic.c1 : ZMod 296693) ≠ 0 := by decide
theorem hpExp296693 : ¬ 296693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296719 : Nat.Prime 296719 := by norm_num
theorem hc1296719 : (K28Cubic.c1 : ZMod 296719) ≠ 0 := by decide
theorem hpExp296719 : ¬ 296719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296729 : Nat.Prime 296729 := by norm_num
theorem hc1296729 : (K28Cubic.c1 : ZMod 296729) ≠ 0 := by decide
theorem hpExp296729 : ¬ 296729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296731 : Nat.Prime 296731 := by norm_num
theorem hc1296731 : (K28Cubic.c1 : ZMod 296731) ≠ 0 := by decide
theorem hpExp296731 : ¬ 296731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296741 : Nat.Prime 296741 := by norm_num
theorem hc1296741 : (K28Cubic.c1 : ZMod 296741) ≠ 0 := by decide
theorem hpExp296741 : ¬ 296741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296749 : Nat.Prime 296749 := by norm_num
theorem hc1296749 : (K28Cubic.c1 : ZMod 296749) ≠ 0 := by decide
theorem hpExp296749 : ¬ 296749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296797 : Nat.Prime 296797 := by norm_num
theorem hc1296797 : (K28Cubic.c1 : ZMod 296797) ≠ 0 := by decide
theorem hpExp296797 : ¬ 296797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296819 : Nat.Prime 296819 := by norm_num
theorem hc1296819 : (K28Cubic.c1 : ZMod 296819) ≠ 0 := by decide
theorem hpExp296819 : ¬ 296819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296831 : Nat.Prime 296831 := by norm_num
theorem hc1296831 : (K28Cubic.c1 : ZMod 296831) ≠ 0 := by decide
theorem hpExp296831 : ¬ 296831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296909 : Nat.Prime 296909 := by norm_num
theorem hc1296909 : (K28Cubic.c1 : ZMod 296909) ≠ 0 := by decide
theorem hpExp296909 : ¬ 296909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296921 : Nat.Prime 296921 := by norm_num
theorem hc1296921 : (K28Cubic.c1 : ZMod 296921) ≠ 0 := by decide
theorem hpExp296921 : ¬ 296921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296929 : Nat.Prime 296929 := by norm_num
theorem hc1296929 : (K28Cubic.c1 : ZMod 296929) ≠ 0 := by decide
theorem hpExp296929 : ¬ 296929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296941 : Nat.Prime 296941 := by norm_num
theorem hc1296941 : (K28Cubic.c1 : ZMod 296941) ≠ 0 := by decide
theorem hpExp296941 : ¬ 296941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296969 : Nat.Prime 296969 := by norm_num
theorem hc1296969 : (K28Cubic.c1 : ZMod 296969) ≠ 0 := by decide
theorem hpExp296969 : ¬ 296969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp296971 : Nat.Prime 296971 := by norm_num
theorem hc1296971 : (K28Cubic.c1 : ZMod 296971) ≠ 0 := by decide
theorem hpExp296971 : ¬ 296971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 296971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297019 : Nat.Prime 297019 := by norm_num
theorem hc1297019 : (K28Cubic.c1 : ZMod 297019) ≠ 0 := by decide
theorem hpExp297019 : ¬ 297019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297023 : Nat.Prime 297023 := by norm_num
theorem hc1297023 : (K28Cubic.c1 : ZMod 297023) ≠ 0 := by decide
theorem hpExp297023 : ¬ 297023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297067 : Nat.Prime 297067 := by norm_num
theorem hc1297067 : (K28Cubic.c1 : ZMod 297067) ≠ 0 := by decide
theorem hpExp297067 : ¬ 297067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297079 : Nat.Prime 297079 := by norm_num
theorem hc1297079 : (K28Cubic.c1 : ZMod 297079) ≠ 0 := by decide
theorem hpExp297079 : ¬ 297079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297083 : Nat.Prime 297083 := by norm_num
theorem hc1297083 : (K28Cubic.c1 : ZMod 297083) ≠ 0 := by decide
theorem hpExp297083 : ¬ 297083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297133 : Nat.Prime 297133 := by norm_num
theorem hc1297133 : (K28Cubic.c1 : ZMod 297133) ≠ 0 := by decide
theorem hpExp297133 : ¬ 297133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297151 : Nat.Prime 297151 := by norm_num
theorem hc1297151 : (K28Cubic.c1 : ZMod 297151) ≠ 0 := by decide
theorem hpExp297151 : ¬ 297151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297161 : Nat.Prime 297161 := by norm_num
theorem hc1297161 : (K28Cubic.c1 : ZMod 297161) ≠ 0 := by decide
theorem hpExp297161 : ¬ 297161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297169 : Nat.Prime 297169 := by norm_num
theorem hc1297169 : (K28Cubic.c1 : ZMod 297169) ≠ 0 := by decide
theorem hpExp297169 : ¬ 297169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297247 : Nat.Prime 297247 := by norm_num
theorem hc1297247 : (K28Cubic.c1 : ZMod 297247) ≠ 0 := by decide
theorem hpExp297247 : ¬ 297247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297251 : Nat.Prime 297251 := by norm_num
theorem hc1297251 : (K28Cubic.c1 : ZMod 297251) ≠ 0 := by decide
theorem hpExp297251 : ¬ 297251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297257 : Nat.Prime 297257 := by norm_num
theorem hc1297257 : (K28Cubic.c1 : ZMod 297257) ≠ 0 := by decide
theorem hpExp297257 : ¬ 297257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297289 : Nat.Prime 297289 := by norm_num
theorem hc1297289 : (K28Cubic.c1 : ZMod 297289) ≠ 0 := by decide
theorem hpExp297289 : ¬ 297289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297317 : Nat.Prime 297317 := by norm_num
theorem hc1297317 : (K28Cubic.c1 : ZMod 297317) ≠ 0 := by decide
theorem hpExp297317 : ¬ 297317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297359 : Nat.Prime 297359 := by norm_num
theorem hc1297359 : (K28Cubic.c1 : ZMod 297359) ≠ 0 := by decide
theorem hpExp297359 : ¬ 297359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297371 : Nat.Prime 297371 := by norm_num
theorem hc1297371 : (K28Cubic.c1 : ZMod 297371) ≠ 0 := by decide
theorem hpExp297371 : ¬ 297371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297377 : Nat.Prime 297377 := by norm_num
theorem hc1297377 : (K28Cubic.c1 : ZMod 297377) ≠ 0 := by decide
theorem hpExp297377 : ¬ 297377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297397 : Nat.Prime 297397 := by norm_num
theorem hc1297397 : (K28Cubic.c1 : ZMod 297397) ≠ 0 := by decide
theorem hpExp297397 : ¬ 297397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297403 : Nat.Prime 297403 := by norm_num
theorem hc1297403 : (K28Cubic.c1 : ZMod 297403) ≠ 0 := by decide
theorem hpExp297403 : ¬ 297403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297421 : Nat.Prime 297421 := by norm_num
theorem hc1297421 : (K28Cubic.c1 : ZMod 297421) ≠ 0 := by decide
theorem hpExp297421 : ¬ 297421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297467 : Nat.Prime 297467 := by norm_num
theorem hc1297467 : (K28Cubic.c1 : ZMod 297467) ≠ 0 := by decide
theorem hpExp297467 : ¬ 297467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297469 : Nat.Prime 297469 := by norm_num
theorem hc1297469 : (K28Cubic.c1 : ZMod 297469) ≠ 0 := by decide
theorem hpExp297469 : ¬ 297469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297481 : Nat.Prime 297481 := by norm_num
theorem hc1297481 : (K28Cubic.c1 : ZMod 297481) ≠ 0 := by decide
theorem hpExp297481 : ¬ 297481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297509 : Nat.Prime 297509 := by norm_num
theorem hc1297509 : (K28Cubic.c1 : ZMod 297509) ≠ 0 := by decide
theorem hpExp297509 : ¬ 297509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297523 : Nat.Prime 297523 := by norm_num
theorem hc1297523 : (K28Cubic.c1 : ZMod 297523) ≠ 0 := by decide
theorem hpExp297523 : ¬ 297523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297533 : Nat.Prime 297533 := by norm_num
theorem hc1297533 : (K28Cubic.c1 : ZMod 297533) ≠ 0 := by decide
theorem hpExp297533 : ¬ 297533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297581 : Nat.Prime 297581 := by norm_num
theorem hc1297581 : (K28Cubic.c1 : ZMod 297581) ≠ 0 := by decide
theorem hpExp297581 : ¬ 297581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297601 : Nat.Prime 297601 := by norm_num
theorem hc1297601 : (K28Cubic.c1 : ZMod 297601) ≠ 0 := by decide
theorem hpExp297601 : ¬ 297601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297607 : Nat.Prime 297607 := by norm_num
theorem hc1297607 : (K28Cubic.c1 : ZMod 297607) ≠ 0 := by decide
theorem hpExp297607 : ¬ 297607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297613 : Nat.Prime 297613 := by norm_num
theorem hc1297613 : (K28Cubic.c1 : ZMod 297613) ≠ 0 := by decide
theorem hpExp297613 : ¬ 297613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297617 : Nat.Prime 297617 := by norm_num
theorem hc1297617 : (K28Cubic.c1 : ZMod 297617) ≠ 0 := by decide
theorem hpExp297617 : ¬ 297617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297623 : Nat.Prime 297623 := by norm_num
theorem hc1297623 : (K28Cubic.c1 : ZMod 297623) ≠ 0 := by decide
theorem hpExp297623 : ¬ 297623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297629 : Nat.Prime 297629 := by norm_num
theorem hc1297629 : (K28Cubic.c1 : ZMod 297629) ≠ 0 := by decide
theorem hpExp297629 : ¬ 297629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297659 : Nat.Prime 297659 := by norm_num
theorem hc1297659 : (K28Cubic.c1 : ZMod 297659) ≠ 0 := by decide
theorem hpExp297659 : ¬ 297659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297707 : Nat.Prime 297707 := by norm_num
theorem hc1297707 : (K28Cubic.c1 : ZMod 297707) ≠ 0 := by decide
theorem hpExp297707 : ¬ 297707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297719 : Nat.Prime 297719 := by norm_num
theorem hc1297719 : (K28Cubic.c1 : ZMod 297719) ≠ 0 := by decide
theorem hpExp297719 : ¬ 297719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297727 : Nat.Prime 297727 := by norm_num
theorem hc1297727 : (K28Cubic.c1 : ZMod 297727) ≠ 0 := by decide
theorem hpExp297727 : ¬ 297727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297757 : Nat.Prime 297757 := by norm_num
theorem hc1297757 : (K28Cubic.c1 : ZMod 297757) ≠ 0 := by decide
theorem hpExp297757 : ¬ 297757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297797 : Nat.Prime 297797 := by norm_num
theorem hc1297797 : (K28Cubic.c1 : ZMod 297797) ≠ 0 := by decide
theorem hpExp297797 : ¬ 297797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297809 : Nat.Prime 297809 := by norm_num
theorem hc1297809 : (K28Cubic.c1 : ZMod 297809) ≠ 0 := by decide
theorem hpExp297809 : ¬ 297809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297811 : Nat.Prime 297811 := by norm_num
theorem hc1297811 : (K28Cubic.c1 : ZMod 297811) ≠ 0 := by decide
theorem hpExp297811 : ¬ 297811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297833 : Nat.Prime 297833 := by norm_num
theorem hc1297833 : (K28Cubic.c1 : ZMod 297833) ≠ 0 := by decide
theorem hpExp297833 : ¬ 297833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297853 : Nat.Prime 297853 := by norm_num
theorem hc1297853 : (K28Cubic.c1 : ZMod 297853) ≠ 0 := by decide
theorem hpExp297853 : ¬ 297853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297889 : Nat.Prime 297889 := by norm_num
theorem hc1297889 : (K28Cubic.c1 : ZMod 297889) ≠ 0 := by decide
theorem hpExp297889 : ¬ 297889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297907 : Nat.Prime 297907 := by norm_num
theorem hc1297907 : (K28Cubic.c1 : ZMod 297907) ≠ 0 := by decide
theorem hpExp297907 : ¬ 297907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297931 : Nat.Prime 297931 := by norm_num
theorem hc1297931 : (K28Cubic.c1 : ZMod 297931) ≠ 0 := by decide
theorem hpExp297931 : ¬ 297931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297953 : Nat.Prime 297953 := by norm_num
theorem hc1297953 : (K28Cubic.c1 : ZMod 297953) ≠ 0 := by decide
theorem hpExp297953 : ¬ 297953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297967 : Nat.Prime 297967 := by norm_num
theorem hc1297967 : (K28Cubic.c1 : ZMod 297967) ≠ 0 := by decide
theorem hpExp297967 : ¬ 297967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297971 : Nat.Prime 297971 := by norm_num
theorem hc1297971 : (K28Cubic.c1 : ZMod 297971) ≠ 0 := by decide
theorem hpExp297971 : ¬ 297971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297989 : Nat.Prime 297989 := by norm_num
theorem hc1297989 : (K28Cubic.c1 : ZMod 297989) ≠ 0 := by decide
theorem hpExp297989 : ¬ 297989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp297991 : Nat.Prime 297991 := by norm_num
theorem hc1297991 : (K28Cubic.c1 : ZMod 297991) ≠ 0 := by decide
theorem hpExp297991 : ¬ 297991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 297991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298021 : Nat.Prime 298021 := by norm_num
theorem hc1298021 : (K28Cubic.c1 : ZMod 298021) ≠ 0 := by decide
theorem hpExp298021 : ¬ 298021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298031 : Nat.Prime 298031 := by norm_num
theorem hc1298031 : (K28Cubic.c1 : ZMod 298031) ≠ 0 := by decide
theorem hpExp298031 : ¬ 298031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298043 : Nat.Prime 298043 := by norm_num
theorem hc1298043 : (K28Cubic.c1 : ZMod 298043) ≠ 0 := by decide
theorem hpExp298043 : ¬ 298043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298049 : Nat.Prime 298049 := by norm_num
theorem hc1298049 : (K28Cubic.c1 : ZMod 298049) ≠ 0 := by decide
theorem hpExp298049 : ¬ 298049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298063 : Nat.Prime 298063 := by norm_num
theorem hc1298063 : (K28Cubic.c1 : ZMod 298063) ≠ 0 := by decide
theorem hpExp298063 : ¬ 298063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298087 : Nat.Prime 298087 := by norm_num
theorem hc1298087 : (K28Cubic.c1 : ZMod 298087) ≠ 0 := by decide
theorem hpExp298087 : ¬ 298087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298099 : Nat.Prime 298099 := by norm_num
theorem hc1298099 : (K28Cubic.c1 : ZMod 298099) ≠ 0 := by decide
theorem hpExp298099 : ¬ 298099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298153 : Nat.Prime 298153 := by norm_num
theorem hc1298153 : (K28Cubic.c1 : ZMod 298153) ≠ 0 := by decide
theorem hpExp298153 : ¬ 298153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298157 : Nat.Prime 298157 := by norm_num
theorem hc1298157 : (K28Cubic.c1 : ZMod 298157) ≠ 0 := by decide
theorem hpExp298157 : ¬ 298157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp298171 : Nat.Prime 298171 := by norm_num
theorem hc1298171 : (K28Cubic.c1 : ZMod 298171) ≠ 0 := by decide
theorem hpExp298171 : ¬ 298171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 298171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block25600

/-- Raw-root certificates 25600 through 25855; original columns are stored explicitly. -/
def cert25600 : Fin 256 → RootCert := ![
  { original := ⟨25617, by norm_num⟩, p := 294989, hp := Block25600.hp294989, r := 168513, t := 69951, hrt := by decide, hc1 := Block25600.hc1294989, hpExp := Block25600.hpExp294989, ht := by decide },
  { original := ⟨25618, by norm_num⟩, p := 294989, hp := Block25600.hp294989, r := 266355, t := 13281, hrt := by decide, hc1 := Block25600.hc1294989, hpExp := Block25600.hpExp294989, ht := by decide },
  { original := ⟨25619, by norm_num⟩, p := 294997, hp := Block25600.hp294997, r := 246821, t := 45847, hrt := by decide, hc1 := Block25600.hc1294997, hpExp := Block25600.hpExp294997, ht := by decide },
  { original := ⟨25620, by norm_num⟩, p := 295007, hp := Block25600.hp295007, r := 284950, t := 67444, hrt := by decide, hc1 := Block25600.hc1295007, hpExp := Block25600.hpExp295007, ht := by decide },
  { original := ⟨25621, by norm_num⟩, p := 295033, hp := Block25600.hp295033, r := 95773, t := 7931, hrt := by decide, hc1 := Block25600.hc1295033, hpExp := Block25600.hpExp295033, ht := by decide },
  { original := ⟨25622, by norm_num⟩, p := 295039, hp := Block25600.hp295039, r := 14879, t := 294479, hrt := by decide, hc1 := Block25600.hc1295039, hpExp := Block25600.hpExp295039, ht := by decide },
  { original := ⟨25623, by norm_num⟩, p := 295039, hp := Block25600.hp295039, r := 61648, t := 250865, hrt := by decide, hc1 := Block25600.hc1295039, hpExp := Block25600.hpExp295039, ht := by decide },
  { original := ⟨25624, by norm_num⟩, p := 295039, hp := Block25600.hp295039, r := 155614, t := 44734, hrt := by decide, hc1 := Block25600.hc1295039, hpExp := Block25600.hpExp295039, ht := by decide },
  { original := ⟨25625, by norm_num⟩, p := 295049, hp := Block25600.hp295049, r := 58450, t := 13488, hrt := by decide, hc1 := Block25600.hc1295049, hpExp := Block25600.hpExp295049, ht := by decide },
  { original := ⟨25626, by norm_num⟩, p := 295073, hp := Block25600.hp295073, r := 211007, t := 181934, hrt := by decide, hc1 := Block25600.hc1295073, hpExp := Block25600.hpExp295073, ht := by decide },
  { original := ⟨25627, by norm_num⟩, p := 295081, hp := Block25600.hp295081, r := 31391, t := 174354, hrt := by decide, hc1 := Block25600.hc1295081, hpExp := Block25600.hpExp295081, ht := by decide },
  { original := ⟨25628, by norm_num⟩, p := 295081, hp := Block25600.hp295081, r := 75327, t := 86516, hrt := by decide, hc1 := Block25600.hc1295081, hpExp := Block25600.hpExp295081, ht := by decide },
  { original := ⟨25629, by norm_num⟩, p := 295081, hp := Block25600.hp295081, r := 272791, t := 34211, hrt := by decide, hc1 := Block25600.hc1295081, hpExp := Block25600.hpExp295081, ht := by decide },
  { original := ⟨25630, by norm_num⟩, p := 295123, hp := Block25600.hp295123, r := 40027, t := 19164, hrt := by decide, hc1 := Block25600.hc1295123, hpExp := Block25600.hpExp295123, ht := by decide },
  { original := ⟨25631, by norm_num⟩, p := 295123, hp := Block25600.hp295123, r := 59823, t := 21451, hrt := by decide, hc1 := Block25600.hc1295123, hpExp := Block25600.hpExp295123, ht := by decide },
  { original := ⟨25632, by norm_num⟩, p := 295123, hp := Block25600.hp295123, r := 136190, t := 254508, hrt := by decide, hc1 := Block25600.hc1295123, hpExp := Block25600.hpExp295123, ht := by decide },
  { original := ⟨25633, by norm_num⟩, p := 295129, hp := Block25600.hp295129, r := 186890, t := 187798, hrt := by decide, hc1 := Block25600.hc1295129, hpExp := Block25600.hpExp295129, ht := by decide },
  { original := ⟨25634, by norm_num⟩, p := 295153, hp := Block25600.hp295153, r := 175543, t := 220476, hrt := by decide, hc1 := Block25600.hc1295153, hpExp := Block25600.hpExp295153, ht := by decide },
  { original := ⟨25635, by norm_num⟩, p := 295201, hp := Block25600.hp295201, r := 154308, t := 265684, hrt := by decide, hc1 := Block25600.hc1295201, hpExp := Block25600.hpExp295201, ht := by decide },
  { original := ⟨25636, by norm_num⟩, p := 295219, hp := Block25600.hp295219, r := 14404, t := 63796, hrt := by decide, hc1 := Block25600.hc1295219, hpExp := Block25600.hpExp295219, ht := by decide },
  { original := ⟨25637, by norm_num⟩, p := 295219, hp := Block25600.hp295219, r := 93068, t := 28086, hrt := by decide, hc1 := Block25600.hc1295219, hpExp := Block25600.hpExp295219, ht := by decide },
  { original := ⟨25638, by norm_num⟩, p := 295219, hp := Block25600.hp295219, r := 107855, t := 203337, hrt := by decide, hc1 := Block25600.hc1295219, hpExp := Block25600.hpExp295219, ht := by decide },
  { original := ⟨25639, by norm_num⟩, p := 295247, hp := Block25600.hp295247, r := 103638, t := 213822, hrt := by decide, hc1 := Block25600.hc1295247, hpExp := Block25600.hpExp295247, ht := by decide },
  { original := ⟨25640, by norm_num⟩, p := 295247, hp := Block25600.hp295247, r := 145034, t := 291419, hrt := by decide, hc1 := Block25600.hc1295247, hpExp := Block25600.hpExp295247, ht := by decide },
  { original := ⟨25641, by norm_num⟩, p := 295247, hp := Block25600.hp295247, r := 259956, t := 85253, hrt := by decide, hc1 := Block25600.hc1295247, hpExp := Block25600.hpExp295247, ht := by decide },
  { original := ⟨25642, by norm_num⟩, p := 295259, hp := Block25600.hp295259, r := 200361, t := 218663, hrt := by decide, hc1 := Block25600.hc1295259, hpExp := Block25600.hpExp295259, ht := by decide },
  { original := ⟨25643, by norm_num⟩, p := 295271, hp := Block25600.hp295271, r := 182626, t := 219593, hrt := by decide, hc1 := Block25600.hc1295271, hpExp := Block25600.hpExp295271, ht := by decide },
  { original := ⟨25644, by norm_num⟩, p := 295291, hp := Block25600.hp295291, r := 57241, t := 134354, hrt := by decide, hc1 := Block25600.hc1295291, hpExp := Block25600.hpExp295291, ht := by decide },
  { original := ⟨25645, by norm_num⟩, p := 295319, hp := Block25600.hp295319, r := 40202, t := 63060, hrt := by decide, hc1 := Block25600.hc1295319, hpExp := Block25600.hpExp295319, ht := by decide },
  { original := ⟨25646, by norm_num⟩, p := 295319, hp := Block25600.hp295319, r := 44967, t := 221128, hrt := by decide, hc1 := Block25600.hc1295319, hpExp := Block25600.hpExp295319, ht := by decide },
  { original := ⟨25647, by norm_num⟩, p := 295319, hp := Block25600.hp295319, r := 188099, t := 11131, hrt := by decide, hc1 := Block25600.hc1295319, hpExp := Block25600.hpExp295319, ht := by decide },
  { original := ⟨25648, by norm_num⟩, p := 295333, hp := Block25600.hp295333, r := 62675, t := 71798, hrt := by decide, hc1 := Block25600.hc1295333, hpExp := Block25600.hpExp295333, ht := by decide },
  { original := ⟨25649, by norm_num⟩, p := 295357, hp := Block25600.hp295357, r := 99539, t := 139443, hrt := by decide, hc1 := Block25600.hc1295357, hpExp := Block25600.hpExp295357, ht := by decide },
  { original := ⟨25650, by norm_num⟩, p := 295357, hp := Block25600.hp295357, r := 147699, t := 255145, hrt := by decide, hc1 := Block25600.hc1295357, hpExp := Block25600.hpExp295357, ht := by decide },
  { original := ⟨25651, by norm_num⟩, p := 295357, hp := Block25600.hp295357, r := 209783, t := 196126, hrt := by decide, hc1 := Block25600.hc1295357, hpExp := Block25600.hpExp295357, ht := by decide },
  { original := ⟨25652, by norm_num⟩, p := 295363, hp := Block25600.hp295363, r := 57531, t := 97992, hrt := by decide, hc1 := Block25600.hc1295363, hpExp := Block25600.hpExp295363, ht := by decide },
  { original := ⟨25653, by norm_num⟩, p := 295387, hp := Block25600.hp295387, r := 71245, t := 121835, hrt := by decide, hc1 := Block25600.hc1295387, hpExp := Block25600.hpExp295387, ht := by decide },
  { original := ⟨25654, by norm_num⟩, p := 295411, hp := Block25600.hp295411, r := 56687, t := 245820, hrt := by decide, hc1 := Block25600.hc1295411, hpExp := Block25600.hpExp295411, ht := by decide },
  { original := ⟨25655, by norm_num⟩, p := 295433, hp := Block25600.hp295433, r := 80367, t := 251394, hrt := by decide, hc1 := Block25600.hc1295433, hpExp := Block25600.hpExp295433, ht := by decide },
  { original := ⟨25656, by norm_num⟩, p := 295433, hp := Block25600.hp295433, r := 257981, t := 12642, hrt := by decide, hc1 := Block25600.hc1295433, hpExp := Block25600.hpExp295433, ht := by decide },
  { original := ⟨25657, by norm_num⟩, p := 295433, hp := Block25600.hp295433, r := 275778, t := 31397, hrt := by decide, hc1 := Block25600.hc1295433, hpExp := Block25600.hpExp295433, ht := by decide },
  { original := ⟨25658, by norm_num⟩, p := 295513, hp := Block25600.hp295513, r := 43527, t := 36575, hrt := by decide, hc1 := Block25600.hc1295513, hpExp := Block25600.hpExp295513, ht := by decide },
  { original := ⟨25659, by norm_num⟩, p := 295517, hp := Block25600.hp295517, r := 188785, t := 265947, hrt := by decide, hc1 := Block25600.hc1295517, hpExp := Block25600.hpExp295517, ht := by decide },
  { original := ⟨25660, by norm_num⟩, p := 295541, hp := Block25600.hp295541, r := 121458, t := 124698, hrt := by decide, hc1 := Block25600.hc1295541, hpExp := Block25600.hpExp295541, ht := by decide },
  { original := ⟨25661, by norm_num⟩, p := 295541, hp := Block25600.hp295541, r := 208918, t := 19232, hrt := by decide, hc1 := Block25600.hc1295541, hpExp := Block25600.hpExp295541, ht := by decide },
  { original := ⟨25662, by norm_num⟩, p := 295541, hp := Block25600.hp295541, r := 271556, t := 151611, hrt := by decide, hc1 := Block25600.hc1295541, hpExp := Block25600.hpExp295541, ht := by decide },
  { original := ⟨25663, by norm_num⟩, p := 295591, hp := Block25600.hp295591, r := 62483, t := 8609, hrt := by decide, hc1 := Block25600.hc1295591, hpExp := Block25600.hpExp295591, ht := by decide },
  { original := ⟨25664, by norm_num⟩, p := 295663, hp := Block25600.hp295663, r := 50062, t := 2338, hrt := by decide, hc1 := Block25600.hc1295663, hpExp := Block25600.hpExp295663, ht := by decide },
  { original := ⟨25665, by norm_num⟩, p := 295663, hp := Block25600.hp295663, r := 77285, t := 207814, hrt := by decide, hc1 := Block25600.hc1295663, hpExp := Block25600.hpExp295663, ht := by decide },
  { original := ⟨25666, by norm_num⟩, p := 295663, hp := Block25600.hp295663, r := 147933, t := 85511, hrt := by decide, hc1 := Block25600.hc1295663, hpExp := Block25600.hpExp295663, ht := by decide },
  { original := ⟨25667, by norm_num⟩, p := 295693, hp := Block25600.hp295693, r := 277151, t := 211337, hrt := by decide, hc1 := Block25600.hc1295693, hpExp := Block25600.hpExp295693, ht := by decide },
  { original := ⟨25668, by norm_num⟩, p := 295703, hp := Block25600.hp295703, r := 182831, t := 269655, hrt := by decide, hc1 := Block25600.hc1295703, hpExp := Block25600.hpExp295703, ht := by decide },
  { original := ⟨25669, by norm_num⟩, p := 295727, hp := Block25600.hp295727, r := 41507, t := 224552, hrt := by decide, hc1 := Block25600.hc1295727, hpExp := Block25600.hpExp295727, ht := by decide },
  { original := ⟨25670, by norm_num⟩, p := 295751, hp := Block25600.hp295751, r := 233949, t := 149410, hrt := by decide, hc1 := Block25600.hc1295751, hpExp := Block25600.hpExp295751, ht := by decide },
  { original := ⟨25671, by norm_num⟩, p := 295759, hp := Block25600.hp295759, r := 177289, t := 215553, hrt := by decide, hc1 := Block25600.hc1295759, hpExp := Block25600.hpExp295759, ht := by decide },
  { original := ⟨25672, by norm_num⟩, p := 295769, hp := Block25600.hp295769, r := 182583, t := 228715, hrt := by decide, hc1 := Block25600.hc1295769, hpExp := Block25600.hpExp295769, ht := by decide },
  { original := ⟨25673, by norm_num⟩, p := 295777, hp := Block25600.hp295777, r := 188869, t := 194663, hrt := by decide, hc1 := Block25600.hc1295777, hpExp := Block25600.hpExp295777, ht := by decide },
  { original := ⟨25674, by norm_num⟩, p := 295777, hp := Block25600.hp295777, r := 234517, t := 153744, hrt := by decide, hc1 := Block25600.hc1295777, hpExp := Block25600.hpExp295777, ht := by decide },
  { original := ⟨25675, by norm_num⟩, p := 295777, hp := Block25600.hp295777, r := 264668, t := 243147, hrt := by decide, hc1 := Block25600.hc1295777, hpExp := Block25600.hpExp295777, ht := by decide },
  { original := ⟨25676, by norm_num⟩, p := 295787, hp := Block25600.hp295787, r := 290528, t := 241868, hrt := by decide, hc1 := Block25600.hc1295787, hpExp := Block25600.hpExp295787, ht := by decide },
  { original := ⟨25677, by norm_num⟩, p := 295819, hp := Block25600.hp295819, r := 36482, t := 192886, hrt := by decide, hc1 := Block25600.hc1295819, hpExp := Block25600.hpExp295819, ht := by decide },
  { original := ⟨25678, by norm_num⟩, p := 295819, hp := Block25600.hp295819, r := 222591, t := 288573, hrt := by decide, hc1 := Block25600.hc1295819, hpExp := Block25600.hpExp295819, ht := by decide },
  { original := ⟨25679, by norm_num⟩, p := 295819, hp := Block25600.hp295819, r := 235148, t := 110179, hrt := by decide, hc1 := Block25600.hc1295819, hpExp := Block25600.hpExp295819, ht := by decide },
  { original := ⟨25680, by norm_num⟩, p := 295837, hp := Block25600.hp295837, r := 19105, t := 294723, hrt := by decide, hc1 := Block25600.hc1295837, hpExp := Block25600.hpExp295837, ht := by decide },
  { original := ⟨25681, by norm_num⟩, p := 295837, hp := Block25600.hp295837, r := 263833, t := 146200, hrt := by decide, hc1 := Block25600.hc1295837, hpExp := Block25600.hpExp295837, ht := by decide },
  { original := ⟨25682, by norm_num⟩, p := 295837, hp := Block25600.hp295837, r := 277161, t := 150751, hrt := by decide, hc1 := Block25600.hc1295837, hpExp := Block25600.hpExp295837, ht := by decide },
  { original := ⟨25683, by norm_num⟩, p := 295871, hp := Block25600.hp295871, r := 23142, t := 181650, hrt := by decide, hc1 := Block25600.hc1295871, hpExp := Block25600.hpExp295871, ht := by decide },
  { original := ⟨25684, by norm_num⟩, p := 295873, hp := Block25600.hp295873, r := 65420, t := 83949, hrt := by decide, hc1 := Block25600.hc1295873, hpExp := Block25600.hpExp295873, ht := by decide },
  { original := ⟨25685, by norm_num⟩, p := 295877, hp := Block25600.hp295877, r := 59097, t := 26578, hrt := by decide, hc1 := Block25600.hc1295877, hpExp := Block25600.hpExp295877, ht := by decide },
  { original := ⟨25686, by norm_num⟩, p := 295901, hp := Block25600.hp295901, r := 123664, t := 43185, hrt := by decide, hc1 := Block25600.hc1295901, hpExp := Block25600.hpExp295901, ht := by decide },
  { original := ⟨25687, by norm_num⟩, p := 295901, hp := Block25600.hp295901, r := 186880, t := 235202, hrt := by decide, hc1 := Block25600.hc1295901, hpExp := Block25600.hpExp295901, ht := by decide },
  { original := ⟨25688, by norm_num⟩, p := 295901, hp := Block25600.hp295901, r := 190317, t := 17514, hrt := by decide, hc1 := Block25600.hc1295901, hpExp := Block25600.hpExp295901, ht := by decide },
  { original := ⟨25689, by norm_num⟩, p := 295903, hp := Block25600.hp295903, r := 125256, t := 266693, hrt := by decide, hc1 := Block25600.hc1295903, hpExp := Block25600.hpExp295903, ht := by decide },
  { original := ⟨25690, by norm_num⟩, p := 295937, hp := Block25600.hp295937, r := 252069, t := 67316, hrt := by decide, hc1 := Block25600.hc1295937, hpExp := Block25600.hpExp295937, ht := by decide },
  { original := ⟨25691, by norm_num⟩, p := 295943, hp := Block25600.hp295943, r := 84088, t := 221445, hrt := by decide, hc1 := Block25600.hc1295943, hpExp := Block25600.hpExp295943, ht := by decide },
  { original := ⟨25692, by norm_num⟩, p := 295949, hp := Block25600.hp295949, r := 2130, t := 142849, hrt := by decide, hc1 := Block25600.hc1295949, hpExp := Block25600.hpExp295949, ht := by decide },
  { original := ⟨25693, by norm_num⟩, p := 295961, hp := Block25600.hp295961, r := 672, t := 128572, hrt := by decide, hc1 := Block25600.hc1295961, hpExp := Block25600.hpExp295961, ht := by decide },
  { original := ⟨25694, by norm_num⟩, p := 295961, hp := Block25600.hp295961, r := 22440, t := 270838, hrt := by decide, hc1 := Block25600.hc1295961, hpExp := Block25600.hpExp295961, ht := by decide },
  { original := ⟨25695, by norm_num⟩, p := 295961, hp := Block25600.hp295961, r := 174157, t := 192512, hrt := by decide, hc1 := Block25600.hc1295961, hpExp := Block25600.hpExp295961, ht := by decide },
  { original := ⟨25696, by norm_num⟩, p := 295973, hp := Block25600.hp295973, r := 129482, t := 2381, hrt := by decide, hc1 := Block25600.hc1295973, hpExp := Block25600.hpExp295973, ht := by decide },
  { original := ⟨25697, by norm_num⟩, p := 296027, hp := Block25600.hp296027, r := 114657, t := 122135, hrt := by decide, hc1 := Block25600.hc1296027, hpExp := Block25600.hpExp296027, ht := by decide },
  { original := ⟨25698, by norm_num⟩, p := 296027, hp := Block25600.hp296027, r := 128362, t := 89408, hrt := by decide, hc1 := Block25600.hc1296027, hpExp := Block25600.hpExp296027, ht := by decide },
  { original := ⟨25699, by norm_num⟩, p := 296027, hp := Block25600.hp296027, r := 224975, t := 84484, hrt := by decide, hc1 := Block25600.hc1296027, hpExp := Block25600.hpExp296027, ht := by decide },
  { original := ⟨25700, by norm_num⟩, p := 296041, hp := Block25600.hp296041, r := 148973, t := 21159, hrt := by decide, hc1 := Block25600.hc1296041, hpExp := Block25600.hpExp296041, ht := by decide },
  { original := ⟨25701, by norm_num⟩, p := 296041, hp := Block25600.hp296041, r := 191993, t := 145763, hrt := by decide, hc1 := Block25600.hc1296041, hpExp := Block25600.hpExp296041, ht := by decide },
  { original := ⟨25702, by norm_num⟩, p := 296041, hp := Block25600.hp296041, r := 265201, t := 129119, hrt := by decide, hc1 := Block25600.hc1296041, hpExp := Block25600.hpExp296041, ht := by decide },
  { original := ⟨25703, by norm_num⟩, p := 296047, hp := Block25600.hp296047, r := 187464, t := 209742, hrt := by decide, hc1 := Block25600.hc1296047, hpExp := Block25600.hpExp296047, ht := by decide },
  { original := ⟨25704, by norm_num⟩, p := 296071, hp := Block25600.hp296071, r := 83716, t := 86278, hrt := by decide, hc1 := Block25600.hc1296071, hpExp := Block25600.hpExp296071, ht := by decide },
  { original := ⟨25705, by norm_num⟩, p := 296083, hp := Block25600.hp296083, r := 237515, t := 76204, hrt := by decide, hc1 := Block25600.hc1296083, hpExp := Block25600.hpExp296083, ht := by decide },
  { original := ⟨25706, by norm_num⟩, p := 296099, hp := Block25600.hp296099, r := 263506, t := 144368, hrt := by decide, hc1 := Block25600.hc1296099, hpExp := Block25600.hpExp296099, ht := by decide },
  { original := ⟨25707, by norm_num⟩, p := 296117, hp := Block25600.hp296117, r := 285919, t := 23773, hrt := by decide, hc1 := Block25600.hc1296117, hpExp := Block25600.hpExp296117, ht := by decide },
  { original := ⟨25708, by norm_num⟩, p := 296129, hp := Block25600.hp296129, r := 217349, t := 292470, hrt := by decide, hc1 := Block25600.hc1296129, hpExp := Block25600.hpExp296129, ht := by decide },
  { original := ⟨25709, by norm_num⟩, p := 296129, hp := Block25600.hp296129, r := 252624, t := 148880, hrt := by decide, hc1 := Block25600.hc1296129, hpExp := Block25600.hpExp296129, ht := by decide },
  { original := ⟨25710, by norm_num⟩, p := 296129, hp := Block25600.hp296129, r := 294919, t := 150908, hrt := by decide, hc1 := Block25600.hc1296129, hpExp := Block25600.hpExp296129, ht := by decide },
  { original := ⟨25711, by norm_num⟩, p := 296159, hp := Block25600.hp296159, r := 254869, t := 122983, hrt := by decide, hc1 := Block25600.hc1296159, hpExp := Block25600.hpExp296159, ht := by decide },
  { original := ⟨25712, by norm_num⟩, p := 296183, hp := Block25600.hp296183, r := 137846, t := 177857, hrt := by decide, hc1 := Block25600.hc1296183, hpExp := Block25600.hpExp296183, ht := by decide },
  { original := ⟨25713, by norm_num⟩, p := 296201, hp := Block25600.hp296201, r := 210134, t := 166342, hrt := by decide, hc1 := Block25600.hc1296201, hpExp := Block25600.hpExp296201, ht := by decide },
  { original := ⟨25714, by norm_num⟩, p := 296213, hp := Block25600.hp296213, r := 36635, t := 232665, hrt := by decide, hc1 := Block25600.hc1296213, hpExp := Block25600.hpExp296213, ht := by decide },
  { original := ⟨25715, by norm_num⟩, p := 296213, hp := Block25600.hp296213, r := 91613, t := 166571, hrt := by decide, hc1 := Block25600.hc1296213, hpExp := Block25600.hpExp296213, ht := by decide },
  { original := ⟨25716, by norm_num⟩, p := 296213, hp := Block25600.hp296213, r := 285121, t := 193190, hrt := by decide, hc1 := Block25600.hc1296213, hpExp := Block25600.hpExp296213, ht := by decide },
  { original := ⟨25717, by norm_num⟩, p := 296221, hp := Block25600.hp296221, r := 79034, t := 64097, hrt := by decide, hc1 := Block25600.hc1296221, hpExp := Block25600.hpExp296221, ht := by decide },
  { original := ⟨25718, by norm_num⟩, p := 296221, hp := Block25600.hp296221, r := 223312, t := 94716, hrt := by decide, hc1 := Block25600.hc1296221, hpExp := Block25600.hpExp296221, ht := by decide },
  { original := ⟨25719, by norm_num⟩, p := 296221, hp := Block25600.hp296221, r := 286589, t := 137408, hrt := by decide, hc1 := Block25600.hc1296221, hpExp := Block25600.hpExp296221, ht := by decide },
  { original := ⟨25720, by norm_num⟩, p := 296237, hp := Block25600.hp296237, r := 41863, t := 35277, hrt := by decide, hc1 := Block25600.hc1296237, hpExp := Block25600.hpExp296237, ht := by decide },
  { original := ⟨25721, by norm_num⟩, p := 296237, hp := Block25600.hp296237, r := 237020, t := 154030, hrt := by decide, hc1 := Block25600.hc1296237, hpExp := Block25600.hpExp296237, ht := by decide },
  { original := ⟨25722, by norm_num⟩, p := 296237, hp := Block25600.hp296237, r := 250955, t := 106930, hrt := by decide, hc1 := Block25600.hc1296237, hpExp := Block25600.hpExp296237, ht := by decide },
  { original := ⟨25723, by norm_num⟩, p := 296243, hp := Block25600.hp296243, r := 249973, t := 141877, hrt := by decide, hc1 := Block25600.hc1296243, hpExp := Block25600.hpExp296243, ht := by decide },
  { original := ⟨25724, by norm_num⟩, p := 296249, hp := Block25600.hp296249, r := 152912, t := 147727, hrt := by decide, hc1 := Block25600.hc1296249, hpExp := Block25600.hpExp296249, ht := by decide },
  { original := ⟨25725, by norm_num⟩, p := 296251, hp := Block25600.hp296251, r := 206220, t := 214221, hrt := by decide, hc1 := Block25600.hc1296251, hpExp := Block25600.hpExp296251, ht := by decide },
  { original := ⟨25726, by norm_num⟩, p := 296269, hp := Block25600.hp296269, r := 273784, t := 144699, hrt := by decide, hc1 := Block25600.hc1296269, hpExp := Block25600.hpExp296269, ht := by decide },
  { original := ⟨25727, by norm_num⟩, p := 296279, hp := Block25600.hp296279, r := 233003, t := 114433, hrt := by decide, hc1 := Block25600.hc1296279, hpExp := Block25600.hpExp296279, ht := by decide },
  { original := ⟨25728, by norm_num⟩, p := 296287, hp := Block25600.hp296287, r := 267602, t := 174394, hrt := by decide, hc1 := Block25600.hc1296287, hpExp := Block25600.hpExp296287, ht := by decide },
  { original := ⟨25729, by norm_num⟩, p := 296347, hp := Block25600.hp296347, r := 1066, t := 219403, hrt := by decide, hc1 := Block25600.hc1296347, hpExp := Block25600.hpExp296347, ht := by decide },
  { original := ⟨25730, by norm_num⟩, p := 296353, hp := Block25600.hp296353, r := 16519, t := 247208, hrt := by decide, hc1 := Block25600.hc1296353, hpExp := Block25600.hpExp296353, ht := by decide },
  { original := ⟨25731, by norm_num⟩, p := 296353, hp := Block25600.hp296353, r := 171504, t := 175865, hrt := by decide, hc1 := Block25600.hc1296353, hpExp := Block25600.hpExp296353, ht := by decide },
  { original := ⟨25732, by norm_num⟩, p := 296353, hp := Block25600.hp296353, r := 213559, t := 169633, hrt := by decide, hc1 := Block25600.hc1296353, hpExp := Block25600.hpExp296353, ht := by decide },
  { original := ⟨25733, by norm_num⟩, p := 296377, hp := Block25600.hp296377, r := 232051, t := 177227, hrt := by decide, hc1 := Block25600.hc1296377, hpExp := Block25600.hpExp296377, ht := by decide },
  { original := ⟨25734, by norm_num⟩, p := 296437, hp := Block25600.hp296437, r := 108398, t := 281575, hrt := by decide, hc1 := Block25600.hc1296437, hpExp := Block25600.hpExp296437, ht := by decide },
  { original := ⟨25735, by norm_num⟩, p := 296441, hp := Block25600.hp296441, r := 287348, t := 118445, hrt := by decide, hc1 := Block25600.hc1296441, hpExp := Block25600.hpExp296441, ht := by decide },
  { original := ⟨25736, by norm_num⟩, p := 296477, hp := Block25600.hp296477, r := 34472, t := 117471, hrt := by decide, hc1 := Block25600.hc1296477, hpExp := Block25600.hpExp296477, ht := by decide },
  { original := ⟨25737, by norm_num⟩, p := 296477, hp := Block25600.hp296477, r := 163545, t := 54544, hrt := by decide, hc1 := Block25600.hc1296477, hpExp := Block25600.hpExp296477, ht := by decide },
  { original := ⟨25738, by norm_num⟩, p := 296477, hp := Block25600.hp296477, r := 274376, t := 124462, hrt := by decide, hc1 := Block25600.hc1296477, hpExp := Block25600.hpExp296477, ht := by decide },
  { original := ⟨25739, by norm_num⟩, p := 296479, hp := Block25600.hp296479, r := 112346, t := 170898, hrt := by decide, hc1 := Block25600.hc1296479, hpExp := Block25600.hpExp296479, ht := by decide },
  { original := ⟨25740, by norm_num⟩, p := 296479, hp := Block25600.hp296479, r := 112364, t := 154269, hrt := by decide, hc1 := Block25600.hc1296479, hpExp := Block25600.hpExp296479, ht := by decide },
  { original := ⟨25741, by norm_num⟩, p := 296479, hp := Block25600.hp296479, r := 123099, t := 267791, hrt := by decide, hc1 := Block25600.hc1296479, hpExp := Block25600.hpExp296479, ht := by decide },
  { original := ⟨25742, by norm_num⟩, p := 296489, hp := Block25600.hp296489, r := 87423, t := 173752, hrt := by decide, hc1 := Block25600.hc1296489, hpExp := Block25600.hpExp296489, ht := by decide },
  { original := ⟨25743, by norm_num⟩, p := 296489, hp := Block25600.hp296489, r := 212565, t := 272681, hrt := by decide, hc1 := Block25600.hc1296489, hpExp := Block25600.hpExp296489, ht := by decide },
  { original := ⟨25744, by norm_num⟩, p := 296489, hp := Block25600.hp296489, r := 220176, t := 146545, hrt := by decide, hc1 := Block25600.hc1296489, hpExp := Block25600.hpExp296489, ht := by decide },
  { original := ⟨25745, by norm_num⟩, p := 296503, hp := Block25600.hp296503, r := 216939, t := 138001, hrt := by decide, hc1 := Block25600.hc1296503, hpExp := Block25600.hpExp296503, ht := by decide },
  { original := ⟨25746, by norm_num⟩, p := 296507, hp := Block25600.hp296507, r := 51702, t := 110396, hrt := by decide, hc1 := Block25600.hc1296507, hpExp := Block25600.hpExp296507, ht := by decide },
  { original := ⟨25747, by norm_num⟩, p := 296507, hp := Block25600.hp296507, r := 105418, t := 168760, hrt := by decide, hc1 := Block25600.hc1296507, hpExp := Block25600.hpExp296507, ht := by decide },
  { original := ⟨25748, by norm_num⟩, p := 296507, hp := Block25600.hp296507, r := 184134, t := 17351, hrt := by decide, hc1 := Block25600.hc1296507, hpExp := Block25600.hpExp296507, ht := by decide },
  { original := ⟨25749, by norm_num⟩, p := 296509, hp := Block25600.hp296509, r := 290495, t := 130227, hrt := by decide, hc1 := Block25600.hc1296509, hpExp := Block25600.hpExp296509, ht := by decide },
  { original := ⟨25750, by norm_num⟩, p := 296519, hp := Block25600.hp296519, r := 251606, t := 96727, hrt := by decide, hc1 := Block25600.hc1296519, hpExp := Block25600.hpExp296519, ht := by decide },
  { original := ⟨25751, by norm_num⟩, p := 296551, hp := Block25600.hp296551, r := 202113, t := 281782, hrt := by decide, hc1 := Block25600.hc1296551, hpExp := Block25600.hpExp296551, ht := by decide },
  { original := ⟨25752, by norm_num⟩, p := 296551, hp := Block25600.hp296551, r := 202797, t := 107540, hrt := by decide, hc1 := Block25600.hc1296551, hpExp := Block25600.hpExp296551, ht := by decide },
  { original := ⟨25753, by norm_num⟩, p := 296551, hp := Block25600.hp296551, r := 285025, t := 203780, hrt := by decide, hc1 := Block25600.hc1296551, hpExp := Block25600.hpExp296551, ht := by decide },
  { original := ⟨25754, by norm_num⟩, p := 296557, hp := Block25600.hp296557, r := 169831, t := 184586, hrt := by decide, hc1 := Block25600.hc1296557, hpExp := Block25600.hpExp296557, ht := by decide },
  { original := ⟨25755, by norm_num⟩, p := 296561, hp := Block25600.hp296561, r := 35864, t := 48053, hrt := by decide, hc1 := Block25600.hc1296561, hpExp := Block25600.hpExp296561, ht := by decide },
  { original := ⟨25756, by norm_num⟩, p := 296561, hp := Block25600.hp296561, r := 82544, t := 39681, hrt := by decide, hc1 := Block25600.hc1296561, hpExp := Block25600.hpExp296561, ht := by decide },
  { original := ⟨25757, by norm_num⟩, p := 296561, hp := Block25600.hp296561, r := 131558, t := 208827, hrt := by decide, hc1 := Block25600.hc1296561, hpExp := Block25600.hpExp296561, ht := by decide },
  { original := ⟨25758, by norm_num⟩, p := 296563, hp := Block25600.hp296563, r := 9883, t := 18118, hrt := by decide, hc1 := Block25600.hc1296563, hpExp := Block25600.hpExp296563, ht := by decide },
  { original := ⟨25759, by norm_num⟩, p := 296579, hp := Block25600.hp296579, r := 53845, t := 143255, hrt := by decide, hc1 := Block25600.hc1296579, hpExp := Block25600.hpExp296579, ht := by decide },
  { original := ⟨25760, by norm_num⟩, p := 296581, hp := Block25600.hp296581, r := 53952, t := 177599, hrt := by decide, hc1 := Block25600.hc1296581, hpExp := Block25600.hpExp296581, ht := by decide },
  { original := ⟨25761, by norm_num⟩, p := 296581, hp := Block25600.hp296581, r := 82183, t := 89658, hrt := by decide, hc1 := Block25600.hc1296581, hpExp := Block25600.hpExp296581, ht := by decide },
  { original := ⟨25762, by norm_num⟩, p := 296581, hp := Block25600.hp296581, r := 191142, t := 29324, hrt := by decide, hc1 := Block25600.hc1296581, hpExp := Block25600.hpExp296581, ht := by decide },
  { original := ⟨25763, by norm_num⟩, p := 296587, hp := Block25600.hp296587, r := 264, t := 99551, hrt := by decide, hc1 := Block25600.hc1296587, hpExp := Block25600.hpExp296587, ht := by decide },
  { original := ⟨25764, by norm_num⟩, p := 296591, hp := Block25600.hp296591, r := 50104, t := 295231, hrt := by decide, hc1 := Block25600.hc1296591, hpExp := Block25600.hpExp296591, ht := by decide },
  { original := ⟨25765, by norm_num⟩, p := 296669, hp := Block25600.hp296669, r := 13823, t := 244587, hrt := by decide, hc1 := Block25600.hc1296669, hpExp := Block25600.hpExp296669, ht := by decide },
  { original := ⟨25766, by norm_num⟩, p := 296687, hp := Block25600.hp296687, r := 60241, t := 202274, hrt := by decide, hc1 := Block25600.hc1296687, hpExp := Block25600.hpExp296687, ht := by decide },
  { original := ⟨25767, by norm_num⟩, p := 296693, hp := Block25600.hp296693, r := 11929, t := 142128, hrt := by decide, hc1 := Block25600.hc1296693, hpExp := Block25600.hpExp296693, ht := by decide },
  { original := ⟨25768, by norm_num⟩, p := 296719, hp := Block25600.hp296719, r := 220579, t := 88207, hrt := by decide, hc1 := Block25600.hc1296719, hpExp := Block25600.hpExp296719, ht := by decide },
  { original := ⟨25769, by norm_num⟩, p := 296729, hp := Block25600.hp296729, r := 120319, t := 96311, hrt := by decide, hc1 := Block25600.hc1296729, hpExp := Block25600.hpExp296729, ht := by decide },
  { original := ⟨25770, by norm_num⟩, p := 296731, hp := Block25600.hp296731, r := 113627, t := 147840, hrt := by decide, hc1 := Block25600.hc1296731, hpExp := Block25600.hpExp296731, ht := by decide },
  { original := ⟨25771, by norm_num⟩, p := 296741, hp := Block25600.hp296741, r := 30522, t := 9728, hrt := by decide, hc1 := Block25600.hc1296741, hpExp := Block25600.hpExp296741, ht := by decide },
  { original := ⟨25772, by norm_num⟩, p := 296741, hp := Block25600.hp296741, r := 141908, t := 217206, hrt := by decide, hc1 := Block25600.hc1296741, hpExp := Block25600.hpExp296741, ht := by decide },
  { original := ⟨25773, by norm_num⟩, p := 296741, hp := Block25600.hp296741, r := 285820, t := 69807, hrt := by decide, hc1 := Block25600.hc1296741, hpExp := Block25600.hpExp296741, ht := by decide },
  { original := ⟨25774, by norm_num⟩, p := 296749, hp := Block25600.hp296749, r := 73393, t := 98828, hrt := by decide, hc1 := Block25600.hc1296749, hpExp := Block25600.hpExp296749, ht := by decide },
  { original := ⟨25775, by norm_num⟩, p := 296797, hp := Block25600.hp296797, r := 9133, t := 203751, hrt := by decide, hc1 := Block25600.hc1296797, hpExp := Block25600.hpExp296797, ht := by decide },
  { original := ⟨25776, by norm_num⟩, p := 296819, hp := Block25600.hp296819, r := 261233, t := 123242, hrt := by decide, hc1 := Block25600.hc1296819, hpExp := Block25600.hpExp296819, ht := by decide },
  { original := ⟨25777, by norm_num⟩, p := 296831, hp := Block25600.hp296831, r := 47000, t := 195222, hrt := by decide, hc1 := Block25600.hc1296831, hpExp := Block25600.hpExp296831, ht := by decide },
  { original := ⟨25778, by norm_num⟩, p := 296909, hp := Block25600.hp296909, r := 92706, t := 242254, hrt := by decide, hc1 := Block25600.hc1296909, hpExp := Block25600.hpExp296909, ht := by decide },
  { original := ⟨25779, by norm_num⟩, p := 296909, hp := Block25600.hp296909, r := 145916, t := 203667, hrt := by decide, hc1 := Block25600.hc1296909, hpExp := Block25600.hpExp296909, ht := by decide },
  { original := ⟨25780, by norm_num⟩, p := 296909, hp := Block25600.hp296909, r := 295888, t := 147897, hrt := by decide, hc1 := Block25600.hc1296909, hpExp := Block25600.hpExp296909, ht := by decide },
  { original := ⟨25781, by norm_num⟩, p := 296921, hp := Block25600.hp296921, r := 227556, t := 254897, hrt := by decide, hc1 := Block25600.hc1296921, hpExp := Block25600.hpExp296921, ht := by decide },
  { original := ⟨25782, by norm_num⟩, p := 296929, hp := Block25600.hp296929, r := 124906, t := 247543, hrt := by decide, hc1 := Block25600.hc1296929, hpExp := Block25600.hpExp296929, ht := by decide },
  { original := ⟨25783, by norm_num⟩, p := 296941, hp := Block25600.hp296941, r := 53273, t := 93356, hrt := by decide, hc1 := Block25600.hc1296941, hpExp := Block25600.hpExp296941, ht := by decide },
  { original := ⟨25784, by norm_num⟩, p := 296941, hp := Block25600.hp296941, r := 91063, t := 181887, hrt := by decide, hc1 := Block25600.hc1296941, hpExp := Block25600.hpExp296941, ht := by decide },
  { original := ⟨25785, by norm_num⟩, p := 296941, hp := Block25600.hp296941, r := 275027, t := 21698, hrt := by decide, hc1 := Block25600.hc1296941, hpExp := Block25600.hpExp296941, ht := by decide },
  { original := ⟨25786, by norm_num⟩, p := 296969, hp := Block25600.hp296969, r := 214124, t := 6631, hrt := by decide, hc1 := Block25600.hc1296969, hpExp := Block25600.hpExp296969, ht := by decide },
  { original := ⟨25787, by norm_num⟩, p := 296971, hp := Block25600.hp296971, r := 214006, t := 234100, hrt := by decide, hc1 := Block25600.hc1296971, hpExp := Block25600.hpExp296971, ht := by decide },
  { original := ⟨25788, by norm_num⟩, p := 297019, hp := Block25600.hp297019, r := 93775, t := 53078, hrt := by decide, hc1 := Block25600.hc1297019, hpExp := Block25600.hpExp297019, ht := by decide },
  { original := ⟨25789, by norm_num⟩, p := 297023, hp := Block25600.hp297023, r := 132764, t := 296879, hrt := by decide, hc1 := Block25600.hc1297023, hpExp := Block25600.hpExp297023, ht := by decide },
  { original := ⟨25790, by norm_num⟩, p := 297067, hp := Block25600.hp297067, r := 162412, t := 22866, hrt := by decide, hc1 := Block25600.hc1297067, hpExp := Block25600.hpExp297067, ht := by decide },
  { original := ⟨25791, by norm_num⟩, p := 297079, hp := Block25600.hp297079, r := 50904, t := 208005, hrt := by decide, hc1 := Block25600.hc1297079, hpExp := Block25600.hpExp297079, ht := by decide },
  { original := ⟨25792, by norm_num⟩, p := 297079, hp := Block25600.hp297079, r := 86772, t := 67062, hrt := by decide, hc1 := Block25600.hc1297079, hpExp := Block25600.hpExp297079, ht := by decide },
  { original := ⟨25793, by norm_num⟩, p := 297079, hp := Block25600.hp297079, r := 287622, t := 22012, hrt := by decide, hc1 := Block25600.hc1297079, hpExp := Block25600.hpExp297079, ht := by decide },
  { original := ⟨25794, by norm_num⟩, p := 297083, hp := Block25600.hp297083, r := 210518, t := 6160, hrt := by decide, hc1 := Block25600.hc1297083, hpExp := Block25600.hpExp297083, ht := by decide },
  { original := ⟨25795, by norm_num⟩, p := 297133, hp := Block25600.hp297133, r := 46623, t := 223018, hrt := by decide, hc1 := Block25600.hc1297133, hpExp := Block25600.hpExp297133, ht := by decide },
  { original := ⟨25796, by norm_num⟩, p := 297151, hp := Block25600.hp297151, r := 229282, t := 226701, hrt := by decide, hc1 := Block25600.hc1297151, hpExp := Block25600.hpExp297151, ht := by decide },
  { original := ⟨25797, by norm_num⟩, p := 297161, hp := Block25600.hp297161, r := 252921, t := 157255, hrt := by decide, hc1 := Block25600.hc1297161, hpExp := Block25600.hpExp297161, ht := by decide },
  { original := ⟨25798, by norm_num⟩, p := 297169, hp := Block25600.hp297169, r := 39871, t := 263217, hrt := by decide, hc1 := Block25600.hc1297169, hpExp := Block25600.hpExp297169, ht := by decide },
  { original := ⟨25799, by norm_num⟩, p := 297247, hp := Block25600.hp297247, r := 68144, t := 141977, hrt := by decide, hc1 := Block25600.hc1297247, hpExp := Block25600.hpExp297247, ht := by decide },
  { original := ⟨25800, by norm_num⟩, p := 297251, hp := Block25600.hp297251, r := 241797, t := 92948, hrt := by decide, hc1 := Block25600.hc1297251, hpExp := Block25600.hpExp297251, ht := by decide },
  { original := ⟨25801, by norm_num⟩, p := 297257, hp := Block25600.hp297257, r := 164829, t := 184517, hrt := by decide, hc1 := Block25600.hc1297257, hpExp := Block25600.hpExp297257, ht := by decide },
  { original := ⟨25802, by norm_num⟩, p := 297289, hp := Block25600.hp297289, r := 251317, t := 220387, hrt := by decide, hc1 := Block25600.hc1297289, hpExp := Block25600.hpExp297289, ht := by decide },
  { original := ⟨25803, by norm_num⟩, p := 297317, hp := Block25600.hp297317, r := 135738, t := 258452, hrt := by decide, hc1 := Block25600.hc1297317, hpExp := Block25600.hpExp297317, ht := by decide },
  { original := ⟨25804, by norm_num⟩, p := 297359, hp := Block25600.hp297359, r := 28222, t := 162703, hrt := by decide, hc1 := Block25600.hc1297359, hpExp := Block25600.hpExp297359, ht := by decide },
  { original := ⟨25805, by norm_num⟩, p := 297371, hp := Block25600.hp297371, r := 17725, t := 80881, hrt := by decide, hc1 := Block25600.hc1297371, hpExp := Block25600.hpExp297371, ht := by decide },
  { original := ⟨25806, by norm_num⟩, p := 297371, hp := Block25600.hp297371, r := 201694, t := 103599, hrt := by decide, hc1 := Block25600.hc1297371, hpExp := Block25600.hpExp297371, ht := by decide },
  { original := ⟨25807, by norm_num⟩, p := 297371, hp := Block25600.hp297371, r := 244085, t := 112891, hrt := by decide, hc1 := Block25600.hc1297371, hpExp := Block25600.hpExp297371, ht := by decide },
  { original := ⟨25808, by norm_num⟩, p := 297377, hp := Block25600.hp297377, r := 39861, t := 114031, hrt := by decide, hc1 := Block25600.hc1297377, hpExp := Block25600.hpExp297377, ht := by decide },
  { original := ⟨25809, by norm_num⟩, p := 297397, hp := Block25600.hp297397, r := 77016, t := 239802, hrt := by decide, hc1 := Block25600.hc1297397, hpExp := Block25600.hpExp297397, ht := by decide },
  { original := ⟨25810, by norm_num⟩, p := 297403, hp := Block25600.hp297403, r := 176785, t := 238888, hrt := by decide, hc1 := Block25600.hc1297403, hpExp := Block25600.hpExp297403, ht := by decide },
  { original := ⟨25811, by norm_num⟩, p := 297421, hp := Block25600.hp297421, r := 22787, t := 88363, hrt := by decide, hc1 := Block25600.hc1297421, hpExp := Block25600.hpExp297421, ht := by decide },
  { original := ⟨25812, by norm_num⟩, p := 297467, hp := Block25600.hp297467, r := 185538, t := 118144, hrt := by decide, hc1 := Block25600.hc1297467, hpExp := Block25600.hpExp297467, ht := by decide },
  { original := ⟨25813, by norm_num⟩, p := 297469, hp := Block25600.hp297469, r := 247888, t := 752, hrt := by decide, hc1 := Block25600.hc1297469, hpExp := Block25600.hpExp297469, ht := by decide },
  { original := ⟨25814, by norm_num⟩, p := 297481, hp := Block25600.hp297481, r := 18392, t := 43073, hrt := by decide, hc1 := Block25600.hc1297481, hpExp := Block25600.hpExp297481, ht := by decide },
  { original := ⟨25815, by norm_num⟩, p := 297509, hp := Block25600.hp297509, r := 150367, t := 85849, hrt := by decide, hc1 := Block25600.hc1297509, hpExp := Block25600.hpExp297509, ht := by decide },
  { original := ⟨25816, by norm_num⟩, p := 297523, hp := Block25600.hp297523, r := 82467, t := 50219, hrt := by decide, hc1 := Block25600.hc1297523, hpExp := Block25600.hpExp297523, ht := by decide },
  { original := ⟨25817, by norm_num⟩, p := 297523, hp := Block25600.hp297523, r := 140776, t := 12335, hrt := by decide, hc1 := Block25600.hc1297523, hpExp := Block25600.hpExp297523, ht := by decide },
  { original := ⟨25818, by norm_num⟩, p := 297523, hp := Block25600.hp297523, r := 161304, t := 234969, hrt := by decide, hc1 := Block25600.hc1297523, hpExp := Block25600.hpExp297523, ht := by decide },
  { original := ⟨25819, by norm_num⟩, p := 297533, hp := Block25600.hp297533, r := 90985, t := 242152, hrt := by decide, hc1 := Block25600.hc1297533, hpExp := Block25600.hpExp297533, ht := by decide },
  { original := ⟨25820, by norm_num⟩, p := 297581, hp := Block25600.hp297581, r := 25691, t := 188596, hrt := by decide, hc1 := Block25600.hc1297581, hpExp := Block25600.hpExp297581, ht := by decide },
  { original := ⟨25821, by norm_num⟩, p := 297601, hp := Block25600.hp297601, r := 21443, t := 165921, hrt := by decide, hc1 := Block25600.hc1297601, hpExp := Block25600.hpExp297601, ht := by decide },
  { original := ⟨25822, by norm_num⟩, p := 297607, hp := Block25600.hp297607, r := 172667, t := 297326, hrt := by decide, hc1 := Block25600.hc1297607, hpExp := Block25600.hpExp297607, ht := by decide },
  { original := ⟨25823, by norm_num⟩, p := 297613, hp := Block25600.hp297613, r := 252632, t := 35681, hrt := by decide, hc1 := Block25600.hc1297613, hpExp := Block25600.hpExp297613, ht := by decide },
  { original := ⟨25824, by norm_num⟩, p := 297617, hp := Block25600.hp297617, r := 254923, t := 114974, hrt := by decide, hc1 := Block25600.hc1297617, hpExp := Block25600.hpExp297617, ht := by decide },
  { original := ⟨25825, by norm_num⟩, p := 297623, hp := Block25600.hp297623, r := 101590, t := 192082, hrt := by decide, hc1 := Block25600.hc1297623, hpExp := Block25600.hpExp297623, ht := by decide },
  { original := ⟨25826, by norm_num⟩, p := 297623, hp := Block25600.hp297623, r := 126899, t := 64974, hrt := by decide, hc1 := Block25600.hc1297623, hpExp := Block25600.hpExp297623, ht := by decide },
  { original := ⟨25827, by norm_num⟩, p := 297623, hp := Block25600.hp297623, r := 216912, t := 40567, hrt := by decide, hc1 := Block25600.hc1297623, hpExp := Block25600.hpExp297623, ht := by decide },
  { original := ⟨25828, by norm_num⟩, p := 297629, hp := Block25600.hp297629, r := 218218, t := 258697, hrt := by decide, hc1 := Block25600.hc1297629, hpExp := Block25600.hpExp297629, ht := by decide },
  { original := ⟨25829, by norm_num⟩, p := 297659, hp := Block25600.hp297659, r := 13854, t := 22045, hrt := by decide, hc1 := Block25600.hc1297659, hpExp := Block25600.hpExp297659, ht := by decide },
  { original := ⟨25830, by norm_num⟩, p := 297707, hp := Block25600.hp297707, r := 114068, t := 146448, hrt := by decide, hc1 := Block25600.hc1297707, hpExp := Block25600.hpExp297707, ht := by decide },
  { original := ⟨25831, by norm_num⟩, p := 297719, hp := Block25600.hp297719, r := 11633, t := 52705, hrt := by decide, hc1 := Block25600.hc1297719, hpExp := Block25600.hpExp297719, ht := by decide },
  { original := ⟨25832, by norm_num⟩, p := 297719, hp := Block25600.hp297719, r := 145430, t := 168730, hrt := by decide, hc1 := Block25600.hc1297719, hpExp := Block25600.hpExp297719, ht := by decide },
  { original := ⟨25833, by norm_num⟩, p := 297719, hp := Block25600.hp297719, r := 182514, t := 76284, hrt := by decide, hc1 := Block25600.hc1297719, hpExp := Block25600.hpExp297719, ht := by decide },
  { original := ⟨25834, by norm_num⟩, p := 297727, hp := Block25600.hp297727, r := 178382, t := 134139, hrt := by decide, hc1 := Block25600.hc1297727, hpExp := Block25600.hpExp297727, ht := by decide },
  { original := ⟨25835, by norm_num⟩, p := 297757, hp := Block25600.hp297757, r := 238078, t := 72795, hrt := by decide, hc1 := Block25600.hc1297757, hpExp := Block25600.hpExp297757, ht := by decide },
  { original := ⟨25836, by norm_num⟩, p := 297797, hp := Block25600.hp297797, r := 88420, t := 293847, hrt := by decide, hc1 := Block25600.hc1297797, hpExp := Block25600.hpExp297797, ht := by decide },
  { original := ⟨25837, by norm_num⟩, p := 297809, hp := Block25600.hp297809, r := 216881, t := 278178, hrt := by decide, hc1 := Block25600.hc1297809, hpExp := Block25600.hpExp297809, ht := by decide },
  { original := ⟨25838, by norm_num⟩, p := 297811, hp := Block25600.hp297811, r := 145612, t := 297004, hrt := by decide, hc1 := Block25600.hc1297811, hpExp := Block25600.hpExp297811, ht := by decide },
  { original := ⟨25839, by norm_num⟩, p := 297833, hp := Block25600.hp297833, r := 149847, t := 175411, hrt := by decide, hc1 := Block25600.hc1297833, hpExp := Block25600.hpExp297833, ht := by decide },
  { original := ⟨25840, by norm_num⟩, p := 297853, hp := Block25600.hp297853, r := 207688, t := 95703, hrt := by decide, hc1 := Block25600.hc1297853, hpExp := Block25600.hpExp297853, ht := by decide },
  { original := ⟨25841, by norm_num⟩, p := 297853, hp := Block25600.hp297853, r := 235154, t := 151423, hrt := by decide, hc1 := Block25600.hc1297853, hpExp := Block25600.hpExp297853, ht := by decide },
  { original := ⟨25842, by norm_num⟩, p := 297853, hp := Block25600.hp297853, r := 287468, t := 50727, hrt := by decide, hc1 := Block25600.hc1297853, hpExp := Block25600.hpExp297853, ht := by decide },
  { original := ⟨25843, by norm_num⟩, p := 297889, hp := Block25600.hp297889, r := 14319, t := 295786, hrt := by decide, hc1 := Block25600.hc1297889, hpExp := Block25600.hpExp297889, ht := by decide },
  { original := ⟨25844, by norm_num⟩, p := 297889, hp := Block25600.hp297889, r := 88353, t := 126096, hrt := by decide, hc1 := Block25600.hc1297889, hpExp := Block25600.hpExp297889, ht := by decide },
  { original := ⟨25845, by norm_num⟩, p := 297889, hp := Block25600.hp297889, r := 247910, t := 173896, hrt := by decide, hc1 := Block25600.hc1297889, hpExp := Block25600.hpExp297889, ht := by decide },
  { original := ⟨25846, by norm_num⟩, p := 297907, hp := Block25600.hp297907, r := 281651, t := 87470, hrt := by decide, hc1 := Block25600.hc1297907, hpExp := Block25600.hpExp297907, ht := by decide },
  { original := ⟨25847, by norm_num⟩, p := 297931, hp := Block25600.hp297931, r := 143904, t := 241749, hrt := by decide, hc1 := Block25600.hc1297931, hpExp := Block25600.hpExp297931, ht := by decide },
  { original := ⟨25848, by norm_num⟩, p := 297953, hp := Block25600.hp297953, r := 123642, t := 261886, hrt := by decide, hc1 := Block25600.hc1297953, hpExp := Block25600.hpExp297953, ht := by decide },
  { original := ⟨25849, by norm_num⟩, p := 297967, hp := Block25600.hp297967, r := 20373, t := 11885, hrt := by decide, hc1 := Block25600.hc1297967, hpExp := Block25600.hpExp297967, ht := by decide },
  { original := ⟨25850, by norm_num⟩, p := 297967, hp := Block25600.hp297967, r := 149524, t := 169918, hrt := by decide, hc1 := Block25600.hc1297967, hpExp := Block25600.hpExp297967, ht := by decide },
  { original := ⟨25851, by norm_num⟩, p := 297967, hp := Block25600.hp297967, r := 221051, t := 116164, hrt := by decide, hc1 := Block25600.hc1297967, hpExp := Block25600.hpExp297967, ht := by decide },
  { original := ⟨25852, by norm_num⟩, p := 297971, hp := Block25600.hp297971, r := 20365, t := 230656, hrt := by decide, hc1 := Block25600.hc1297971, hpExp := Block25600.hpExp297971, ht := by decide },
  { original := ⟨25853, by norm_num⟩, p := 297971, hp := Block25600.hp297971, r := 129793, t := 141026, hrt := by decide, hc1 := Block25600.hc1297971, hpExp := Block25600.hpExp297971, ht := by decide },
  { original := ⟨25854, by norm_num⟩, p := 297971, hp := Block25600.hp297971, r := 284496, t := 224260, hrt := by decide, hc1 := Block25600.hc1297971, hpExp := Block25600.hpExp297971, ht := by decide },
  { original := ⟨25855, by norm_num⟩, p := 297989, hp := Block25600.hp297989, r := 233897, t := 180612, hrt := by decide, hc1 := Block25600.hc1297989, hpExp := Block25600.hpExp297989, ht := by decide },
  { original := ⟨25856, by norm_num⟩, p := 297991, hp := Block25600.hp297991, r := 91452, t := 121834, hrt := by decide, hc1 := Block25600.hc1297991, hpExp := Block25600.hpExp297991, ht := by decide },
  { original := ⟨25857, by norm_num⟩, p := 298021, hp := Block25600.hp298021, r := 214914, t := 88201, hrt := by decide, hc1 := Block25600.hc1298021, hpExp := Block25600.hpExp298021, ht := by decide },
  { original := ⟨25858, by norm_num⟩, p := 298031, hp := Block25600.hp298031, r := 244238, t := 113320, hrt := by decide, hc1 := Block25600.hc1298031, hpExp := Block25600.hpExp298031, ht := by decide },
  { original := ⟨25859, by norm_num⟩, p := 298043, hp := Block25600.hp298043, r := 244678, t := 5585, hrt := by decide, hc1 := Block25600.hc1298043, hpExp := Block25600.hpExp298043, ht := by decide },
  { original := ⟨25860, by norm_num⟩, p := 298049, hp := Block25600.hp298049, r := 155735, t := 227745, hrt := by decide, hc1 := Block25600.hc1298049, hpExp := Block25600.hpExp298049, ht := by decide },
  { original := ⟨25861, by norm_num⟩, p := 298063, hp := Block25600.hp298063, r := 108367, t := 149334, hrt := by decide, hc1 := Block25600.hc1298063, hpExp := Block25600.hpExp298063, ht := by decide },
  { original := ⟨25862, by norm_num⟩, p := 298087, hp := Block25600.hp298087, r := 125741, t := 10879, hrt := by decide, hc1 := Block25600.hc1298087, hpExp := Block25600.hpExp298087, ht := by decide },
  { original := ⟨25863, by norm_num⟩, p := 298087, hp := Block25600.hp298087, r := 197734, t := 42527, hrt := by decide, hc1 := Block25600.hc1298087, hpExp := Block25600.hpExp298087, ht := by decide },
  { original := ⟨25864, by norm_num⟩, p := 298087, hp := Block25600.hp298087, r := 268277, t := 244681, hrt := by decide, hc1 := Block25600.hc1298087, hpExp := Block25600.hpExp298087, ht := by decide },
  { original := ⟨25865, by norm_num⟩, p := 298099, hp := Block25600.hp298099, r := 752, t := 220907, hrt := by decide, hc1 := Block25600.hc1298099, hpExp := Block25600.hpExp298099, ht := by decide },
  { original := ⟨25866, by norm_num⟩, p := 298099, hp := Block25600.hp298099, r := 22451, t := 287462, hrt := by decide, hc1 := Block25600.hc1298099, hpExp := Block25600.hpExp298099, ht := by decide },
  { original := ⟨25867, by norm_num⟩, p := 298099, hp := Block25600.hp298099, r := 146100, t := 87829, hrt := by decide, hc1 := Block25600.hc1298099, hpExp := Block25600.hpExp298099, ht := by decide },
  { original := ⟨25868, by norm_num⟩, p := 298153, hp := Block25600.hp298153, r := 105768, t := 291373, hrt := by decide, hc1 := Block25600.hc1298153, hpExp := Block25600.hpExp298153, ht := by decide },
  { original := ⟨25869, by norm_num⟩, p := 298157, hp := Block25600.hp298157, r := 263980, t := 55055, hrt := by decide, hc1 := Block25600.hc1298157, hpExp := Block25600.hpExp298157, ht := by decide },
  { original := ⟨25870, by norm_num⟩, p := 298171, hp := Block25600.hp298171, r := 23914, t := 126230, hrt := by decide, hc1 := Block25600.hc1298171, hpExp := Block25600.hpExp298171, ht := by decide },
  { original := ⟨25871, by norm_num⟩, p := 298171, hp := Block25600.hp298171, r := 111803, t := 89620, hrt := by decide, hc1 := Block25600.hc1298171, hpExp := Block25600.hpExp298171, ht := by decide },
  { original := ⟨25872, by norm_num⟩, p := 298171, hp := Block25600.hp298171, r := 244481, t := 82321, hrt := by decide, hc1 := Block25600.hc1298171, hpExp := Block25600.hpExp298171, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime25600 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert25600 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert25600_original : CertSeq 25600 cert25600 := by intro i; fin_cases i <;> rfl

theorem cert25600_rawRoot (i : Fin 256) : rawEval (cert25600 i).p (cert25600 i).r = 0 := by
  exact cert_rawRoot (cert25600 i)

@[simp] theorem prime25600_absNorm (i : Fin 256) :
    (prime25600 i).asIdeal.absNorm = (cert25600 i).p := by
  simp [prime25600]

@[simp] theorem prime25600_inertiaDeg (i : Fin 256) :
    (prime25600 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime25600]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert25600_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert25600_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime25600_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime25600_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
