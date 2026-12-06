import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block19712
theorem hp221317 : Nat.Prime 221317 := by norm_num
theorem hc1221317 : (K28Cubic.c1 : ZMod 221317) ≠ 0 := by decide
theorem hpExp221317 : ¬ 221317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221327 : Nat.Prime 221327 := by norm_num
theorem hc1221327 : (K28Cubic.c1 : ZMod 221327) ≠ 0 := by decide
theorem hpExp221327 : ¬ 221327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221399 : Nat.Prime 221399 := by norm_num
theorem hc1221399 : (K28Cubic.c1 : ZMod 221399) ≠ 0 := by decide
theorem hpExp221399 : ¬ 221399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221401 : Nat.Prime 221401 := by norm_num
theorem hc1221401 : (K28Cubic.c1 : ZMod 221401) ≠ 0 := by decide
theorem hpExp221401 : ¬ 221401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221411 : Nat.Prime 221411 := by norm_num
theorem hc1221411 : (K28Cubic.c1 : ZMod 221411) ≠ 0 := by decide
theorem hpExp221411 : ¬ 221411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221413 : Nat.Prime 221413 := by norm_num
theorem hc1221413 : (K28Cubic.c1 : ZMod 221413) ≠ 0 := by decide
theorem hpExp221413 : ¬ 221413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221447 : Nat.Prime 221447 := by norm_num
theorem hc1221447 : (K28Cubic.c1 : ZMod 221447) ≠ 0 := by decide
theorem hpExp221447 : ¬ 221447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221461 : Nat.Prime 221461 := by norm_num
theorem hc1221461 : (K28Cubic.c1 : ZMod 221461) ≠ 0 := by decide
theorem hpExp221461 : ¬ 221461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221477 : Nat.Prime 221477 := by norm_num
theorem hc1221477 : (K28Cubic.c1 : ZMod 221477) ≠ 0 := by decide
theorem hpExp221477 : ¬ 221477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221537 : Nat.Prime 221537 := by norm_num
theorem hc1221537 : (K28Cubic.c1 : ZMod 221537) ≠ 0 := by decide
theorem hpExp221537 : ¬ 221537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221539 : Nat.Prime 221539 := by norm_num
theorem hc1221539 : (K28Cubic.c1 : ZMod 221539) ≠ 0 := by decide
theorem hpExp221539 : ¬ 221539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221581 : Nat.Prime 221581 := by norm_num
theorem hc1221581 : (K28Cubic.c1 : ZMod 221581) ≠ 0 := by decide
theorem hpExp221581 : ¬ 221581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221623 : Nat.Prime 221623 := by norm_num
theorem hc1221623 : (K28Cubic.c1 : ZMod 221623) ≠ 0 := by decide
theorem hpExp221623 : ¬ 221623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221657 : Nat.Prime 221657 := by norm_num
theorem hc1221657 : (K28Cubic.c1 : ZMod 221657) ≠ 0 := by decide
theorem hpExp221657 : ¬ 221657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221659 : Nat.Prime 221659 := by norm_num
theorem hc1221659 : (K28Cubic.c1 : ZMod 221659) ≠ 0 := by decide
theorem hpExp221659 : ¬ 221659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221671 : Nat.Prime 221671 := by norm_num
theorem hc1221671 : (K28Cubic.c1 : ZMod 221671) ≠ 0 := by decide
theorem hpExp221671 : ¬ 221671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221707 : Nat.Prime 221707 := by norm_num
theorem hc1221707 : (K28Cubic.c1 : ZMod 221707) ≠ 0 := by decide
theorem hpExp221707 : ¬ 221707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221713 : Nat.Prime 221713 := by norm_num
theorem hc1221713 : (K28Cubic.c1 : ZMod 221713) ≠ 0 := by decide
theorem hpExp221713 : ¬ 221713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221719 : Nat.Prime 221719 := by norm_num
theorem hc1221719 : (K28Cubic.c1 : ZMod 221719) ≠ 0 := by decide
theorem hpExp221719 : ¬ 221719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221723 : Nat.Prime 221723 := by norm_num
theorem hc1221723 : (K28Cubic.c1 : ZMod 221723) ≠ 0 := by decide
theorem hpExp221723 : ¬ 221723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221737 : Nat.Prime 221737 := by norm_num
theorem hc1221737 : (K28Cubic.c1 : ZMod 221737) ≠ 0 := by decide
theorem hpExp221737 : ¬ 221737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221773 : Nat.Prime 221773 := by norm_num
theorem hc1221773 : (K28Cubic.c1 : ZMod 221773) ≠ 0 := by decide
theorem hpExp221773 : ¬ 221773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221797 : Nat.Prime 221797 := by norm_num
theorem hc1221797 : (K28Cubic.c1 : ZMod 221797) ≠ 0 := by decide
theorem hpExp221797 : ¬ 221797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221807 : Nat.Prime 221807 := by norm_num
theorem hc1221807 : (K28Cubic.c1 : ZMod 221807) ≠ 0 := by decide
theorem hpExp221807 : ¬ 221807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221831 : Nat.Prime 221831 := by norm_num
theorem hc1221831 : (K28Cubic.c1 : ZMod 221831) ≠ 0 := by decide
theorem hpExp221831 : ¬ 221831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221849 : Nat.Prime 221849 := by norm_num
theorem hc1221849 : (K28Cubic.c1 : ZMod 221849) ≠ 0 := by decide
theorem hpExp221849 : ¬ 221849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221891 : Nat.Prime 221891 := by norm_num
theorem hc1221891 : (K28Cubic.c1 : ZMod 221891) ≠ 0 := by decide
theorem hpExp221891 : ¬ 221891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221909 : Nat.Prime 221909 := by norm_num
theorem hc1221909 : (K28Cubic.c1 : ZMod 221909) ≠ 0 := by decide
theorem hpExp221909 : ¬ 221909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221941 : Nat.Prime 221941 := by norm_num
theorem hc1221941 : (K28Cubic.c1 : ZMod 221941) ≠ 0 := by decide
theorem hpExp221941 : ¬ 221941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221951 : Nat.Prime 221951 := by norm_num
theorem hc1221951 : (K28Cubic.c1 : ZMod 221951) ≠ 0 := by decide
theorem hpExp221951 : ¬ 221951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221953 : Nat.Prime 221953 := by norm_num
theorem hc1221953 : (K28Cubic.c1 : ZMod 221953) ≠ 0 := by decide
theorem hpExp221953 : ¬ 221953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp221987 : Nat.Prime 221987 := by norm_num
theorem hc1221987 : (K28Cubic.c1 : ZMod 221987) ≠ 0 := by decide
theorem hpExp221987 : ¬ 221987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 221987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222007 : Nat.Prime 222007 := by norm_num
theorem hc1222007 : (K28Cubic.c1 : ZMod 222007) ≠ 0 := by decide
theorem hpExp222007 : ¬ 222007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222023 : Nat.Prime 222023 := by norm_num
theorem hc1222023 : (K28Cubic.c1 : ZMod 222023) ≠ 0 := by decide
theorem hpExp222023 : ¬ 222023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222029 : Nat.Prime 222029 := by norm_num
theorem hc1222029 : (K28Cubic.c1 : ZMod 222029) ≠ 0 := by decide
theorem hpExp222029 : ¬ 222029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222059 : Nat.Prime 222059 := by norm_num
theorem hc1222059 : (K28Cubic.c1 : ZMod 222059) ≠ 0 := by decide
theorem hpExp222059 : ¬ 222059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222067 : Nat.Prime 222067 := by norm_num
theorem hc1222067 : (K28Cubic.c1 : ZMod 222067) ≠ 0 := by decide
theorem hpExp222067 : ¬ 222067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222109 : Nat.Prime 222109 := by norm_num
theorem hc1222109 : (K28Cubic.c1 : ZMod 222109) ≠ 0 := by decide
theorem hpExp222109 : ¬ 222109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222113 : Nat.Prime 222113 := by norm_num
theorem hc1222113 : (K28Cubic.c1 : ZMod 222113) ≠ 0 := by decide
theorem hpExp222113 : ¬ 222113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222127 : Nat.Prime 222127 := by norm_num
theorem hc1222127 : (K28Cubic.c1 : ZMod 222127) ≠ 0 := by decide
theorem hpExp222127 : ¬ 222127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222149 : Nat.Prime 222149 := by norm_num
theorem hc1222149 : (K28Cubic.c1 : ZMod 222149) ≠ 0 := by decide
theorem hpExp222149 : ¬ 222149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222151 : Nat.Prime 222151 := by norm_num
theorem hc1222151 : (K28Cubic.c1 : ZMod 222151) ≠ 0 := by decide
theorem hpExp222151 : ¬ 222151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222161 : Nat.Prime 222161 := by norm_num
theorem hc1222161 : (K28Cubic.c1 : ZMod 222161) ≠ 0 := by decide
theorem hpExp222161 : ¬ 222161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222163 : Nat.Prime 222163 := by norm_num
theorem hc1222163 : (K28Cubic.c1 : ZMod 222163) ≠ 0 := by decide
theorem hpExp222163 : ¬ 222163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222193 : Nat.Prime 222193 := by norm_num
theorem hc1222193 : (K28Cubic.c1 : ZMod 222193) ≠ 0 := by decide
theorem hpExp222193 : ¬ 222193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222197 : Nat.Prime 222197 := by norm_num
theorem hc1222197 : (K28Cubic.c1 : ZMod 222197) ≠ 0 := by decide
theorem hpExp222197 : ¬ 222197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222199 : Nat.Prime 222199 := by norm_num
theorem hc1222199 : (K28Cubic.c1 : ZMod 222199) ≠ 0 := by decide
theorem hpExp222199 : ¬ 222199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222247 : Nat.Prime 222247 := by norm_num
theorem hc1222247 : (K28Cubic.c1 : ZMod 222247) ≠ 0 := by decide
theorem hpExp222247 : ¬ 222247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222269 : Nat.Prime 222269 := by norm_num
theorem hc1222269 : (K28Cubic.c1 : ZMod 222269) ≠ 0 := by decide
theorem hpExp222269 : ¬ 222269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222289 : Nat.Prime 222289 := by norm_num
theorem hc1222289 : (K28Cubic.c1 : ZMod 222289) ≠ 0 := by decide
theorem hpExp222289 : ¬ 222289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222311 : Nat.Prime 222311 := by norm_num
theorem hc1222311 : (K28Cubic.c1 : ZMod 222311) ≠ 0 := by decide
theorem hpExp222311 : ¬ 222311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222317 : Nat.Prime 222317 := by norm_num
theorem hc1222317 : (K28Cubic.c1 : ZMod 222317) ≠ 0 := by decide
theorem hpExp222317 : ¬ 222317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222337 : Nat.Prime 222337 := by norm_num
theorem hc1222337 : (K28Cubic.c1 : ZMod 222337) ≠ 0 := by decide
theorem hpExp222337 : ¬ 222337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222347 : Nat.Prime 222347 := by norm_num
theorem hc1222347 : (K28Cubic.c1 : ZMod 222347) ≠ 0 := by decide
theorem hpExp222347 : ¬ 222347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222349 : Nat.Prime 222349 := by norm_num
theorem hc1222349 : (K28Cubic.c1 : ZMod 222349) ≠ 0 := by decide
theorem hpExp222349 : ¬ 222349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222361 : Nat.Prime 222361 := by norm_num
theorem hc1222361 : (K28Cubic.c1 : ZMod 222361) ≠ 0 := by decide
theorem hpExp222361 : ¬ 222361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222367 : Nat.Prime 222367 := by norm_num
theorem hc1222367 : (K28Cubic.c1 : ZMod 222367) ≠ 0 := by decide
theorem hpExp222367 : ¬ 222367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222379 : Nat.Prime 222379 := by norm_num
theorem hc1222379 : (K28Cubic.c1 : ZMod 222379) ≠ 0 := by decide
theorem hpExp222379 : ¬ 222379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222389 : Nat.Prime 222389 := by norm_num
theorem hc1222389 : (K28Cubic.c1 : ZMod 222389) ≠ 0 := by decide
theorem hpExp222389 : ¬ 222389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222403 : Nat.Prime 222403 := by norm_num
theorem hc1222403 : (K28Cubic.c1 : ZMod 222403) ≠ 0 := by decide
theorem hpExp222403 : ¬ 222403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222437 : Nat.Prime 222437 := by norm_num
theorem hc1222437 : (K28Cubic.c1 : ZMod 222437) ≠ 0 := by decide
theorem hpExp222437 : ¬ 222437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222461 : Nat.Prime 222461 := by norm_num
theorem hc1222461 : (K28Cubic.c1 : ZMod 222461) ≠ 0 := by decide
theorem hpExp222461 : ¬ 222461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222493 : Nat.Prime 222493 := by norm_num
theorem hc1222493 : (K28Cubic.c1 : ZMod 222493) ≠ 0 := by decide
theorem hpExp222493 : ¬ 222493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222499 : Nat.Prime 222499 := by norm_num
theorem hc1222499 : (K28Cubic.c1 : ZMod 222499) ≠ 0 := by decide
theorem hpExp222499 : ¬ 222499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222527 : Nat.Prime 222527 := by norm_num
theorem hc1222527 : (K28Cubic.c1 : ZMod 222527) ≠ 0 := by decide
theorem hpExp222527 : ¬ 222527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222553 : Nat.Prime 222553 := by norm_num
theorem hc1222553 : (K28Cubic.c1 : ZMod 222553) ≠ 0 := by decide
theorem hpExp222553 : ¬ 222553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222557 : Nat.Prime 222557 := by norm_num
theorem hc1222557 : (K28Cubic.c1 : ZMod 222557) ≠ 0 := by decide
theorem hpExp222557 : ¬ 222557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222587 : Nat.Prime 222587 := by norm_num
theorem hc1222587 : (K28Cubic.c1 : ZMod 222587) ≠ 0 := by decide
theorem hpExp222587 : ¬ 222587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222601 : Nat.Prime 222601 := by norm_num
theorem hc1222601 : (K28Cubic.c1 : ZMod 222601) ≠ 0 := by decide
theorem hpExp222601 : ¬ 222601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222613 : Nat.Prime 222613 := by norm_num
theorem hc1222613 : (K28Cubic.c1 : ZMod 222613) ≠ 0 := by decide
theorem hpExp222613 : ¬ 222613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222619 : Nat.Prime 222619 := by norm_num
theorem hc1222619 : (K28Cubic.c1 : ZMod 222619) ≠ 0 := by decide
theorem hpExp222619 : ¬ 222619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222643 : Nat.Prime 222643 := by norm_num
theorem hc1222643 : (K28Cubic.c1 : ZMod 222643) ≠ 0 := by decide
theorem hpExp222643 : ¬ 222643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222647 : Nat.Prime 222647 := by norm_num
theorem hc1222647 : (K28Cubic.c1 : ZMod 222647) ≠ 0 := by decide
theorem hpExp222647 : ¬ 222647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222659 : Nat.Prime 222659 := by norm_num
theorem hc1222659 : (K28Cubic.c1 : ZMod 222659) ≠ 0 := by decide
theorem hpExp222659 : ¬ 222659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222679 : Nat.Prime 222679 := by norm_num
theorem hc1222679 : (K28Cubic.c1 : ZMod 222679) ≠ 0 := by decide
theorem hpExp222679 : ¬ 222679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222707 : Nat.Prime 222707 := by norm_num
theorem hc1222707 : (K28Cubic.c1 : ZMod 222707) ≠ 0 := by decide
theorem hpExp222707 : ¬ 222707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222713 : Nat.Prime 222713 := by norm_num
theorem hc1222713 : (K28Cubic.c1 : ZMod 222713) ≠ 0 := by decide
theorem hpExp222713 : ¬ 222713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222731 : Nat.Prime 222731 := by norm_num
theorem hc1222731 : (K28Cubic.c1 : ZMod 222731) ≠ 0 := by decide
theorem hpExp222731 : ¬ 222731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222787 : Nat.Prime 222787 := by norm_num
theorem hc1222787 : (K28Cubic.c1 : ZMod 222787) ≠ 0 := by decide
theorem hpExp222787 : ¬ 222787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222793 : Nat.Prime 222793 := by norm_num
theorem hc1222793 : (K28Cubic.c1 : ZMod 222793) ≠ 0 := by decide
theorem hpExp222793 : ¬ 222793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222799 : Nat.Prime 222799 := by norm_num
theorem hc1222799 : (K28Cubic.c1 : ZMod 222799) ≠ 0 := by decide
theorem hpExp222799 : ¬ 222799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222823 : Nat.Prime 222823 := by norm_num
theorem hc1222823 : (K28Cubic.c1 : ZMod 222823) ≠ 0 := by decide
theorem hpExp222823 : ¬ 222823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222839 : Nat.Prime 222839 := by norm_num
theorem hc1222839 : (K28Cubic.c1 : ZMod 222839) ≠ 0 := by decide
theorem hpExp222839 : ¬ 222839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222857 : Nat.Prime 222857 := by norm_num
theorem hc1222857 : (K28Cubic.c1 : ZMod 222857) ≠ 0 := by decide
theorem hpExp222857 : ¬ 222857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222863 : Nat.Prime 222863 := by norm_num
theorem hc1222863 : (K28Cubic.c1 : ZMod 222863) ≠ 0 := by decide
theorem hpExp222863 : ¬ 222863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222877 : Nat.Prime 222877 := by norm_num
theorem hc1222877 : (K28Cubic.c1 : ZMod 222877) ≠ 0 := by decide
theorem hpExp222877 : ¬ 222877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222913 : Nat.Prime 222913 := by norm_num
theorem hc1222913 : (K28Cubic.c1 : ZMod 222913) ≠ 0 := by decide
theorem hpExp222913 : ¬ 222913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222919 : Nat.Prime 222919 := by norm_num
theorem hc1222919 : (K28Cubic.c1 : ZMod 222919) ≠ 0 := by decide
theorem hpExp222919 : ¬ 222919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222941 : Nat.Prime 222941 := by norm_num
theorem hc1222941 : (K28Cubic.c1 : ZMod 222941) ≠ 0 := by decide
theorem hpExp222941 : ¬ 222941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222947 : Nat.Prime 222947 := by norm_num
theorem hc1222947 : (K28Cubic.c1 : ZMod 222947) ≠ 0 := by decide
theorem hpExp222947 : ¬ 222947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222953 : Nat.Prime 222953 := by norm_num
theorem hc1222953 : (K28Cubic.c1 : ZMod 222953) ≠ 0 := by decide
theorem hpExp222953 : ¬ 222953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222967 : Nat.Prime 222967 := by norm_num
theorem hc1222967 : (K28Cubic.c1 : ZMod 222967) ≠ 0 := by decide
theorem hpExp222967 : ¬ 222967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222977 : Nat.Prime 222977 := by norm_num
theorem hc1222977 : (K28Cubic.c1 : ZMod 222977) ≠ 0 := by decide
theorem hpExp222977 : ¬ 222977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222979 : Nat.Prime 222979 := by norm_num
theorem hc1222979 : (K28Cubic.c1 : ZMod 222979) ≠ 0 := by decide
theorem hpExp222979 : ¬ 222979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp222991 : Nat.Prime 222991 := by norm_num
theorem hc1222991 : (K28Cubic.c1 : ZMod 222991) ≠ 0 := by decide
theorem hpExp222991 : ¬ 222991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 222991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223007 : Nat.Prime 223007 := by norm_num
theorem hc1223007 : (K28Cubic.c1 : ZMod 223007) ≠ 0 := by decide
theorem hpExp223007 : ¬ 223007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223009 : Nat.Prime 223009 := by norm_num
theorem hc1223009 : (K28Cubic.c1 : ZMod 223009) ≠ 0 := by decide
theorem hpExp223009 : ¬ 223009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223037 : Nat.Prime 223037 := by norm_num
theorem hc1223037 : (K28Cubic.c1 : ZMod 223037) ≠ 0 := by decide
theorem hpExp223037 : ¬ 223037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223061 : Nat.Prime 223061 := by norm_num
theorem hc1223061 : (K28Cubic.c1 : ZMod 223061) ≠ 0 := by decide
theorem hpExp223061 : ¬ 223061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223063 : Nat.Prime 223063 := by norm_num
theorem hc1223063 : (K28Cubic.c1 : ZMod 223063) ≠ 0 := by decide
theorem hpExp223063 : ¬ 223063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223087 : Nat.Prime 223087 := by norm_num
theorem hc1223087 : (K28Cubic.c1 : ZMod 223087) ≠ 0 := by decide
theorem hpExp223087 : ¬ 223087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223151 : Nat.Prime 223151 := by norm_num
theorem hc1223151 : (K28Cubic.c1 : ZMod 223151) ≠ 0 := by decide
theorem hpExp223151 : ¬ 223151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223211 : Nat.Prime 223211 := by norm_num
theorem hc1223211 : (K28Cubic.c1 : ZMod 223211) ≠ 0 := by decide
theorem hpExp223211 : ¬ 223211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223217 : Nat.Prime 223217 := by norm_num
theorem hc1223217 : (K28Cubic.c1 : ZMod 223217) ≠ 0 := by decide
theorem hpExp223217 : ¬ 223217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223229 : Nat.Prime 223229 := by norm_num
theorem hc1223229 : (K28Cubic.c1 : ZMod 223229) ≠ 0 := by decide
theorem hpExp223229 : ¬ 223229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223243 : Nat.Prime 223243 := by norm_num
theorem hc1223243 : (K28Cubic.c1 : ZMod 223243) ≠ 0 := by decide
theorem hpExp223243 : ¬ 223243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223253 : Nat.Prime 223253 := by norm_num
theorem hc1223253 : (K28Cubic.c1 : ZMod 223253) ≠ 0 := by decide
theorem hpExp223253 : ¬ 223253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223259 : Nat.Prime 223259 := by norm_num
theorem hc1223259 : (K28Cubic.c1 : ZMod 223259) ≠ 0 := by decide
theorem hpExp223259 : ¬ 223259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223273 : Nat.Prime 223273 := by norm_num
theorem hc1223273 : (K28Cubic.c1 : ZMod 223273) ≠ 0 := by decide
theorem hpExp223273 : ¬ 223273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223283 : Nat.Prime 223283 := by norm_num
theorem hc1223283 : (K28Cubic.c1 : ZMod 223283) ≠ 0 := by decide
theorem hpExp223283 : ¬ 223283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223291 : Nat.Prime 223291 := by norm_num
theorem hc1223291 : (K28Cubic.c1 : ZMod 223291) ≠ 0 := by decide
theorem hpExp223291 : ¬ 223291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223303 : Nat.Prime 223303 := by norm_num
theorem hc1223303 : (K28Cubic.c1 : ZMod 223303) ≠ 0 := by decide
theorem hpExp223303 : ¬ 223303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223313 : Nat.Prime 223313 := by norm_num
theorem hc1223313 : (K28Cubic.c1 : ZMod 223313) ≠ 0 := by decide
theorem hpExp223313 : ¬ 223313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223339 : Nat.Prime 223339 := by norm_num
theorem hc1223339 : (K28Cubic.c1 : ZMod 223339) ≠ 0 := by decide
theorem hpExp223339 : ¬ 223339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223361 : Nat.Prime 223361 := by norm_num
theorem hc1223361 : (K28Cubic.c1 : ZMod 223361) ≠ 0 := by decide
theorem hpExp223361 : ¬ 223361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223367 : Nat.Prime 223367 := by norm_num
theorem hc1223367 : (K28Cubic.c1 : ZMod 223367) ≠ 0 := by decide
theorem hpExp223367 : ¬ 223367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223403 : Nat.Prime 223403 := by norm_num
theorem hc1223403 : (K28Cubic.c1 : ZMod 223403) ≠ 0 := by decide
theorem hpExp223403 : ¬ 223403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223423 : Nat.Prime 223423 := by norm_num
theorem hc1223423 : (K28Cubic.c1 : ZMod 223423) ≠ 0 := by decide
theorem hpExp223423 : ¬ 223423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223439 : Nat.Prime 223439 := by norm_num
theorem hc1223439 : (K28Cubic.c1 : ZMod 223439) ≠ 0 := by decide
theorem hpExp223439 : ¬ 223439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223441 : Nat.Prime 223441 := by norm_num
theorem hc1223441 : (K28Cubic.c1 : ZMod 223441) ≠ 0 := by decide
theorem hpExp223441 : ¬ 223441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223463 : Nat.Prime 223463 := by norm_num
theorem hc1223463 : (K28Cubic.c1 : ZMod 223463) ≠ 0 := by decide
theorem hpExp223463 : ¬ 223463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223493 : Nat.Prime 223493 := by norm_num
theorem hc1223493 : (K28Cubic.c1 : ZMod 223493) ≠ 0 := by decide
theorem hpExp223493 : ¬ 223493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223543 : Nat.Prime 223543 := by norm_num
theorem hc1223543 : (K28Cubic.c1 : ZMod 223543) ≠ 0 := by decide
theorem hpExp223543 : ¬ 223543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223549 : Nat.Prime 223549 := by norm_num
theorem hc1223549 : (K28Cubic.c1 : ZMod 223549) ≠ 0 := by decide
theorem hpExp223549 : ¬ 223549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223589 : Nat.Prime 223589 := by norm_num
theorem hc1223589 : (K28Cubic.c1 : ZMod 223589) ≠ 0 := by decide
theorem hpExp223589 : ¬ 223589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223633 : Nat.Prime 223633 := by norm_num
theorem hc1223633 : (K28Cubic.c1 : ZMod 223633) ≠ 0 := by decide
theorem hpExp223633 : ¬ 223633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223637 : Nat.Prime 223637 := by norm_num
theorem hc1223637 : (K28Cubic.c1 : ZMod 223637) ≠ 0 := by decide
theorem hpExp223637 : ¬ 223637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223667 : Nat.Prime 223667 := by norm_num
theorem hc1223667 : (K28Cubic.c1 : ZMod 223667) ≠ 0 := by decide
theorem hpExp223667 : ¬ 223667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223679 : Nat.Prime 223679 := by norm_num
theorem hc1223679 : (K28Cubic.c1 : ZMod 223679) ≠ 0 := by decide
theorem hpExp223679 : ¬ 223679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223697 : Nat.Prime 223697 := by norm_num
theorem hc1223697 : (K28Cubic.c1 : ZMod 223697) ≠ 0 := by decide
theorem hpExp223697 : ¬ 223697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223747 : Nat.Prime 223747 := by norm_num
theorem hc1223747 : (K28Cubic.c1 : ZMod 223747) ≠ 0 := by decide
theorem hpExp223747 : ¬ 223747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223753 : Nat.Prime 223753 := by norm_num
theorem hc1223753 : (K28Cubic.c1 : ZMod 223753) ≠ 0 := by decide
theorem hpExp223753 : ¬ 223753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223759 : Nat.Prime 223759 := by norm_num
theorem hc1223759 : (K28Cubic.c1 : ZMod 223759) ≠ 0 := by decide
theorem hpExp223759 : ¬ 223759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223781 : Nat.Prime 223781 := by norm_num
theorem hc1223781 : (K28Cubic.c1 : ZMod 223781) ≠ 0 := by decide
theorem hpExp223781 : ¬ 223781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223823 : Nat.Prime 223823 := by norm_num
theorem hc1223823 : (K28Cubic.c1 : ZMod 223823) ≠ 0 := by decide
theorem hpExp223823 : ¬ 223823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223829 : Nat.Prime 223829 := by norm_num
theorem hc1223829 : (K28Cubic.c1 : ZMod 223829) ≠ 0 := by decide
theorem hpExp223829 : ¬ 223829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223849 : Nat.Prime 223849 := by norm_num
theorem hc1223849 : (K28Cubic.c1 : ZMod 223849) ≠ 0 := by decide
theorem hpExp223849 : ¬ 223849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223903 : Nat.Prime 223903 := by norm_num
theorem hc1223903 : (K28Cubic.c1 : ZMod 223903) ≠ 0 := by decide
theorem hpExp223903 : ¬ 223903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223919 : Nat.Prime 223919 := by norm_num
theorem hc1223919 : (K28Cubic.c1 : ZMod 223919) ≠ 0 := by decide
theorem hpExp223919 : ¬ 223919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223939 : Nat.Prime 223939 := by norm_num
theorem hc1223939 : (K28Cubic.c1 : ZMod 223939) ≠ 0 := by decide
theorem hpExp223939 : ¬ 223939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223963 : Nat.Prime 223963 := by norm_num
theorem hc1223963 : (K28Cubic.c1 : ZMod 223963) ≠ 0 := by decide
theorem hpExp223963 : ¬ 223963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp223969 : Nat.Prime 223969 := by norm_num
theorem hc1223969 : (K28Cubic.c1 : ZMod 223969) ≠ 0 := by decide
theorem hpExp223969 : ¬ 223969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 223969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224011 : Nat.Prime 224011 := by norm_num
theorem hc1224011 : (K28Cubic.c1 : ZMod 224011) ≠ 0 := by decide
theorem hpExp224011 : ¬ 224011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224027 : Nat.Prime 224027 := by norm_num
theorem hc1224027 : (K28Cubic.c1 : ZMod 224027) ≠ 0 := by decide
theorem hpExp224027 : ¬ 224027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224047 : Nat.Prime 224047 := by norm_num
theorem hc1224047 : (K28Cubic.c1 : ZMod 224047) ≠ 0 := by decide
theorem hpExp224047 : ¬ 224047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224069 : Nat.Prime 224069 := by norm_num
theorem hc1224069 : (K28Cubic.c1 : ZMod 224069) ≠ 0 := by decide
theorem hpExp224069 : ¬ 224069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224101 : Nat.Prime 224101 := by norm_num
theorem hc1224101 : (K28Cubic.c1 : ZMod 224101) ≠ 0 := by decide
theorem hpExp224101 : ¬ 224101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224113 : Nat.Prime 224113 := by norm_num
theorem hc1224113 : (K28Cubic.c1 : ZMod 224113) ≠ 0 := by decide
theorem hpExp224113 : ¬ 224113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224129 : Nat.Prime 224129 := by norm_num
theorem hc1224129 : (K28Cubic.c1 : ZMod 224129) ≠ 0 := by decide
theorem hpExp224129 : ¬ 224129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224149 : Nat.Prime 224149 := by norm_num
theorem hc1224149 : (K28Cubic.c1 : ZMod 224149) ≠ 0 := by decide
theorem hpExp224149 : ¬ 224149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224153 : Nat.Prime 224153 := by norm_num
theorem hc1224153 : (K28Cubic.c1 : ZMod 224153) ≠ 0 := by decide
theorem hpExp224153 : ¬ 224153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224177 : Nat.Prime 224177 := by norm_num
theorem hc1224177 : (K28Cubic.c1 : ZMod 224177) ≠ 0 := by decide
theorem hpExp224177 : ¬ 224177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224209 : Nat.Prime 224209 := by norm_num
theorem hc1224209 : (K28Cubic.c1 : ZMod 224209) ≠ 0 := by decide
theorem hpExp224209 : ¬ 224209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224221 : Nat.Prime 224221 := by norm_num
theorem hc1224221 : (K28Cubic.c1 : ZMod 224221) ≠ 0 := by decide
theorem hpExp224221 : ¬ 224221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224233 : Nat.Prime 224233 := by norm_num
theorem hc1224233 : (K28Cubic.c1 : ZMod 224233) ≠ 0 := by decide
theorem hpExp224233 : ¬ 224233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224239 : Nat.Prime 224239 := by norm_num
theorem hc1224239 : (K28Cubic.c1 : ZMod 224239) ≠ 0 := by decide
theorem hpExp224239 : ¬ 224239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224251 : Nat.Prime 224251 := by norm_num
theorem hc1224251 : (K28Cubic.c1 : ZMod 224251) ≠ 0 := by decide
theorem hpExp224251 : ¬ 224251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224261 : Nat.Prime 224261 := by norm_num
theorem hc1224261 : (K28Cubic.c1 : ZMod 224261) ≠ 0 := by decide
theorem hpExp224261 : ¬ 224261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224267 : Nat.Prime 224267 := by norm_num
theorem hc1224267 : (K28Cubic.c1 : ZMod 224267) ≠ 0 := by decide
theorem hpExp224267 : ¬ 224267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224291 : Nat.Prime 224291 := by norm_num
theorem hc1224291 : (K28Cubic.c1 : ZMod 224291) ≠ 0 := by decide
theorem hpExp224291 : ¬ 224291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224299 : Nat.Prime 224299 := by norm_num
theorem hc1224299 : (K28Cubic.c1 : ZMod 224299) ≠ 0 := by decide
theorem hpExp224299 : ¬ 224299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224303 : Nat.Prime 224303 := by norm_num
theorem hc1224303 : (K28Cubic.c1 : ZMod 224303) ≠ 0 := by decide
theorem hpExp224303 : ¬ 224303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224309 : Nat.Prime 224309 := by norm_num
theorem hc1224309 : (K28Cubic.c1 : ZMod 224309) ≠ 0 := by decide
theorem hpExp224309 : ¬ 224309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224317 : Nat.Prime 224317 := by norm_num
theorem hc1224317 : (K28Cubic.c1 : ZMod 224317) ≠ 0 := by decide
theorem hpExp224317 : ¬ 224317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224327 : Nat.Prime 224327 := by norm_num
theorem hc1224327 : (K28Cubic.c1 : ZMod 224327) ≠ 0 := by decide
theorem hpExp224327 : ¬ 224327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp224359 : Nat.Prime 224359 := by norm_num
theorem hc1224359 : (K28Cubic.c1 : ZMod 224359) ≠ 0 := by decide
theorem hpExp224359 : ¬ 224359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 224359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block19712

/-- Raw-root certificates 19712 through 19967; original columns are stored explicitly. -/
def cert19712 : Fin 256 → RootCert := ![
  { original := ⟨19729, by norm_num⟩, p := 221317, hp := Block19712.hp221317, r := 21224, t := 101892, hrt := by decide, hc1 := Block19712.hc1221317, hpExp := Block19712.hpExp221317, ht := by decide },
  { original := ⟨19730, by norm_num⟩, p := 221317, hp := Block19712.hp221317, r := 68011, t := 142524, hrt := by decide, hc1 := Block19712.hc1221317, hpExp := Block19712.hpExp221317, ht := by decide },
  { original := ⟨19731, by norm_num⟩, p := 221317, hp := Block19712.hp221317, r := 78490, t := 198218, hrt := by decide, hc1 := Block19712.hc1221317, hpExp := Block19712.hpExp221317, ht := by decide },
  { original := ⟨19732, by norm_num⟩, p := 221327, hp := Block19712.hp221327, r := 81374, t := 134805, hrt := by decide, hc1 := Block19712.hc1221327, hpExp := Block19712.hpExp221327, ht := by decide },
  { original := ⟨19733, by norm_num⟩, p := 221399, hp := Block19712.hp221399, r := 129939, t := 119259, hrt := by decide, hc1 := Block19712.hc1221399, hpExp := Block19712.hpExp221399, ht := by decide },
  { original := ⟨19734, by norm_num⟩, p := 221401, hp := Block19712.hp221401, r := 161967, t := 152869, hrt := by decide, hc1 := Block19712.hc1221401, hpExp := Block19712.hpExp221401, ht := by decide },
  { original := ⟨19735, by norm_num⟩, p := 221411, hp := Block19712.hp221411, r := 3575, t := 30908, hrt := by decide, hc1 := Block19712.hc1221411, hpExp := Block19712.hpExp221411, ht := by decide },
  { original := ⟨19736, by norm_num⟩, p := 221413, hp := Block19712.hp221413, r := 93733, t := 16557, hrt := by decide, hc1 := Block19712.hc1221413, hpExp := Block19712.hpExp221413, ht := by decide },
  { original := ⟨19737, by norm_num⟩, p := 221447, hp := Block19712.hp221447, r := 101536, t := 141873, hrt := by decide, hc1 := Block19712.hc1221447, hpExp := Block19712.hpExp221447, ht := by decide },
  { original := ⟨19738, by norm_num⟩, p := 221461, hp := Block19712.hp221461, r := 140140, t := 35890, hrt := by decide, hc1 := Block19712.hc1221461, hpExp := Block19712.hpExp221461, ht := by decide },
  { original := ⟨19739, by norm_num⟩, p := 221477, hp := Block19712.hp221477, r := 32546, t := 6324, hrt := by decide, hc1 := Block19712.hc1221477, hpExp := Block19712.hpExp221477, ht := by decide },
  { original := ⟨19740, by norm_num⟩, p := 221537, hp := Block19712.hp221537, r := 56020, t := 35014, hrt := by decide, hc1 := Block19712.hc1221537, hpExp := Block19712.hpExp221537, ht := by decide },
  { original := ⟨19741, by norm_num⟩, p := 221537, hp := Block19712.hp221537, r := 137153, t := 128561, hrt := by decide, hc1 := Block19712.hc1221537, hpExp := Block19712.hpExp221537, ht := by decide },
  { original := ⟨19742, by norm_num⟩, p := 221537, hp := Block19712.hp221537, r := 163972, t := 57962, hrt := by decide, hc1 := Block19712.hc1221537, hpExp := Block19712.hpExp221537, ht := by decide },
  { original := ⟨19743, by norm_num⟩, p := 221539, hp := Block19712.hp221539, r := 218470, t := 11228, hrt := by decide, hc1 := Block19712.hc1221539, hpExp := Block19712.hpExp221539, ht := by decide },
  { original := ⟨19744, by norm_num⟩, p := 221581, hp := Block19712.hp221581, r := 1439, t := 27769, hrt := by decide, hc1 := Block19712.hc1221581, hpExp := Block19712.hpExp221581, ht := by decide },
  { original := ⟨19745, by norm_num⟩, p := 221581, hp := Block19712.hp221581, r := 58716, t := 62638, hrt := by decide, hc1 := Block19712.hc1221581, hpExp := Block19712.hpExp221581, ht := by decide },
  { original := ⟨19746, by norm_num⟩, p := 221581, hp := Block19712.hp221581, r := 186121, t := 131174, hrt := by decide, hc1 := Block19712.hc1221581, hpExp := Block19712.hpExp221581, ht := by decide },
  { original := ⟨19747, by norm_num⟩, p := 221623, hp := Block19712.hp221623, r := 7413, t := 200798, hrt := by decide, hc1 := Block19712.hc1221623, hpExp := Block19712.hpExp221623, ht := by decide },
  { original := ⟨19748, by norm_num⟩, p := 221623, hp := Block19712.hp221623, r := 178113, t := 77374, hrt := by decide, hc1 := Block19712.hc1221623, hpExp := Block19712.hpExp221623, ht := by decide },
  { original := ⟨19749, by norm_num⟩, p := 221623, hp := Block19712.hp221623, r := 213715, t := 165074, hrt := by decide, hc1 := Block19712.hc1221623, hpExp := Block19712.hpExp221623, ht := by decide },
  { original := ⟨19750, by norm_num⟩, p := 221657, hp := Block19712.hp221657, r := 153097, t := 202653, hrt := by decide, hc1 := Block19712.hc1221657, hpExp := Block19712.hpExp221657, ht := by decide },
  { original := ⟨19751, by norm_num⟩, p := 221659, hp := Block19712.hp221659, r := 135609, t := 44048, hrt := by decide, hc1 := Block19712.hc1221659, hpExp := Block19712.hpExp221659, ht := by decide },
  { original := ⟨19752, by norm_num⟩, p := 221671, hp := Block19712.hp221671, r := 56329, t := 138330, hrt := by decide, hc1 := Block19712.hc1221671, hpExp := Block19712.hpExp221671, ht := by decide },
  { original := ⟨19753, by norm_num⟩, p := 221707, hp := Block19712.hp221707, r := 87034, t := 183243, hrt := by decide, hc1 := Block19712.hc1221707, hpExp := Block19712.hpExp221707, ht := by decide },
  { original := ⟨19754, by norm_num⟩, p := 221713, hp := Block19712.hp221713, r := 170466, t := 25884, hrt := by decide, hc1 := Block19712.hc1221713, hpExp := Block19712.hpExp221713, ht := by decide },
  { original := ⟨19755, by norm_num⟩, p := 221719, hp := Block19712.hp221719, r := 96786, t := 171478, hrt := by decide, hc1 := Block19712.hc1221719, hpExp := Block19712.hpExp221719, ht := by decide },
  { original := ⟨19756, by norm_num⟩, p := 221723, hp := Block19712.hp221723, r := 32719, t := 139125, hrt := by decide, hc1 := Block19712.hc1221723, hpExp := Block19712.hpExp221723, ht := by decide },
  { original := ⟨19757, by norm_num⟩, p := 221723, hp := Block19712.hp221723, r := 165583, t := 23083, hrt := by decide, hc1 := Block19712.hc1221723, hpExp := Block19712.hpExp221723, ht := by decide },
  { original := ⟨19758, by norm_num⟩, p := 221723, hp := Block19712.hp221723, r := 200302, t := 59515, hrt := by decide, hc1 := Block19712.hc1221723, hpExp := Block19712.hpExp221723, ht := by decide },
  { original := ⟨19759, by norm_num⟩, p := 221737, hp := Block19712.hp221737, r := 209247, t := 190287, hrt := by decide, hc1 := Block19712.hc1221737, hpExp := Block19712.hpExp221737, ht := by decide },
  { original := ⟨19760, by norm_num⟩, p := 221773, hp := Block19712.hp221773, r := 160646, t := 51814, hrt := by decide, hc1 := Block19712.hc1221773, hpExp := Block19712.hpExp221773, ht := by decide },
  { original := ⟨19761, by norm_num⟩, p := 221797, hp := Block19712.hp221797, r := 160386, t := 36306, hrt := by decide, hc1 := Block19712.hc1221797, hpExp := Block19712.hpExp221797, ht := by decide },
  { original := ⟨19762, by norm_num⟩, p := 221807, hp := Block19712.hp221807, r := 53610, t := 118363, hrt := by decide, hc1 := Block19712.hc1221807, hpExp := Block19712.hpExp221807, ht := by decide },
  { original := ⟨19763, by norm_num⟩, p := 221807, hp := Block19712.hp221807, r := 81217, t := 42494, hrt := by decide, hc1 := Block19712.hc1221807, hpExp := Block19712.hpExp221807, ht := by decide },
  { original := ⟨19764, by norm_num⟩, p := 221807, hp := Block19712.hp221807, r := 214174, t := 60950, hrt := by decide, hc1 := Block19712.hc1221807, hpExp := Block19712.hpExp221807, ht := by decide },
  { original := ⟨19765, by norm_num⟩, p := 221831, hp := Block19712.hp221831, r := 152277, t := 104324, hrt := by decide, hc1 := Block19712.hc1221831, hpExp := Block19712.hpExp221831, ht := by decide },
  { original := ⟨19766, by norm_num⟩, p := 221849, hp := Block19712.hp221849, r := 142387, t := 163261, hrt := by decide, hc1 := Block19712.hc1221849, hpExp := Block19712.hpExp221849, ht := by decide },
  { original := ⟨19767, by norm_num⟩, p := 221891, hp := Block19712.hp221891, r := 187431, t := 48195, hrt := by decide, hc1 := Block19712.hc1221891, hpExp := Block19712.hpExp221891, ht := by decide },
  { original := ⟨19768, by norm_num⟩, p := 221909, hp := Block19712.hp221909, r := 214581, t := 213704, hrt := by decide, hc1 := Block19712.hc1221909, hpExp := Block19712.hpExp221909, ht := by decide },
  { original := ⟨19769, by norm_num⟩, p := 221941, hp := Block19712.hp221941, r := 44391, t := 85818, hrt := by decide, hc1 := Block19712.hc1221941, hpExp := Block19712.hpExp221941, ht := by decide },
  { original := ⟨19770, by norm_num⟩, p := 221951, hp := Block19712.hp221951, r := 108054, t := 66548, hrt := by decide, hc1 := Block19712.hc1221951, hpExp := Block19712.hpExp221951, ht := by decide },
  { original := ⟨19771, by norm_num⟩, p := 221953, hp := Block19712.hp221953, r := 159656, t := 188872, hrt := by decide, hc1 := Block19712.hc1221953, hpExp := Block19712.hpExp221953, ht := by decide },
  { original := ⟨19772, by norm_num⟩, p := 221987, hp := Block19712.hp221987, r := 188916, t := 191636, hrt := by decide, hc1 := Block19712.hc1221987, hpExp := Block19712.hpExp221987, ht := by decide },
  { original := ⟨19773, by norm_num⟩, p := 222007, hp := Block19712.hp222007, r := 193020, t := 60599, hrt := by decide, hc1 := Block19712.hc1222007, hpExp := Block19712.hpExp222007, ht := by decide },
  { original := ⟨19774, by norm_num⟩, p := 222023, hp := Block19712.hp222023, r := 201564, t := 94730, hrt := by decide, hc1 := Block19712.hc1222023, hpExp := Block19712.hpExp222023, ht := by decide },
  { original := ⟨19775, by norm_num⟩, p := 222029, hp := Block19712.hp222029, r := 39985, t := 198140, hrt := by decide, hc1 := Block19712.hc1222029, hpExp := Block19712.hpExp222029, ht := by decide },
  { original := ⟨19776, by norm_num⟩, p := 222059, hp := Block19712.hp222059, r := 38059, t := 196090, hrt := by decide, hc1 := Block19712.hc1222059, hpExp := Block19712.hpExp222059, ht := by decide },
  { original := ⟨19777, by norm_num⟩, p := 222059, hp := Block19712.hp222059, r := 70673, t := 22962, hrt := by decide, hc1 := Block19712.hc1222059, hpExp := Block19712.hpExp222059, ht := by decide },
  { original := ⟨19778, by norm_num⟩, p := 222059, hp := Block19712.hp222059, r := 142373, t := 3007, hrt := by decide, hc1 := Block19712.hc1222059, hpExp := Block19712.hpExp222059, ht := by decide },
  { original := ⟨19779, by norm_num⟩, p := 222067, hp := Block19712.hp222067, r := 67535, t := 148391, hrt := by decide, hc1 := Block19712.hc1222067, hpExp := Block19712.hpExp222067, ht := by decide },
  { original := ⟨19780, by norm_num⟩, p := 222109, hp := Block19712.hp222109, r := 90518, t := 200783, hrt := by decide, hc1 := Block19712.hc1222109, hpExp := Block19712.hpExp222109, ht := by decide },
  { original := ⟨19781, by norm_num⟩, p := 222109, hp := Block19712.hp222109, r := 148956, t := 154867, hrt := by decide, hc1 := Block19712.hc1222109, hpExp := Block19712.hpExp222109, ht := by decide },
  { original := ⟨19782, by norm_num⟩, p := 222109, hp := Block19712.hp222109, r := 189210, t := 88568, hrt := by decide, hc1 := Block19712.hc1222109, hpExp := Block19712.hpExp222109, ht := by decide },
  { original := ⟨19783, by norm_num⟩, p := 222113, hp := Block19712.hp222113, r := 208549, t := 60114, hrt := by decide, hc1 := Block19712.hc1222113, hpExp := Block19712.hpExp222113, ht := by decide },
  { original := ⟨19784, by norm_num⟩, p := 222127, hp := Block19712.hp222127, r := 50797, t := 124359, hrt := by decide, hc1 := Block19712.hc1222127, hpExp := Block19712.hpExp222127, ht := by decide },
  { original := ⟨19785, by norm_num⟩, p := 222149, hp := Block19712.hp222149, r := 35883, t := 78178, hrt := by decide, hc1 := Block19712.hc1222149, hpExp := Block19712.hpExp222149, ht := by decide },
  { original := ⟨19786, by norm_num⟩, p := 222149, hp := Block19712.hp222149, r := 130516, t := 14720, hrt := by decide, hc1 := Block19712.hc1222149, hpExp := Block19712.hpExp222149, ht := by decide },
  { original := ⟨19787, by norm_num⟩, p := 222149, hp := Block19712.hp222149, r := 153488, t := 129251, hrt := by decide, hc1 := Block19712.hc1222149, hpExp := Block19712.hpExp222149, ht := by decide },
  { original := ⟨19788, by norm_num⟩, p := 222151, hp := Block19712.hp222151, r := 25319, t := 162703, hrt := by decide, hc1 := Block19712.hc1222151, hpExp := Block19712.hpExp222151, ht := by decide },
  { original := ⟨19789, by norm_num⟩, p := 222151, hp := Block19712.hp222151, r := 178455, t := 215246, hrt := by decide, hc1 := Block19712.hc1222151, hpExp := Block19712.hpExp222151, ht := by decide },
  { original := ⟨19790, by norm_num⟩, p := 222151, hp := Block19712.hp222151, r := 198936, t := 66353, hrt := by decide, hc1 := Block19712.hc1222151, hpExp := Block19712.hpExp222151, ht := by decide },
  { original := ⟨19791, by norm_num⟩, p := 222161, hp := Block19712.hp222161, r := 203842, t := 159541, hrt := by decide, hc1 := Block19712.hc1222161, hpExp := Block19712.hpExp222161, ht := by decide },
  { original := ⟨19792, by norm_num⟩, p := 222163, hp := Block19712.hp222163, r := 118327, t := 121692, hrt := by decide, hc1 := Block19712.hc1222163, hpExp := Block19712.hpExp222163, ht := by decide },
  { original := ⟨19793, by norm_num⟩, p := 222193, hp := Block19712.hp222193, r := 120214, t := 26361, hrt := by decide, hc1 := Block19712.hc1222193, hpExp := Block19712.hpExp222193, ht := by decide },
  { original := ⟨19794, by norm_num⟩, p := 222197, hp := Block19712.hp222197, r := 33461, t := 64166, hrt := by decide, hc1 := Block19712.hc1222197, hpExp := Block19712.hpExp222197, ht := by decide },
  { original := ⟨19795, by norm_num⟩, p := 222199, hp := Block19712.hp222199, r := 146361, t := 119549, hrt := by decide, hc1 := Block19712.hc1222199, hpExp := Block19712.hpExp222199, ht := by decide },
  { original := ⟨19796, by norm_num⟩, p := 222247, hp := Block19712.hp222247, r := 102489, t := 113192, hrt := by decide, hc1 := Block19712.hc1222247, hpExp := Block19712.hpExp222247, ht := by decide },
  { original := ⟨19797, by norm_num⟩, p := 222247, hp := Block19712.hp222247, r := 143507, t := 209821, hrt := by decide, hc1 := Block19712.hc1222247, hpExp := Block19712.hpExp222247, ht := by decide },
  { original := ⟨19798, by norm_num⟩, p := 222247, hp := Block19712.hp222247, r := 184670, t := 121481, hrt := by decide, hc1 := Block19712.hc1222247, hpExp := Block19712.hpExp222247, ht := by decide },
  { original := ⟨19799, by norm_num⟩, p := 222269, hp := Block19712.hp222269, r := 171187, t := 221715, hrt := by decide, hc1 := Block19712.hc1222269, hpExp := Block19712.hpExp222269, ht := by decide },
  { original := ⟨19800, by norm_num⟩, p := 222289, hp := Block19712.hp222289, r := 137406, t := 125020, hrt := by decide, hc1 := Block19712.hc1222289, hpExp := Block19712.hpExp222289, ht := by decide },
  { original := ⟨19801, by norm_num⟩, p := 222289, hp := Block19712.hp222289, r := 177373, t := 130615, hrt := by decide, hc1 := Block19712.hc1222289, hpExp := Block19712.hpExp222289, ht := by decide },
  { original := ⟨19802, by norm_num⟩, p := 222289, hp := Block19712.hp222289, r := 179885, t := 188943, hrt := by decide, hc1 := Block19712.hc1222289, hpExp := Block19712.hpExp222289, ht := by decide },
  { original := ⟨19803, by norm_num⟩, p := 222311, hp := Block19712.hp222311, r := 150368, t := 2069, hrt := by decide, hc1 := Block19712.hc1222311, hpExp := Block19712.hpExp222311, ht := by decide },
  { original := ⟨19804, by norm_num⟩, p := 222311, hp := Block19712.hp222311, r := 165370, t := 205305, hrt := by decide, hc1 := Block19712.hc1222311, hpExp := Block19712.hpExp222311, ht := by decide },
  { original := ⟨19805, by norm_num⟩, p := 222311, hp := Block19712.hp222311, r := 165608, t := 14937, hrt := by decide, hc1 := Block19712.hc1222311, hpExp := Block19712.hpExp222311, ht := by decide },
  { original := ⟨19806, by norm_num⟩, p := 222317, hp := Block19712.hp222317, r := 33077, t := 213814, hrt := by decide, hc1 := Block19712.hc1222317, hpExp := Block19712.hpExp222317, ht := by decide },
  { original := ⟨19807, by norm_num⟩, p := 222317, hp := Block19712.hp222317, r := 41133, t := 177941, hrt := by decide, hc1 := Block19712.hc1222317, hpExp := Block19712.hpExp222317, ht := by decide },
  { original := ⟨19808, by norm_num⟩, p := 222317, hp := Block19712.hp222317, r := 218921, t := 52879, hrt := by decide, hc1 := Block19712.hc1222317, hpExp := Block19712.hpExp222317, ht := by decide },
  { original := ⟨19809, by norm_num⟩, p := 222337, hp := Block19712.hp222337, r := 158122, t := 118708, hrt := by decide, hc1 := Block19712.hc1222337, hpExp := Block19712.hpExp222337, ht := by decide },
  { original := ⟨19810, by norm_num⟩, p := 222347, hp := Block19712.hp222347, r := 152185, t := 194928, hrt := by decide, hc1 := Block19712.hc1222347, hpExp := Block19712.hpExp222347, ht := by decide },
  { original := ⟨19811, by norm_num⟩, p := 222349, hp := Block19712.hp222349, r := 25449, t := 153252, hrt := by decide, hc1 := Block19712.hc1222349, hpExp := Block19712.hpExp222349, ht := by decide },
  { original := ⟨19812, by norm_num⟩, p := 222349, hp := Block19712.hp222349, r := 141935, t := 29450, hrt := by decide, hc1 := Block19712.hc1222349, hpExp := Block19712.hpExp222349, ht := by decide },
  { original := ⟨19813, by norm_num⟩, p := 222349, hp := Block19712.hp222349, r := 152384, t := 39647, hrt := by decide, hc1 := Block19712.hc1222349, hpExp := Block19712.hpExp222349, ht := by decide },
  { original := ⟨19814, by norm_num⟩, p := 222361, hp := Block19712.hp222361, r := 6199, t := 74598, hrt := by decide, hc1 := Block19712.hc1222361, hpExp := Block19712.hpExp222361, ht := by decide },
  { original := ⟨19815, by norm_num⟩, p := 222367, hp := Block19712.hp222367, r := 146273, t := 72575, hrt := by decide, hc1 := Block19712.hc1222367, hpExp := Block19712.hpExp222367, ht := by decide },
  { original := ⟨19816, by norm_num⟩, p := 222379, hp := Block19712.hp222379, r := 11311, t := 135982, hrt := by decide, hc1 := Block19712.hc1222379, hpExp := Block19712.hpExp222379, ht := by decide },
  { original := ⟨19817, by norm_num⟩, p := 222389, hp := Block19712.hp222389, r := 101298, t := 12829, hrt := by decide, hc1 := Block19712.hc1222389, hpExp := Block19712.hpExp222389, ht := by decide },
  { original := ⟨19818, by norm_num⟩, p := 222403, hp := Block19712.hp222403, r := 129437, t := 179599, hrt := by decide, hc1 := Block19712.hc1222403, hpExp := Block19712.hpExp222403, ht := by decide },
  { original := ⟨19819, by norm_num⟩, p := 222437, hp := Block19712.hp222437, r := 207106, t := 62584, hrt := by decide, hc1 := Block19712.hc1222437, hpExp := Block19712.hpExp222437, ht := by decide },
  { original := ⟨19820, by norm_num⟩, p := 222461, hp := Block19712.hp222461, r := 117774, t := 157932, hrt := by decide, hc1 := Block19712.hc1222461, hpExp := Block19712.hpExp222461, ht := by decide },
  { original := ⟨19821, by norm_num⟩, p := 222493, hp := Block19712.hp222493, r := 137481, t := 22857, hrt := by decide, hc1 := Block19712.hc1222493, hpExp := Block19712.hpExp222493, ht := by decide },
  { original := ⟨19822, by norm_num⟩, p := 222493, hp := Block19712.hp222493, r := 175528, t := 35204, hrt := by decide, hc1 := Block19712.hc1222493, hpExp := Block19712.hpExp222493, ht := by decide },
  { original := ⟨19823, by norm_num⟩, p := 222493, hp := Block19712.hp222493, r := 179968, t := 164432, hrt := by decide, hc1 := Block19712.hc1222493, hpExp := Block19712.hpExp222493, ht := by decide },
  { original := ⟨19824, by norm_num⟩, p := 222499, hp := Block19712.hp222499, r := 44300, t := 171358, hrt := by decide, hc1 := Block19712.hc1222499, hpExp := Block19712.hpExp222499, ht := by decide },
  { original := ⟨19825, by norm_num⟩, p := 222499, hp := Block19712.hp222499, r := 173282, t := 184501, hrt := by decide, hc1 := Block19712.hc1222499, hpExp := Block19712.hpExp222499, ht := by decide },
  { original := ⟨19826, by norm_num⟩, p := 222499, hp := Block19712.hp222499, r := 173738, t := 89139, hrt := by decide, hc1 := Block19712.hc1222499, hpExp := Block19712.hpExp222499, ht := by decide },
  { original := ⟨19827, by norm_num⟩, p := 222527, hp := Block19712.hp222527, r := 58302, t := 24768, hrt := by decide, hc1 := Block19712.hc1222527, hpExp := Block19712.hpExp222527, ht := by decide },
  { original := ⟨19828, by norm_num⟩, p := 222553, hp := Block19712.hp222553, r := 216837, t := 167898, hrt := by decide, hc1 := Block19712.hc1222553, hpExp := Block19712.hpExp222553, ht := by decide },
  { original := ⟨19829, by norm_num⟩, p := 222557, hp := Block19712.hp222557, r := 21418, t := 18755, hrt := by decide, hc1 := Block19712.hc1222557, hpExp := Block19712.hpExp222557, ht := by decide },
  { original := ⟨19830, by norm_num⟩, p := 222557, hp := Block19712.hp222557, r := 74752, t := 90650, hrt := by decide, hc1 := Block19712.hc1222557, hpExp := Block19712.hpExp222557, ht := by decide },
  { original := ⟨19831, by norm_num⟩, p := 222557, hp := Block19712.hp222557, r := 123549, t := 113152, hrt := by decide, hc1 := Block19712.hc1222557, hpExp := Block19712.hpExp222557, ht := by decide },
  { original := ⟨19832, by norm_num⟩, p := 222587, hp := Block19712.hp222587, r := 17688, t := 118838, hrt := by decide, hc1 := Block19712.hc1222587, hpExp := Block19712.hpExp222587, ht := by decide },
  { original := ⟨19833, by norm_num⟩, p := 222587, hp := Block19712.hp222587, r := 103332, t := 92654, hrt := by decide, hc1 := Block19712.hc1222587, hpExp := Block19712.hpExp222587, ht := by decide },
  { original := ⟨19834, by norm_num⟩, p := 222587, hp := Block19712.hp222587, r := 143126, t := 11095, hrt := by decide, hc1 := Block19712.hc1222587, hpExp := Block19712.hpExp222587, ht := by decide },
  { original := ⟨19835, by norm_num⟩, p := 222601, hp := Block19712.hp222601, r := 130227, t := 200571, hrt := by decide, hc1 := Block19712.hc1222601, hpExp := Block19712.hpExp222601, ht := by decide },
  { original := ⟨19836, by norm_num⟩, p := 222613, hp := Block19712.hp222613, r := 52488, t := 158901, hrt := by decide, hc1 := Block19712.hc1222613, hpExp := Block19712.hpExp222613, ht := by decide },
  { original := ⟨19837, by norm_num⟩, p := 222619, hp := Block19712.hp222619, r := 8023, t := 103820, hrt := by decide, hc1 := Block19712.hc1222619, hpExp := Block19712.hpExp222619, ht := by decide },
  { original := ⟨19838, by norm_num⟩, p := 222619, hp := Block19712.hp222619, r := 80942, t := 149902, hrt := by decide, hc1 := Block19712.hc1222619, hpExp := Block19712.hpExp222619, ht := by decide },
  { original := ⟨19839, by norm_num⟩, p := 222619, hp := Block19712.hp222619, r := 176192, t := 191516, hrt := by decide, hc1 := Block19712.hc1222619, hpExp := Block19712.hpExp222619, ht := by decide },
  { original := ⟨19840, by norm_num⟩, p := 222643, hp := Block19712.hp222643, r := 10607, t := 117644, hrt := by decide, hc1 := Block19712.hc1222643, hpExp := Block19712.hpExp222643, ht := by decide },
  { original := ⟨19841, by norm_num⟩, p := 222647, hp := Block19712.hp222647, r := 86273, t := 163708, hrt := by decide, hc1 := Block19712.hc1222647, hpExp := Block19712.hpExp222647, ht := by decide },
  { original := ⟨19842, by norm_num⟩, p := 222659, hp := Block19712.hp222659, r := 99333, t := 161051, hrt := by decide, hc1 := Block19712.hc1222659, hpExp := Block19712.hpExp222659, ht := by decide },
  { original := ⟨19843, by norm_num⟩, p := 222679, hp := Block19712.hp222679, r := 32074, t := 90349, hrt := by decide, hc1 := Block19712.hc1222679, hpExp := Block19712.hpExp222679, ht := by decide },
  { original := ⟨19844, by norm_num⟩, p := 222707, hp := Block19712.hp222707, r := 7334, t := 167695, hrt := by decide, hc1 := Block19712.hc1222707, hpExp := Block19712.hpExp222707, ht := by decide },
  { original := ⟨19845, by norm_num⟩, p := 222707, hp := Block19712.hp222707, r := 36862, t := 71001, hrt := by decide, hc1 := Block19712.hc1222707, hpExp := Block19712.hpExp222707, ht := by decide },
  { original := ⟨19846, by norm_num⟩, p := 222707, hp := Block19712.hp222707, r := 182208, t := 206718, hrt := by decide, hc1 := Block19712.hc1222707, hpExp := Block19712.hpExp222707, ht := by decide },
  { original := ⟨19847, by norm_num⟩, p := 222713, hp := Block19712.hp222713, r := 43173, t := 79625, hrt := by decide, hc1 := Block19712.hc1222713, hpExp := Block19712.hpExp222713, ht := by decide },
  { original := ⟨19848, by norm_num⟩, p := 222713, hp := Block19712.hp222713, r := 113054, t := 105647, hrt := by decide, hc1 := Block19712.hc1222713, hpExp := Block19712.hpExp222713, ht := by decide },
  { original := ⟨19849, by norm_num⟩, p := 222713, hp := Block19712.hp222713, r := 115150, t := 37441, hrt := by decide, hc1 := Block19712.hc1222713, hpExp := Block19712.hpExp222713, ht := by decide },
  { original := ⟨19850, by norm_num⟩, p := 222731, hp := Block19712.hp222731, r := 171562, t := 200406, hrt := by decide, hc1 := Block19712.hc1222731, hpExp := Block19712.hpExp222731, ht := by decide },
  { original := ⟨19851, by norm_num⟩, p := 222787, hp := Block19712.hp222787, r := 119687, t := 68064, hrt := by decide, hc1 := Block19712.hc1222787, hpExp := Block19712.hpExp222787, ht := by decide },
  { original := ⟨19852, by norm_num⟩, p := 222787, hp := Block19712.hp222787, r := 177444, t := 49024, hrt := by decide, hc1 := Block19712.hc1222787, hpExp := Block19712.hpExp222787, ht := by decide },
  { original := ⟨19853, by norm_num⟩, p := 222787, hp := Block19712.hp222787, r := 188585, t := 105699, hrt := by decide, hc1 := Block19712.hc1222787, hpExp := Block19712.hpExp222787, ht := by decide },
  { original := ⟨19854, by norm_num⟩, p := 222793, hp := Block19712.hp222793, r := 180689, t := 8835, hrt := by decide, hc1 := Block19712.hc1222793, hpExp := Block19712.hpExp222793, ht := by decide },
  { original := ⟨19855, by norm_num⟩, p := 222799, hp := Block19712.hp222799, r := 113256, t := 142290, hrt := by decide, hc1 := Block19712.hc1222799, hpExp := Block19712.hpExp222799, ht := by decide },
  { original := ⟨19856, by norm_num⟩, p := 222823, hp := Block19712.hp222823, r := 26985, t := 54950, hrt := by decide, hc1 := Block19712.hc1222823, hpExp := Block19712.hpExp222823, ht := by decide },
  { original := ⟨19857, by norm_num⟩, p := 222823, hp := Block19712.hp222823, r := 53769, t := 165893, hrt := by decide, hc1 := Block19712.hc1222823, hpExp := Block19712.hpExp222823, ht := by decide },
  { original := ⟨19858, by norm_num⟩, p := 222823, hp := Block19712.hp222823, r := 213973, t := 1980, hrt := by decide, hc1 := Block19712.hc1222823, hpExp := Block19712.hpExp222823, ht := by decide },
  { original := ⟨19859, by norm_num⟩, p := 222839, hp := Block19712.hp222839, r := 220724, t := 131905, hrt := by decide, hc1 := Block19712.hc1222839, hpExp := Block19712.hpExp222839, ht := by decide },
  { original := ⟨19860, by norm_num⟩, p := 222857, hp := Block19712.hp222857, r := 48779, t := 16295, hrt := by decide, hc1 := Block19712.hc1222857, hpExp := Block19712.hpExp222857, ht := by decide },
  { original := ⟨19861, by norm_num⟩, p := 222857, hp := Block19712.hp222857, r := 144822, t := 193894, hrt := by decide, hc1 := Block19712.hc1222857, hpExp := Block19712.hpExp222857, ht := by decide },
  { original := ⟨19862, by norm_num⟩, p := 222857, hp := Block19712.hp222857, r := 162350, t := 12668, hrt := by decide, hc1 := Block19712.hc1222857, hpExp := Block19712.hpExp222857, ht := by decide },
  { original := ⟨19863, by norm_num⟩, p := 222863, hp := Block19712.hp222863, r := 20400, t := 169767, hrt := by decide, hc1 := Block19712.hc1222863, hpExp := Block19712.hpExp222863, ht := by decide },
  { original := ⟨19864, by norm_num⟩, p := 222877, hp := Block19712.hp222877, r := 180258, t := 108607, hrt := by decide, hc1 := Block19712.hc1222877, hpExp := Block19712.hpExp222877, ht := by decide },
  { original := ⟨19865, by norm_num⟩, p := 222913, hp := Block19712.hp222913, r := 78336, t := 82612, hrt := by decide, hc1 := Block19712.hc1222913, hpExp := Block19712.hpExp222913, ht := by decide },
  { original := ⟨19866, by norm_num⟩, p := 222913, hp := Block19712.hp222913, r := 169953, t := 98016, hrt := by decide, hc1 := Block19712.hc1222913, hpExp := Block19712.hpExp222913, ht := by decide },
  { original := ⟨19867, by norm_num⟩, p := 222913, hp := Block19712.hp222913, r := 188731, t := 42285, hrt := by decide, hc1 := Block19712.hc1222913, hpExp := Block19712.hpExp222913, ht := by decide },
  { original := ⟨19868, by norm_num⟩, p := 222919, hp := Block19712.hp222919, r := 172633, t := 99580, hrt := by decide, hc1 := Block19712.hc1222919, hpExp := Block19712.hpExp222919, ht := by decide },
  { original := ⟨19869, by norm_num⟩, p := 222941, hp := Block19712.hp222941, r := 87407, t := 212455, hrt := by decide, hc1 := Block19712.hc1222941, hpExp := Block19712.hpExp222941, ht := by decide },
  { original := ⟨19870, by norm_num⟩, p := 222947, hp := Block19712.hp222947, r := 9154, t := 207323, hrt := by decide, hc1 := Block19712.hc1222947, hpExp := Block19712.hpExp222947, ht := by decide },
  { original := ⟨19871, by norm_num⟩, p := 222953, hp := Block19712.hp222953, r := 18779, t := 158469, hrt := by decide, hc1 := Block19712.hc1222953, hpExp := Block19712.hpExp222953, ht := by decide },
  { original := ⟨19872, by norm_num⟩, p := 222967, hp := Block19712.hp222967, r := 178350, t := 70127, hrt := by decide, hc1 := Block19712.hc1222967, hpExp := Block19712.hpExp222967, ht := by decide },
  { original := ⟨19873, by norm_num⟩, p := 222967, hp := Block19712.hp222967, r := 188722, t := 204350, hrt := by decide, hc1 := Block19712.hc1222967, hpExp := Block19712.hpExp222967, ht := by decide },
  { original := ⟨19874, by norm_num⟩, p := 222967, hp := Block19712.hp222967, r := 215450, t := 171457, hrt := by decide, hc1 := Block19712.hc1222967, hpExp := Block19712.hpExp222967, ht := by decide },
  { original := ⟨19875, by norm_num⟩, p := 222977, hp := Block19712.hp222977, r := 15335, t := 43515, hrt := by decide, hc1 := Block19712.hc1222977, hpExp := Block19712.hpExp222977, ht := by decide },
  { original := ⟨19876, by norm_num⟩, p := 222977, hp := Block19712.hp222977, r := 121338, t := 98609, hrt := by decide, hc1 := Block19712.hc1222977, hpExp := Block19712.hpExp222977, ht := by decide },
  { original := ⟨19877, by norm_num⟩, p := 222977, hp := Block19712.hp222977, r := 142832, t := 80853, hrt := by decide, hc1 := Block19712.hc1222977, hpExp := Block19712.hpExp222977, ht := by decide },
  { original := ⟨19878, by norm_num⟩, p := 222979, hp := Block19712.hp222979, r := 17208, t := 204283, hrt := by decide, hc1 := Block19712.hc1222979, hpExp := Block19712.hpExp222979, ht := by decide },
  { original := ⟨19879, by norm_num⟩, p := 222991, hp := Block19712.hp222991, r := 33033, t := 20000, hrt := by decide, hc1 := Block19712.hc1222991, hpExp := Block19712.hpExp222991, ht := by decide },
  { original := ⟨19880, by norm_num⟩, p := 223007, hp := Block19712.hp223007, r := 121536, t := 103020, hrt := by decide, hc1 := Block19712.hc1223007, hpExp := Block19712.hpExp223007, ht := by decide },
  { original := ⟨19881, by norm_num⟩, p := 223007, hp := Block19712.hp223007, r := 146062, t := 61161, hrt := by decide, hc1 := Block19712.hc1223007, hpExp := Block19712.hpExp223007, ht := by decide },
  { original := ⟨19882, by norm_num⟩, p := 223007, hp := Block19712.hp223007, r := 201521, t := 58826, hrt := by decide, hc1 := Block19712.hc1223007, hpExp := Block19712.hpExp223007, ht := by decide },
  { original := ⟨19883, by norm_num⟩, p := 223009, hp := Block19712.hp223009, r := 19048, t := 188137, hrt := by decide, hc1 := Block19712.hc1223009, hpExp := Block19712.hpExp223009, ht := by decide },
  { original := ⟨19884, by norm_num⟩, p := 223037, hp := Block19712.hp223037, r := 144472, t := 89596, hrt := by decide, hc1 := Block19712.hc1223037, hpExp := Block19712.hpExp223037, ht := by decide },
  { original := ⟨19885, by norm_num⟩, p := 223037, hp := Block19712.hp223037, r := 144968, t := 211285, hrt := by decide, hc1 := Block19712.hc1223037, hpExp := Block19712.hpExp223037, ht := by decide },
  { original := ⟨19886, by norm_num⟩, p := 223037, hp := Block19712.hp223037, r := 213839, t := 145193, hrt := by decide, hc1 := Block19712.hc1223037, hpExp := Block19712.hpExp223037, ht := by decide },
  { original := ⟨19887, by norm_num⟩, p := 223061, hp := Block19712.hp223061, r := 138198, t := 191486, hrt := by decide, hc1 := Block19712.hc1223061, hpExp := Block19712.hpExp223061, ht := by decide },
  { original := ⟨19888, by norm_num⟩, p := 223063, hp := Block19712.hp223063, r := 33537, t := 197223, hrt := by decide, hc1 := Block19712.hc1223063, hpExp := Block19712.hpExp223063, ht := by decide },
  { original := ⟨19889, by norm_num⟩, p := 223087, hp := Block19712.hp223087, r := 81360, t := 116296, hrt := by decide, hc1 := Block19712.hc1223087, hpExp := Block19712.hpExp223087, ht := by decide },
  { original := ⟨19890, by norm_num⟩, p := 223151, hp := Block19712.hp223151, r := 39773, t := 60882, hrt := by decide, hc1 := Block19712.hc1223151, hpExp := Block19712.hpExp223151, ht := by decide },
  { original := ⟨19891, by norm_num⟩, p := 223211, hp := Block19712.hp223211, r := 59095, t := 130782, hrt := by decide, hc1 := Block19712.hc1223211, hpExp := Block19712.hpExp223211, ht := by decide },
  { original := ⟨19892, by norm_num⟩, p := 223217, hp := Block19712.hp223217, r := 146384, t := 205926, hrt := by decide, hc1 := Block19712.hc1223217, hpExp := Block19712.hpExp223217, ht := by decide },
  { original := ⟨19893, by norm_num⟩, p := 223229, hp := Block19712.hp223229, r := 166397, t := 158730, hrt := by decide, hc1 := Block19712.hc1223229, hpExp := Block19712.hpExp223229, ht := by decide },
  { original := ⟨19894, by norm_num⟩, p := 223243, hp := Block19712.hp223243, r := 43922, t := 212106, hrt := by decide, hc1 := Block19712.hc1223243, hpExp := Block19712.hpExp223243, ht := by decide },
  { original := ⟨19895, by norm_num⟩, p := 223253, hp := Block19712.hp223253, r := 180814, t := 80087, hrt := by decide, hc1 := Block19712.hc1223253, hpExp := Block19712.hpExp223253, ht := by decide },
  { original := ⟨19896, by norm_num⟩, p := 223259, hp := Block19712.hp223259, r := 149569, t := 37873, hrt := by decide, hc1 := Block19712.hc1223259, hpExp := Block19712.hpExp223259, ht := by decide },
  { original := ⟨19897, by norm_num⟩, p := 223273, hp := Block19712.hp223273, r := 193715, t := 134943, hrt := by decide, hc1 := Block19712.hc1223273, hpExp := Block19712.hpExp223273, ht := by decide },
  { original := ⟨19898, by norm_num⟩, p := 223283, hp := Block19712.hp223283, r := 121918, t := 121135, hrt := by decide, hc1 := Block19712.hc1223283, hpExp := Block19712.hpExp223283, ht := by decide },
  { original := ⟨19899, by norm_num⟩, p := 223291, hp := Block19712.hp223291, r := 141305, t := 13707, hrt := by decide, hc1 := Block19712.hc1223291, hpExp := Block19712.hpExp223291, ht := by decide },
  { original := ⟨19900, by norm_num⟩, p := 223303, hp := Block19712.hp223303, r := 199152, t := 82516, hrt := by decide, hc1 := Block19712.hc1223303, hpExp := Block19712.hpExp223303, ht := by decide },
  { original := ⟨19901, by norm_num⟩, p := 223313, hp := Block19712.hp223313, r := 212746, t := 148645, hrt := by decide, hc1 := Block19712.hc1223313, hpExp := Block19712.hpExp223313, ht := by decide },
  { original := ⟨19902, by norm_num⟩, p := 223339, hp := Block19712.hp223339, r := 97750, t := 122378, hrt := by decide, hc1 := Block19712.hc1223339, hpExp := Block19712.hpExp223339, ht := by decide },
  { original := ⟨19903, by norm_num⟩, p := 223361, hp := Block19712.hp223361, r := 157046, t := 80020, hrt := by decide, hc1 := Block19712.hc1223361, hpExp := Block19712.hpExp223361, ht := by decide },
  { original := ⟨19904, by norm_num⟩, p := 223367, hp := Block19712.hp223367, r := 208624, t := 123440, hrt := by decide, hc1 := Block19712.hc1223367, hpExp := Block19712.hpExp223367, ht := by decide },
  { original := ⟨19905, by norm_num⟩, p := 223403, hp := Block19712.hp223403, r := 14169, t := 210039, hrt := by decide, hc1 := Block19712.hc1223403, hpExp := Block19712.hpExp223403, ht := by decide },
  { original := ⟨19906, by norm_num⟩, p := 223423, hp := Block19712.hp223423, r := 168722, t := 106160, hrt := by decide, hc1 := Block19712.hc1223423, hpExp := Block19712.hpExp223423, ht := by decide },
  { original := ⟨19907, by norm_num⟩, p := 223439, hp := Block19712.hp223439, r := 42673, t := 128940, hrt := by decide, hc1 := Block19712.hc1223439, hpExp := Block19712.hpExp223439, ht := by decide },
  { original := ⟨19908, by norm_num⟩, p := 223439, hp := Block19712.hp223439, r := 145231, t := 55818, hrt := by decide, hc1 := Block19712.hc1223439, hpExp := Block19712.hpExp223439, ht := by decide },
  { original := ⟨19909, by norm_num⟩, p := 223439, hp := Block19712.hp223439, r := 183109, t := 38681, hrt := by decide, hc1 := Block19712.hc1223439, hpExp := Block19712.hpExp223439, ht := by decide },
  { original := ⟨19910, by norm_num⟩, p := 223441, hp := Block19712.hp223441, r := 167826, t := 91645, hrt := by decide, hc1 := Block19712.hc1223441, hpExp := Block19712.hpExp223441, ht := by decide },
  { original := ⟨19911, by norm_num⟩, p := 223463, hp := Block19712.hp223463, r := 16731, t := 40393, hrt := by decide, hc1 := Block19712.hc1223463, hpExp := Block19712.hpExp223463, ht := by decide },
  { original := ⟨19912, by norm_num⟩, p := 223463, hp := Block19712.hp223463, r := 173494, t := 73775, hrt := by decide, hc1 := Block19712.hc1223463, hpExp := Block19712.hpExp223463, ht := by decide },
  { original := ⟨19913, by norm_num⟩, p := 223463, hp := Block19712.hp223463, r := 207767, t := 109295, hrt := by decide, hc1 := Block19712.hc1223463, hpExp := Block19712.hpExp223463, ht := by decide },
  { original := ⟨19914, by norm_num⟩, p := 223493, hp := Block19712.hp223493, r := 135846, t := 161435, hrt := by decide, hc1 := Block19712.hc1223493, hpExp := Block19712.hpExp223493, ht := by decide },
  { original := ⟨19915, by norm_num⟩, p := 223543, hp := Block19712.hp223543, r := 46297, t := 187497, hrt := by decide, hc1 := Block19712.hc1223543, hpExp := Block19712.hpExp223543, ht := by decide },
  { original := ⟨19916, by norm_num⟩, p := 223543, hp := Block19712.hp223543, r := 70684, t := 112821, hrt := by decide, hc1 := Block19712.hc1223543, hpExp := Block19712.hpExp223543, ht := by decide },
  { original := ⟨19917, by norm_num⟩, p := 223543, hp := Block19712.hp223543, r := 120854, t := 146768, hrt := by decide, hc1 := Block19712.hc1223543, hpExp := Block19712.hpExp223543, ht := by decide },
  { original := ⟨19918, by norm_num⟩, p := 223549, hp := Block19712.hp223549, r := 97698, t := 27987, hrt := by decide, hc1 := Block19712.hc1223549, hpExp := Block19712.hpExp223549, ht := by decide },
  { original := ⟨19919, by norm_num⟩, p := 223589, hp := Block19712.hp223589, r := 16934, t := 154841, hrt := by decide, hc1 := Block19712.hc1223589, hpExp := Block19712.hpExp223589, ht := by decide },
  { original := ⟨19920, by norm_num⟩, p := 223633, hp := Block19712.hp223633, r := 41118, t := 209008, hrt := by decide, hc1 := Block19712.hc1223633, hpExp := Block19712.hpExp223633, ht := by decide },
  { original := ⟨19921, by norm_num⟩, p := 223633, hp := Block19712.hp223633, r := 126233, t := 198761, hrt := by decide, hc1 := Block19712.hc1223633, hpExp := Block19712.hpExp223633, ht := by decide },
  { original := ⟨19922, by norm_num⟩, p := 223633, hp := Block19712.hp223633, r := 203929, t := 39497, hrt := by decide, hc1 := Block19712.hc1223633, hpExp := Block19712.hpExp223633, ht := by decide },
  { original := ⟨19923, by norm_num⟩, p := 223637, hp := Block19712.hp223637, r := 63494, t := 1324, hrt := by decide, hc1 := Block19712.hc1223637, hpExp := Block19712.hpExp223637, ht := by decide },
  { original := ⟨19924, by norm_num⟩, p := 223637, hp := Block19712.hp223637, r := 113236, t := 93250, hrt := by decide, hc1 := Block19712.hc1223637, hpExp := Block19712.hpExp223637, ht := by decide },
  { original := ⟨19925, by norm_num⟩, p := 223637, hp := Block19712.hp223637, r := 200587, t := 129063, hrt := by decide, hc1 := Block19712.hc1223637, hpExp := Block19712.hpExp223637, ht := by decide },
  { original := ⟨19926, by norm_num⟩, p := 223667, hp := Block19712.hp223667, r := 10682, t := 92006, hrt := by decide, hc1 := Block19712.hc1223667, hpExp := Block19712.hpExp223667, ht := by decide },
  { original := ⟨19927, by norm_num⟩, p := 223667, hp := Block19712.hp223667, r := 124134, t := 1818, hrt := by decide, hc1 := Block19712.hc1223667, hpExp := Block19712.hpExp223667, ht := by decide },
  { original := ⟨19928, by norm_num⟩, p := 223667, hp := Block19712.hp223667, r := 191583, t := 129843, hrt := by decide, hc1 := Block19712.hc1223667, hpExp := Block19712.hpExp223667, ht := by decide },
  { original := ⟨19929, by norm_num⟩, p := 223679, hp := Block19712.hp223679, r := 50922, t := 162730, hrt := by decide, hc1 := Block19712.hc1223679, hpExp := Block19712.hpExp223679, ht := by decide },
  { original := ⟨19930, by norm_num⟩, p := 223697, hp := Block19712.hp223697, r := 3089, t := 115875, hrt := by decide, hc1 := Block19712.hc1223697, hpExp := Block19712.hpExp223697, ht := by decide },
  { original := ⟨19931, by norm_num⟩, p := 223747, hp := Block19712.hp223747, r := 62100, t := 143082, hrt := by decide, hc1 := Block19712.hc1223747, hpExp := Block19712.hpExp223747, ht := by decide },
  { original := ⟨19932, by norm_num⟩, p := 223753, hp := Block19712.hp223753, r := 31540, t := 73338, hrt := by decide, hc1 := Block19712.hc1223753, hpExp := Block19712.hpExp223753, ht := by decide },
  { original := ⟨19933, by norm_num⟩, p := 223759, hp := Block19712.hp223759, r := 19129, t := 84063, hrt := by decide, hc1 := Block19712.hc1223759, hpExp := Block19712.hpExp223759, ht := by decide },
  { original := ⟨19934, by norm_num⟩, p := 223759, hp := Block19712.hp223759, r := 99164, t := 52175, hrt := by decide, hc1 := Block19712.hc1223759, hpExp := Block19712.hpExp223759, ht := by decide },
  { original := ⟨19935, by norm_num⟩, p := 223759, hp := Block19712.hp223759, r := 164221, t := 87521, hrt := by decide, hc1 := Block19712.hc1223759, hpExp := Block19712.hpExp223759, ht := by decide },
  { original := ⟨19936, by norm_num⟩, p := 223781, hp := Block19712.hp223781, r := 212894, t := 47919, hrt := by decide, hc1 := Block19712.hc1223781, hpExp := Block19712.hpExp223781, ht := by decide },
  { original := ⟨19937, by norm_num⟩, p := 223823, hp := Block19712.hp223823, r := 94396, t := 56603, hrt := by decide, hc1 := Block19712.hc1223823, hpExp := Block19712.hpExp223823, ht := by decide },
  { original := ⟨19938, by norm_num⟩, p := 223829, hp := Block19712.hp223829, r := 174479, t := 70521, hrt := by decide, hc1 := Block19712.hc1223829, hpExp := Block19712.hpExp223829, ht := by decide },
  { original := ⟨19939, by norm_num⟩, p := 223849, hp := Block19712.hp223849, r := 115256, t := 73094, hrt := by decide, hc1 := Block19712.hc1223849, hpExp := Block19712.hpExp223849, ht := by decide },
  { original := ⟨19940, by norm_num⟩, p := 223903, hp := Block19712.hp223903, r := 56684, t := 86834, hrt := by decide, hc1 := Block19712.hc1223903, hpExp := Block19712.hpExp223903, ht := by decide },
  { original := ⟨19941, by norm_num⟩, p := 223919, hp := Block19712.hp223919, r := 167936, t := 90409, hrt := by decide, hc1 := Block19712.hc1223919, hpExp := Block19712.hpExp223919, ht := by decide },
  { original := ⟨19942, by norm_num⟩, p := 223939, hp := Block19712.hp223939, r := 101898, t := 27906, hrt := by decide, hc1 := Block19712.hc1223939, hpExp := Block19712.hpExp223939, ht := by decide },
  { original := ⟨19943, by norm_num⟩, p := 223963, hp := Block19712.hp223963, r := 81928, t := 5505, hrt := by decide, hc1 := Block19712.hc1223963, hpExp := Block19712.hpExp223963, ht := by decide },
  { original := ⟨19944, by norm_num⟩, p := 223963, hp := Block19712.hp223963, r := 105211, t := 160367, hrt := by decide, hc1 := Block19712.hc1223963, hpExp := Block19712.hpExp223963, ht := by decide },
  { original := ⟨19945, by norm_num⟩, p := 223963, hp := Block19712.hp223963, r := 168534, t := 58091, hrt := by decide, hc1 := Block19712.hc1223963, hpExp := Block19712.hpExp223963, ht := by decide },
  { original := ⟨19946, by norm_num⟩, p := 223969, hp := Block19712.hp223969, r := 87974, t := 1043, hrt := by decide, hc1 := Block19712.hc1223969, hpExp := Block19712.hpExp223969, ht := by decide },
  { original := ⟨19947, by norm_num⟩, p := 223969, hp := Block19712.hp223969, r := 192688, t := 60674, hrt := by decide, hc1 := Block19712.hc1223969, hpExp := Block19712.hpExp223969, ht := by decide },
  { original := ⟨19948, by norm_num⟩, p := 223969, hp := Block19712.hp223969, r := 212450, t := 162252, hrt := by decide, hc1 := Block19712.hc1223969, hpExp := Block19712.hpExp223969, ht := by decide },
  { original := ⟨19949, by norm_num⟩, p := 224011, hp := Block19712.hp224011, r := 139864, t := 96636, hrt := by decide, hc1 := Block19712.hc1224011, hpExp := Block19712.hpExp224011, ht := by decide },
  { original := ⟨19950, by norm_num⟩, p := 224027, hp := Block19712.hp224027, r := 113237, t := 59034, hrt := by decide, hc1 := Block19712.hc1224027, hpExp := Block19712.hpExp224027, ht := by decide },
  { original := ⟨19951, by norm_num⟩, p := 224047, hp := Block19712.hp224047, r := 70667, t := 2257, hrt := by decide, hc1 := Block19712.hc1224047, hpExp := Block19712.hpExp224047, ht := by decide },
  { original := ⟨19952, by norm_num⟩, p := 224069, hp := Block19712.hp224069, r := 186857, t := 117534, hrt := by decide, hc1 := Block19712.hc1224069, hpExp := Block19712.hpExp224069, ht := by decide },
  { original := ⟨19953, by norm_num⟩, p := 224101, hp := Block19712.hp224101, r := 11898, t := 131844, hrt := by decide, hc1 := Block19712.hc1224101, hpExp := Block19712.hpExp224101, ht := by decide },
  { original := ⟨19954, by norm_num⟩, p := 224113, hp := Block19712.hp224113, r := 46727, t := 126377, hrt := by decide, hc1 := Block19712.hc1224113, hpExp := Block19712.hpExp224113, ht := by decide },
  { original := ⟨19955, by norm_num⟩, p := 224129, hp := Block19712.hp224129, r := 72200, t := 92721, hrt := by decide, hc1 := Block19712.hc1224129, hpExp := Block19712.hpExp224129, ht := by decide },
  { original := ⟨19956, by norm_num⟩, p := 224149, hp := Block19712.hp224149, r := 148557, t := 136860, hrt := by decide, hc1 := Block19712.hc1224149, hpExp := Block19712.hpExp224149, ht := by decide },
  { original := ⟨19957, by norm_num⟩, p := 224153, hp := Block19712.hp224153, r := 178943, t := 134366, hrt := by decide, hc1 := Block19712.hc1224153, hpExp := Block19712.hpExp224153, ht := by decide },
  { original := ⟨19958, by norm_num⟩, p := 224177, hp := Block19712.hp224177, r := 43805, t := 60493, hrt := by decide, hc1 := Block19712.hc1224177, hpExp := Block19712.hpExp224177, ht := by decide },
  { original := ⟨19959, by norm_num⟩, p := 224177, hp := Block19712.hp224177, r := 75021, t := 196040, hrt := by decide, hc1 := Block19712.hc1224177, hpExp := Block19712.hpExp224177, ht := by decide },
  { original := ⟨19960, by norm_num⟩, p := 224177, hp := Block19712.hp224177, r := 207295, t := 191821, hrt := by decide, hc1 := Block19712.hc1224177, hpExp := Block19712.hpExp224177, ht := by decide },
  { original := ⟨19961, by norm_num⟩, p := 224209, hp := Block19712.hp224209, r := 216144, t := 201351, hrt := by decide, hc1 := Block19712.hc1224209, hpExp := Block19712.hpExp224209, ht := by decide },
  { original := ⟨19962, by norm_num⟩, p := 224221, hp := Block19712.hp224221, r := 41241, t := 195076, hrt := by decide, hc1 := Block19712.hc1224221, hpExp := Block19712.hpExp224221, ht := by decide },
  { original := ⟨19963, by norm_num⟩, p := 224233, hp := Block19712.hp224233, r := 11776, t := 178798, hrt := by decide, hc1 := Block19712.hc1224233, hpExp := Block19712.hpExp224233, ht := by decide },
  { original := ⟨19964, by norm_num⟩, p := 224233, hp := Block19712.hp224233, r := 115637, t := 163333, hrt := by decide, hc1 := Block19712.hc1224233, hpExp := Block19712.hpExp224233, ht := by decide },
  { original := ⟨19965, by norm_num⟩, p := 224233, hp := Block19712.hp224233, r := 130637, t := 106335, hrt := by decide, hc1 := Block19712.hc1224233, hpExp := Block19712.hpExp224233, ht := by decide },
  { original := ⟨19966, by norm_num⟩, p := 224239, hp := Block19712.hp224239, r := 46056, t := 57612, hrt := by decide, hc1 := Block19712.hc1224239, hpExp := Block19712.hpExp224239, ht := by decide },
  { original := ⟨19967, by norm_num⟩, p := 224239, hp := Block19712.hp224239, r := 62080, t := 66131, hrt := by decide, hc1 := Block19712.hc1224239, hpExp := Block19712.hpExp224239, ht := by decide },
  { original := ⟨19968, by norm_num⟩, p := 224239, hp := Block19712.hp224239, r := 144724, t := 100496, hrt := by decide, hc1 := Block19712.hc1224239, hpExp := Block19712.hpExp224239, ht := by decide },
  { original := ⟨19969, by norm_num⟩, p := 224251, hp := Block19712.hp224251, r := 17828, t := 207063, hrt := by decide, hc1 := Block19712.hc1224251, hpExp := Block19712.hpExp224251, ht := by decide },
  { original := ⟨19970, by norm_num⟩, p := 224251, hp := Block19712.hp224251, r := 203897, t := 108356, hrt := by decide, hc1 := Block19712.hc1224251, hpExp := Block19712.hpExp224251, ht := by decide },
  { original := ⟨19971, by norm_num⟩, p := 224251, hp := Block19712.hp224251, r := 217465, t := 133083, hrt := by decide, hc1 := Block19712.hc1224251, hpExp := Block19712.hpExp224251, ht := by decide },
  { original := ⟨19972, by norm_num⟩, p := 224261, hp := Block19712.hp224261, r := 28521, t := 84599, hrt := by decide, hc1 := Block19712.hc1224261, hpExp := Block19712.hpExp224261, ht := by decide },
  { original := ⟨19973, by norm_num⟩, p := 224261, hp := Block19712.hp224261, r := 50724, t := 175850, hrt := by decide, hc1 := Block19712.hc1224261, hpExp := Block19712.hpExp224261, ht := by decide },
  { original := ⟨19974, by norm_num⟩, p := 224261, hp := Block19712.hp224261, r := 199836, t := 188073, hrt := by decide, hc1 := Block19712.hc1224261, hpExp := Block19712.hpExp224261, ht := by decide },
  { original := ⟨19975, by norm_num⟩, p := 224267, hp := Block19712.hp224267, r := 139602, t := 50505, hrt := by decide, hc1 := Block19712.hc1224267, hpExp := Block19712.hpExp224267, ht := by decide },
  { original := ⟨19976, by norm_num⟩, p := 224291, hp := Block19712.hp224291, r := 69259, t := 156313, hrt := by decide, hc1 := Block19712.hc1224291, hpExp := Block19712.hpExp224291, ht := by decide },
  { original := ⟨19977, by norm_num⟩, p := 224299, hp := Block19712.hp224299, r := 77300, t := 17447, hrt := by decide, hc1 := Block19712.hc1224299, hpExp := Block19712.hpExp224299, ht := by decide },
  { original := ⟨19978, by norm_num⟩, p := 224303, hp := Block19712.hp224303, r := 60418, t := 82393, hrt := by decide, hc1 := Block19712.hc1224303, hpExp := Block19712.hpExp224303, ht := by decide },
  { original := ⟨19979, by norm_num⟩, p := 224303, hp := Block19712.hp224303, r := 179313, t := 182150, hrt := by decide, hc1 := Block19712.hc1224303, hpExp := Block19712.hpExp224303, ht := by decide },
  { original := ⟨19980, by norm_num⟩, p := 224303, hp := Block19712.hp224303, r := 185701, t := 184063, hrt := by decide, hc1 := Block19712.hc1224303, hpExp := Block19712.hpExp224303, ht := by decide },
  { original := ⟨19981, by norm_num⟩, p := 224309, hp := Block19712.hp224309, r := 93745, t := 212228, hrt := by decide, hc1 := Block19712.hc1224309, hpExp := Block19712.hpExp224309, ht := by decide },
  { original := ⟨19982, by norm_num⟩, p := 224317, hp := Block19712.hp224317, r := 100107, t := 142730, hrt := by decide, hc1 := Block19712.hc1224317, hpExp := Block19712.hpExp224317, ht := by decide },
  { original := ⟨19983, by norm_num⟩, p := 224327, hp := Block19712.hp224327, r := 143463, t := 80815, hrt := by decide, hc1 := Block19712.hc1224327, hpExp := Block19712.hpExp224327, ht := by decide },
  { original := ⟨19984, by norm_num⟩, p := 224359, hp := Block19712.hp224359, r := 132680, t := 177763, hrt := by decide, hc1 := Block19712.hc1224359, hpExp := Block19712.hpExp224359, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime19712 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert19712 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert19712_original : CertSeq 19712 cert19712 := by intro i; fin_cases i <;> rfl

theorem cert19712_rawRoot (i : Fin 256) : rawEval (cert19712 i).p (cert19712 i).r = 0 := by
  exact cert_rawRoot (cert19712 i)

@[simp] theorem prime19712_absNorm (i : Fin 256) :
    (prime19712 i).asIdeal.absNorm = (cert19712 i).p := by
  simp [prime19712]

@[simp] theorem prime19712_inertiaDeg (i : Fin 256) :
    (prime19712 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime19712]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert19712_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert19712_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime19712_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime19712_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
