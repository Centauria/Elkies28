import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block73216
theorem hp928099 : Nat.Prime 928099 := by norm_num
theorem hc1928099 : (K28Cubic.c1 : ZMod 928099) ≠ 0 := by decide
theorem hpExp928099 : ¬ 928099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928153 : Nat.Prime 928153 := by norm_num
theorem hc1928153 : (K28Cubic.c1 : ZMod 928153) ≠ 0 := by decide
theorem hpExp928153 : ¬ 928153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928159 : Nat.Prime 928159 := by norm_num
theorem hc1928159 : (K28Cubic.c1 : ZMod 928159) ≠ 0 := by decide
theorem hpExp928159 : ¬ 928159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928163 : Nat.Prime 928163 := by norm_num
theorem hc1928163 : (K28Cubic.c1 : ZMod 928163) ≠ 0 := by decide
theorem hpExp928163 : ¬ 928163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928223 : Nat.Prime 928223 := by norm_num
theorem hc1928223 : (K28Cubic.c1 : ZMod 928223) ≠ 0 := by decide
theorem hpExp928223 : ¬ 928223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928231 : Nat.Prime 928231 := by norm_num
theorem hc1928231 : (K28Cubic.c1 : ZMod 928231) ≠ 0 := by decide
theorem hpExp928231 : ¬ 928231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928267 : Nat.Prime 928267 := by norm_num
theorem hc1928267 : (K28Cubic.c1 : ZMod 928267) ≠ 0 := by decide
theorem hpExp928267 : ¬ 928267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928273 : Nat.Prime 928273 := by norm_num
theorem hc1928273 : (K28Cubic.c1 : ZMod 928273) ≠ 0 := by decide
theorem hpExp928273 : ¬ 928273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928289 : Nat.Prime 928289 := by norm_num
theorem hc1928289 : (K28Cubic.c1 : ZMod 928289) ≠ 0 := by decide
theorem hpExp928289 : ¬ 928289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928313 : Nat.Prime 928313 := by norm_num
theorem hc1928313 : (K28Cubic.c1 : ZMod 928313) ≠ 0 := by decide
theorem hpExp928313 : ¬ 928313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928331 : Nat.Prime 928331 := by norm_num
theorem hc1928331 : (K28Cubic.c1 : ZMod 928331) ≠ 0 := by decide
theorem hpExp928331 : ¬ 928331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928337 : Nat.Prime 928337 := by norm_num
theorem hc1928337 : (K28Cubic.c1 : ZMod 928337) ≠ 0 := by decide
theorem hpExp928337 : ¬ 928337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928351 : Nat.Prime 928351 := by norm_num
theorem hc1928351 : (K28Cubic.c1 : ZMod 928351) ≠ 0 := by decide
theorem hpExp928351 : ¬ 928351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928409 : Nat.Prime 928409 := by norm_num
theorem hc1928409 : (K28Cubic.c1 : ZMod 928409) ≠ 0 := by decide
theorem hpExp928409 : ¬ 928409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928423 : Nat.Prime 928423 := by norm_num
theorem hc1928423 : (K28Cubic.c1 : ZMod 928423) ≠ 0 := by decide
theorem hpExp928423 : ¬ 928423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928453 : Nat.Prime 928453 := by norm_num
theorem hc1928453 : (K28Cubic.c1 : ZMod 928453) ≠ 0 := by decide
theorem hpExp928453 : ¬ 928453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928457 : Nat.Prime 928457 := by norm_num
theorem hc1928457 : (K28Cubic.c1 : ZMod 928457) ≠ 0 := by decide
theorem hpExp928457 : ¬ 928457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928463 : Nat.Prime 928463 := by norm_num
theorem hc1928463 : (K28Cubic.c1 : ZMod 928463) ≠ 0 := by decide
theorem hpExp928463 : ¬ 928463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928469 : Nat.Prime 928469 := by norm_num
theorem hc1928469 : (K28Cubic.c1 : ZMod 928469) ≠ 0 := by decide
theorem hpExp928469 : ¬ 928469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928513 : Nat.Prime 928513 := by norm_num
theorem hc1928513 : (K28Cubic.c1 : ZMod 928513) ≠ 0 := by decide
theorem hpExp928513 : ¬ 928513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928547 : Nat.Prime 928547 := by norm_num
theorem hc1928547 : (K28Cubic.c1 : ZMod 928547) ≠ 0 := by decide
theorem hpExp928547 : ¬ 928547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928559 : Nat.Prime 928559 := by norm_num
theorem hc1928559 : (K28Cubic.c1 : ZMod 928559) ≠ 0 := by decide
theorem hpExp928559 : ¬ 928559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928561 : Nat.Prime 928561 := by norm_num
theorem hc1928561 : (K28Cubic.c1 : ZMod 928561) ≠ 0 := by decide
theorem hpExp928561 : ¬ 928561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928607 : Nat.Prime 928607 := by norm_num
theorem hc1928607 : (K28Cubic.c1 : ZMod 928607) ≠ 0 := by decide
theorem hpExp928607 : ¬ 928607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928619 : Nat.Prime 928619 := by norm_num
theorem hc1928619 : (K28Cubic.c1 : ZMod 928619) ≠ 0 := by decide
theorem hpExp928619 : ¬ 928619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928621 : Nat.Prime 928621 := by norm_num
theorem hc1928621 : (K28Cubic.c1 : ZMod 928621) ≠ 0 := by decide
theorem hpExp928621 : ¬ 928621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928637 : Nat.Prime 928637 := by norm_num
theorem hc1928637 : (K28Cubic.c1 : ZMod 928637) ≠ 0 := by decide
theorem hpExp928637 : ¬ 928637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928643 : Nat.Prime 928643 := by norm_num
theorem hc1928643 : (K28Cubic.c1 : ZMod 928643) ≠ 0 := by decide
theorem hpExp928643 : ¬ 928643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928651 : Nat.Prime 928651 := by norm_num
theorem hc1928651 : (K28Cubic.c1 : ZMod 928651) ≠ 0 := by decide
theorem hpExp928651 : ¬ 928651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928679 : Nat.Prime 928679 := by norm_num
theorem hc1928679 : (K28Cubic.c1 : ZMod 928679) ≠ 0 := by decide
theorem hpExp928679 : ¬ 928679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928699 : Nat.Prime 928699 := by norm_num
theorem hc1928699 : (K28Cubic.c1 : ZMod 928699) ≠ 0 := by decide
theorem hpExp928699 : ¬ 928699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928703 : Nat.Prime 928703 := by norm_num
theorem hc1928703 : (K28Cubic.c1 : ZMod 928703) ≠ 0 := by decide
theorem hpExp928703 : ¬ 928703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928769 : Nat.Prime 928769 := by norm_num
theorem hc1928769 : (K28Cubic.c1 : ZMod 928769) ≠ 0 := by decide
theorem hpExp928769 : ¬ 928769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928771 : Nat.Prime 928771 := by norm_num
theorem hc1928771 : (K28Cubic.c1 : ZMod 928771) ≠ 0 := by decide
theorem hpExp928771 : ¬ 928771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928787 : Nat.Prime 928787 := by norm_num
theorem hc1928787 : (K28Cubic.c1 : ZMod 928787) ≠ 0 := by decide
theorem hpExp928787 : ¬ 928787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928799 : Nat.Prime 928799 := by norm_num
theorem hc1928799 : (K28Cubic.c1 : ZMod 928799) ≠ 0 := by decide
theorem hpExp928799 : ¬ 928799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928817 : Nat.Prime 928817 := by norm_num
theorem hc1928817 : (K28Cubic.c1 : ZMod 928817) ≠ 0 := by decide
theorem hpExp928817 : ¬ 928817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928849 : Nat.Prime 928849 := by norm_num
theorem hc1928849 : (K28Cubic.c1 : ZMod 928849) ≠ 0 := by decide
theorem hpExp928849 : ¬ 928849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928859 : Nat.Prime 928859 := by norm_num
theorem hc1928859 : (K28Cubic.c1 : ZMod 928859) ≠ 0 := by decide
theorem hpExp928859 : ¬ 928859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928871 : Nat.Prime 928871 := by norm_num
theorem hc1928871 : (K28Cubic.c1 : ZMod 928871) ≠ 0 := by decide
theorem hpExp928871 : ¬ 928871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928933 : Nat.Prime 928933 := by norm_num
theorem hc1928933 : (K28Cubic.c1 : ZMod 928933) ≠ 0 := by decide
theorem hpExp928933 : ¬ 928933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp928979 : Nat.Prime 928979 := by norm_num
theorem hc1928979 : (K28Cubic.c1 : ZMod 928979) ≠ 0 := by decide
theorem hpExp928979 : ¬ 928979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 928979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929003 : Nat.Prime 929003 := by norm_num
theorem hc1929003 : (K28Cubic.c1 : ZMod 929003) ≠ 0 := by decide
theorem hpExp929003 : ¬ 929003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929011 : Nat.Prime 929011 := by norm_num
theorem hc1929011 : (K28Cubic.c1 : ZMod 929011) ≠ 0 := by decide
theorem hpExp929011 : ¬ 929011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929029 : Nat.Prime 929029 := by norm_num
theorem hc1929029 : (K28Cubic.c1 : ZMod 929029) ≠ 0 := by decide
theorem hpExp929029 : ¬ 929029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929057 : Nat.Prime 929057 := by norm_num
theorem hc1929057 : (K28Cubic.c1 : ZMod 929057) ≠ 0 := by decide
theorem hpExp929057 : ¬ 929057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929059 : Nat.Prime 929059 := by norm_num
theorem hc1929059 : (K28Cubic.c1 : ZMod 929059) ≠ 0 := by decide
theorem hpExp929059 : ¬ 929059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929063 : Nat.Prime 929063 := by norm_num
theorem hc1929063 : (K28Cubic.c1 : ZMod 929063) ≠ 0 := by decide
theorem hpExp929063 : ¬ 929063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929077 : Nat.Prime 929077 := by norm_num
theorem hc1929077 : (K28Cubic.c1 : ZMod 929077) ≠ 0 := by decide
theorem hpExp929077 : ¬ 929077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929141 : Nat.Prime 929141 := by norm_num
theorem hc1929141 : (K28Cubic.c1 : ZMod 929141) ≠ 0 := by decide
theorem hpExp929141 : ¬ 929141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929153 : Nat.Prime 929153 := by norm_num
theorem hc1929153 : (K28Cubic.c1 : ZMod 929153) ≠ 0 := by decide
theorem hpExp929153 : ¬ 929153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929161 : Nat.Prime 929161 := by norm_num
theorem hc1929161 : (K28Cubic.c1 : ZMod 929161) ≠ 0 := by decide
theorem hpExp929161 : ¬ 929161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929171 : Nat.Prime 929171 := by norm_num
theorem hc1929171 : (K28Cubic.c1 : ZMod 929171) ≠ 0 := by decide
theorem hpExp929171 : ¬ 929171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929197 : Nat.Prime 929197 := by norm_num
theorem hc1929197 : (K28Cubic.c1 : ZMod 929197) ≠ 0 := by decide
theorem hpExp929197 : ¬ 929197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929209 : Nat.Prime 929209 := by norm_num
theorem hc1929209 : (K28Cubic.c1 : ZMod 929209) ≠ 0 := by decide
theorem hpExp929209 : ¬ 929209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929239 : Nat.Prime 929239 := by norm_num
theorem hc1929239 : (K28Cubic.c1 : ZMod 929239) ≠ 0 := by decide
theorem hpExp929239 : ¬ 929239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929251 : Nat.Prime 929251 := by norm_num
theorem hc1929251 : (K28Cubic.c1 : ZMod 929251) ≠ 0 := by decide
theorem hpExp929251 : ¬ 929251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929261 : Nat.Prime 929261 := by norm_num
theorem hc1929261 : (K28Cubic.c1 : ZMod 929261) ≠ 0 := by decide
theorem hpExp929261 : ¬ 929261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929293 : Nat.Prime 929293 := by norm_num
theorem hc1929293 : (K28Cubic.c1 : ZMod 929293) ≠ 0 := by decide
theorem hpExp929293 : ¬ 929293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929311 : Nat.Prime 929311 := by norm_num
theorem hc1929311 : (K28Cubic.c1 : ZMod 929311) ≠ 0 := by decide
theorem hpExp929311 : ¬ 929311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929323 : Nat.Prime 929323 := by norm_num
theorem hc1929323 : (K28Cubic.c1 : ZMod 929323) ≠ 0 := by decide
theorem hpExp929323 : ¬ 929323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929381 : Nat.Prime 929381 := by norm_num
theorem hc1929381 : (K28Cubic.c1 : ZMod 929381) ≠ 0 := by decide
theorem hpExp929381 : ¬ 929381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929389 : Nat.Prime 929389 := by norm_num
theorem hc1929389 : (K28Cubic.c1 : ZMod 929389) ≠ 0 := by decide
theorem hpExp929389 : ¬ 929389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929399 : Nat.Prime 929399 := by norm_num
theorem hc1929399 : (K28Cubic.c1 : ZMod 929399) ≠ 0 := by decide
theorem hpExp929399 : ¬ 929399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929417 : Nat.Prime 929417 := by norm_num
theorem hc1929417 : (K28Cubic.c1 : ZMod 929417) ≠ 0 := by decide
theorem hpExp929417 : ¬ 929417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929419 : Nat.Prime 929419 := by norm_num
theorem hc1929419 : (K28Cubic.c1 : ZMod 929419) ≠ 0 := by decide
theorem hpExp929419 : ¬ 929419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929431 : Nat.Prime 929431 := by norm_num
theorem hc1929431 : (K28Cubic.c1 : ZMod 929431) ≠ 0 := by decide
theorem hpExp929431 : ¬ 929431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929459 : Nat.Prime 929459 := by norm_num
theorem hc1929459 : (K28Cubic.c1 : ZMod 929459) ≠ 0 := by decide
theorem hpExp929459 : ¬ 929459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929497 : Nat.Prime 929497 := by norm_num
theorem hc1929497 : (K28Cubic.c1 : ZMod 929497) ≠ 0 := by decide
theorem hpExp929497 : ¬ 929497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929507 : Nat.Prime 929507 := by norm_num
theorem hc1929507 : (K28Cubic.c1 : ZMod 929507) ≠ 0 := by decide
theorem hpExp929507 : ¬ 929507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929549 : Nat.Prime 929549 := by norm_num
theorem hc1929549 : (K28Cubic.c1 : ZMod 929549) ≠ 0 := by decide
theorem hpExp929549 : ¬ 929549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929557 : Nat.Prime 929557 := by norm_num
theorem hc1929557 : (K28Cubic.c1 : ZMod 929557) ≠ 0 := by decide
theorem hpExp929557 : ¬ 929557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929561 : Nat.Prime 929561 := by norm_num
theorem hc1929561 : (K28Cubic.c1 : ZMod 929561) ≠ 0 := by decide
theorem hpExp929561 : ¬ 929561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929587 : Nat.Prime 929587 := by norm_num
theorem hc1929587 : (K28Cubic.c1 : ZMod 929587) ≠ 0 := by decide
theorem hpExp929587 : ¬ 929587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929609 : Nat.Prime 929609 := by norm_num
theorem hc1929609 : (K28Cubic.c1 : ZMod 929609) ≠ 0 := by decide
theorem hpExp929609 : ¬ 929609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929623 : Nat.Prime 929623 := by norm_num
theorem hc1929623 : (K28Cubic.c1 : ZMod 929623) ≠ 0 := by decide
theorem hpExp929623 : ¬ 929623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929639 : Nat.Prime 929639 := by norm_num
theorem hc1929639 : (K28Cubic.c1 : ZMod 929639) ≠ 0 := by decide
theorem hpExp929639 : ¬ 929639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929647 : Nat.Prime 929647 := by norm_num
theorem hc1929647 : (K28Cubic.c1 : ZMod 929647) ≠ 0 := by decide
theorem hpExp929647 : ¬ 929647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929671 : Nat.Prime 929671 := by norm_num
theorem hc1929671 : (K28Cubic.c1 : ZMod 929671) ≠ 0 := by decide
theorem hpExp929671 : ¬ 929671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929693 : Nat.Prime 929693 := by norm_num
theorem hc1929693 : (K28Cubic.c1 : ZMod 929693) ≠ 0 := by decide
theorem hpExp929693 : ¬ 929693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929737 : Nat.Prime 929737 := by norm_num
theorem hc1929737 : (K28Cubic.c1 : ZMod 929737) ≠ 0 := by decide
theorem hpExp929737 : ¬ 929737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929777 : Nat.Prime 929777 := by norm_num
theorem hc1929777 : (K28Cubic.c1 : ZMod 929777) ≠ 0 := by decide
theorem hpExp929777 : ¬ 929777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929791 : Nat.Prime 929791 := by norm_num
theorem hc1929791 : (K28Cubic.c1 : ZMod 929791) ≠ 0 := by decide
theorem hpExp929791 : ¬ 929791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929807 : Nat.Prime 929807 := by norm_num
theorem hc1929807 : (K28Cubic.c1 : ZMod 929807) ≠ 0 := by decide
theorem hpExp929807 : ¬ 929807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929809 : Nat.Prime 929809 := by norm_num
theorem hc1929809 : (K28Cubic.c1 : ZMod 929809) ≠ 0 := by decide
theorem hpExp929809 : ¬ 929809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929843 : Nat.Prime 929843 := by norm_num
theorem hc1929843 : (K28Cubic.c1 : ZMod 929843) ≠ 0 := by decide
theorem hpExp929843 : ¬ 929843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929861 : Nat.Prime 929861 := by norm_num
theorem hc1929861 : (K28Cubic.c1 : ZMod 929861) ≠ 0 := by decide
theorem hpExp929861 : ¬ 929861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929869 : Nat.Prime 929869 := by norm_num
theorem hc1929869 : (K28Cubic.c1 : ZMod 929869) ≠ 0 := by decide
theorem hpExp929869 : ¬ 929869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929881 : Nat.Prime 929881 := by norm_num
theorem hc1929881 : (K28Cubic.c1 : ZMod 929881) ≠ 0 := by decide
theorem hpExp929881 : ¬ 929881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929897 : Nat.Prime 929897 := by norm_num
theorem hc1929897 : (K28Cubic.c1 : ZMod 929897) ≠ 0 := by decide
theorem hpExp929897 : ¬ 929897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929953 : Nat.Prime 929953 := by norm_num
theorem hc1929953 : (K28Cubic.c1 : ZMod 929953) ≠ 0 := by decide
theorem hpExp929953 : ¬ 929953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929963 : Nat.Prime 929963 := by norm_num
theorem hc1929963 : (K28Cubic.c1 : ZMod 929963) ≠ 0 := by decide
theorem hpExp929963 : ¬ 929963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp929977 : Nat.Prime 929977 := by norm_num
theorem hc1929977 : (K28Cubic.c1 : ZMod 929977) ≠ 0 := by decide
theorem hpExp929977 : ¬ 929977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 929977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930011 : Nat.Prime 930011 := by norm_num
theorem hc1930011 : (K28Cubic.c1 : ZMod 930011) ≠ 0 := by decide
theorem hpExp930011 : ¬ 930011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930043 : Nat.Prime 930043 := by norm_num
theorem hc1930043 : (K28Cubic.c1 : ZMod 930043) ≠ 0 := by decide
theorem hpExp930043 : ¬ 930043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930071 : Nat.Prime 930071 := by norm_num
theorem hc1930071 : (K28Cubic.c1 : ZMod 930071) ≠ 0 := by decide
theorem hpExp930071 : ¬ 930071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930073 : Nat.Prime 930073 := by norm_num
theorem hc1930073 : (K28Cubic.c1 : ZMod 930073) ≠ 0 := by decide
theorem hpExp930073 : ¬ 930073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930077 : Nat.Prime 930077 := by norm_num
theorem hc1930077 : (K28Cubic.c1 : ZMod 930077) ≠ 0 := by decide
theorem hpExp930077 : ¬ 930077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930079 : Nat.Prime 930079 := by norm_num
theorem hc1930079 : (K28Cubic.c1 : ZMod 930079) ≠ 0 := by decide
theorem hpExp930079 : ¬ 930079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930089 : Nat.Prime 930089 := by norm_num
theorem hc1930089 : (K28Cubic.c1 : ZMod 930089) ≠ 0 := by decide
theorem hpExp930089 : ¬ 930089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930101 : Nat.Prime 930101 := by norm_num
theorem hc1930101 : (K28Cubic.c1 : ZMod 930101) ≠ 0 := by decide
theorem hpExp930101 : ¬ 930101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930113 : Nat.Prime 930113 := by norm_num
theorem hc1930113 : (K28Cubic.c1 : ZMod 930113) ≠ 0 := by decide
theorem hpExp930113 : ¬ 930113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930173 : Nat.Prime 930173 := by norm_num
theorem hc1930173 : (K28Cubic.c1 : ZMod 930173) ≠ 0 := by decide
theorem hpExp930173 : ¬ 930173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930179 : Nat.Prime 930179 := by norm_num
theorem hc1930179 : (K28Cubic.c1 : ZMod 930179) ≠ 0 := by decide
theorem hpExp930179 : ¬ 930179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930187 : Nat.Prime 930187 := by norm_num
theorem hc1930187 : (K28Cubic.c1 : ZMod 930187) ≠ 0 := by decide
theorem hpExp930187 : ¬ 930187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930191 : Nat.Prime 930191 := by norm_num
theorem hc1930191 : (K28Cubic.c1 : ZMod 930191) ≠ 0 := by decide
theorem hpExp930191 : ¬ 930191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930199 : Nat.Prime 930199 := by norm_num
theorem hc1930199 : (K28Cubic.c1 : ZMod 930199) ≠ 0 := by decide
theorem hpExp930199 : ¬ 930199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930211 : Nat.Prime 930211 := by norm_num
theorem hc1930211 : (K28Cubic.c1 : ZMod 930211) ≠ 0 := by decide
theorem hpExp930211 : ¬ 930211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930229 : Nat.Prime 930229 := by norm_num
theorem hc1930229 : (K28Cubic.c1 : ZMod 930229) ≠ 0 := by decide
theorem hpExp930229 : ¬ 930229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930269 : Nat.Prime 930269 := by norm_num
theorem hc1930269 : (K28Cubic.c1 : ZMod 930269) ≠ 0 := by decide
theorem hpExp930269 : ¬ 930269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930277 : Nat.Prime 930277 := by norm_num
theorem hc1930277 : (K28Cubic.c1 : ZMod 930277) ≠ 0 := by decide
theorem hpExp930277 : ¬ 930277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930287 : Nat.Prime 930287 := by norm_num
theorem hc1930287 : (K28Cubic.c1 : ZMod 930287) ≠ 0 := by decide
theorem hpExp930287 : ¬ 930287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930337 : Nat.Prime 930337 := by norm_num
theorem hc1930337 : (K28Cubic.c1 : ZMod 930337) ≠ 0 := by decide
theorem hpExp930337 : ¬ 930337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930379 : Nat.Prime 930379 := by norm_num
theorem hc1930379 : (K28Cubic.c1 : ZMod 930379) ≠ 0 := by decide
theorem hpExp930379 : ¬ 930379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930389 : Nat.Prime 930389 := by norm_num
theorem hc1930389 : (K28Cubic.c1 : ZMod 930389) ≠ 0 := by decide
theorem hpExp930389 : ¬ 930389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930437 : Nat.Prime 930437 := by norm_num
theorem hc1930437 : (K28Cubic.c1 : ZMod 930437) ≠ 0 := by decide
theorem hpExp930437 : ¬ 930437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930469 : Nat.Prime 930469 := by norm_num
theorem hc1930469 : (K28Cubic.c1 : ZMod 930469) ≠ 0 := by decide
theorem hpExp930469 : ¬ 930469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930481 : Nat.Prime 930481 := by norm_num
theorem hc1930481 : (K28Cubic.c1 : ZMod 930481) ≠ 0 := by decide
theorem hpExp930481 : ¬ 930481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930499 : Nat.Prime 930499 := by norm_num
theorem hc1930499 : (K28Cubic.c1 : ZMod 930499) ≠ 0 := by decide
theorem hpExp930499 : ¬ 930499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930509 : Nat.Prime 930509 := by norm_num
theorem hc1930509 : (K28Cubic.c1 : ZMod 930509) ≠ 0 := by decide
theorem hpExp930509 : ¬ 930509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930551 : Nat.Prime 930551 := by norm_num
theorem hc1930551 : (K28Cubic.c1 : ZMod 930551) ≠ 0 := by decide
theorem hpExp930551 : ¬ 930551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930571 : Nat.Prime 930571 := by norm_num
theorem hc1930571 : (K28Cubic.c1 : ZMod 930571) ≠ 0 := by decide
theorem hpExp930571 : ¬ 930571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930583 : Nat.Prime 930583 := by norm_num
theorem hc1930583 : (K28Cubic.c1 : ZMod 930583) ≠ 0 := by decide
theorem hpExp930583 : ¬ 930583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930617 : Nat.Prime 930617 := by norm_num
theorem hc1930617 : (K28Cubic.c1 : ZMod 930617) ≠ 0 := by decide
theorem hpExp930617 : ¬ 930617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930637 : Nat.Prime 930637 := by norm_num
theorem hc1930637 : (K28Cubic.c1 : ZMod 930637) ≠ 0 := by decide
theorem hpExp930637 : ¬ 930637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930653 : Nat.Prime 930653 := by norm_num
theorem hc1930653 : (K28Cubic.c1 : ZMod 930653) ≠ 0 := by decide
theorem hpExp930653 : ¬ 930653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930667 : Nat.Prime 930667 := by norm_num
theorem hc1930667 : (K28Cubic.c1 : ZMod 930667) ≠ 0 := by decide
theorem hpExp930667 : ¬ 930667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930689 : Nat.Prime 930689 := by norm_num
theorem hc1930689 : (K28Cubic.c1 : ZMod 930689) ≠ 0 := by decide
theorem hpExp930689 : ¬ 930689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930719 : Nat.Prime 930719 := by norm_num
theorem hc1930719 : (K28Cubic.c1 : ZMod 930719) ≠ 0 := by decide
theorem hpExp930719 : ¬ 930719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930737 : Nat.Prime 930737 := by norm_num
theorem hc1930737 : (K28Cubic.c1 : ZMod 930737) ≠ 0 := by decide
theorem hpExp930737 : ¬ 930737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930749 : Nat.Prime 930749 := by norm_num
theorem hc1930749 : (K28Cubic.c1 : ZMod 930749) ≠ 0 := by decide
theorem hpExp930749 : ¬ 930749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930773 : Nat.Prime 930773 := by norm_num
theorem hc1930773 : (K28Cubic.c1 : ZMod 930773) ≠ 0 := by decide
theorem hpExp930773 : ¬ 930773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930779 : Nat.Prime 930779 := by norm_num
theorem hc1930779 : (K28Cubic.c1 : ZMod 930779) ≠ 0 := by decide
theorem hpExp930779 : ¬ 930779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930817 : Nat.Prime 930817 := by norm_num
theorem hc1930817 : (K28Cubic.c1 : ZMod 930817) ≠ 0 := by decide
theorem hpExp930817 : ¬ 930817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930841 : Nat.Prime 930841 := by norm_num
theorem hc1930841 : (K28Cubic.c1 : ZMod 930841) ≠ 0 := by decide
theorem hpExp930841 : ¬ 930841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930859 : Nat.Prime 930859 := by norm_num
theorem hc1930859 : (K28Cubic.c1 : ZMod 930859) ≠ 0 := by decide
theorem hpExp930859 : ¬ 930859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930863 : Nat.Prime 930863 := by norm_num
theorem hc1930863 : (K28Cubic.c1 : ZMod 930863) ≠ 0 := by decide
theorem hpExp930863 : ¬ 930863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930889 : Nat.Prime 930889 := by norm_num
theorem hc1930889 : (K28Cubic.c1 : ZMod 930889) ≠ 0 := by decide
theorem hpExp930889 : ¬ 930889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930931 : Nat.Prime 930931 := by norm_num
theorem hc1930931 : (K28Cubic.c1 : ZMod 930931) ≠ 0 := by decide
theorem hpExp930931 : ¬ 930931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930973 : Nat.Prime 930973 := by norm_num
theorem hc1930973 : (K28Cubic.c1 : ZMod 930973) ≠ 0 := by decide
theorem hpExp930973 : ¬ 930973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930977 : Nat.Prime 930977 := by norm_num
theorem hc1930977 : (K28Cubic.c1 : ZMod 930977) ≠ 0 := by decide
theorem hpExp930977 : ¬ 930977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930989 : Nat.Prime 930989 := by norm_num
theorem hc1930989 : (K28Cubic.c1 : ZMod 930989) ≠ 0 := by decide
theorem hpExp930989 : ¬ 930989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp930991 : Nat.Prime 930991 := by norm_num
theorem hc1930991 : (K28Cubic.c1 : ZMod 930991) ≠ 0 := by decide
theorem hpExp930991 : ¬ 930991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 930991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931067 : Nat.Prime 931067 := by norm_num
theorem hc1931067 : (K28Cubic.c1 : ZMod 931067) ≠ 0 := by decide
theorem hpExp931067 : ¬ 931067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931087 : Nat.Prime 931087 := by norm_num
theorem hc1931087 : (K28Cubic.c1 : ZMod 931087) ≠ 0 := by decide
theorem hpExp931087 : ¬ 931087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931097 : Nat.Prime 931097 := by norm_num
theorem hc1931097 : (K28Cubic.c1 : ZMod 931097) ≠ 0 := by decide
theorem hpExp931097 : ¬ 931097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931123 : Nat.Prime 931123 := by norm_num
theorem hc1931123 : (K28Cubic.c1 : ZMod 931123) ≠ 0 := by decide
theorem hpExp931123 : ¬ 931123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931127 : Nat.Prime 931127 := by norm_num
theorem hc1931127 : (K28Cubic.c1 : ZMod 931127) ≠ 0 := by decide
theorem hpExp931127 : ¬ 931127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931153 : Nat.Prime 931153 := by norm_num
theorem hc1931153 : (K28Cubic.c1 : ZMod 931153) ≠ 0 := by decide
theorem hpExp931153 : ¬ 931153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931163 : Nat.Prime 931163 := by norm_num
theorem hc1931163 : (K28Cubic.c1 : ZMod 931163) ≠ 0 := by decide
theorem hpExp931163 : ¬ 931163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931169 : Nat.Prime 931169 := by norm_num
theorem hc1931169 : (K28Cubic.c1 : ZMod 931169) ≠ 0 := by decide
theorem hpExp931169 : ¬ 931169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931193 : Nat.Prime 931193 := by norm_num
theorem hc1931193 : (K28Cubic.c1 : ZMod 931193) ≠ 0 := by decide
theorem hpExp931193 : ¬ 931193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931213 : Nat.Prime 931213 := by norm_num
theorem hc1931213 : (K28Cubic.c1 : ZMod 931213) ≠ 0 := by decide
theorem hpExp931213 : ¬ 931213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931267 : Nat.Prime 931267 := by norm_num
theorem hc1931267 : (K28Cubic.c1 : ZMod 931267) ≠ 0 := by decide
theorem hpExp931267 : ¬ 931267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931289 : Nat.Prime 931289 := by norm_num
theorem hc1931289 : (K28Cubic.c1 : ZMod 931289) ≠ 0 := by decide
theorem hpExp931289 : ¬ 931289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931303 : Nat.Prime 931303 := by norm_num
theorem hc1931303 : (K28Cubic.c1 : ZMod 931303) ≠ 0 := by decide
theorem hpExp931303 : ¬ 931303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931309 : Nat.Prime 931309 := by norm_num
theorem hc1931309 : (K28Cubic.c1 : ZMod 931309) ≠ 0 := by decide
theorem hpExp931309 : ¬ 931309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931313 : Nat.Prime 931313 := by norm_num
theorem hc1931313 : (K28Cubic.c1 : ZMod 931313) ≠ 0 := by decide
theorem hpExp931313 : ¬ 931313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931319 : Nat.Prime 931319 := by norm_num
theorem hc1931319 : (K28Cubic.c1 : ZMod 931319) ≠ 0 := by decide
theorem hpExp931319 : ¬ 931319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931351 : Nat.Prime 931351 := by norm_num
theorem hc1931351 : (K28Cubic.c1 : ZMod 931351) ≠ 0 := by decide
theorem hpExp931351 : ¬ 931351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931363 : Nat.Prime 931363 := by norm_num
theorem hc1931363 : (K28Cubic.c1 : ZMod 931363) ≠ 0 := by decide
theorem hpExp931363 : ¬ 931363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931417 : Nat.Prime 931417 := by norm_num
theorem hc1931417 : (K28Cubic.c1 : ZMod 931417) ≠ 0 := by decide
theorem hpExp931417 : ¬ 931417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931421 : Nat.Prime 931421 := by norm_num
theorem hc1931421 : (K28Cubic.c1 : ZMod 931421) ≠ 0 := by decide
theorem hpExp931421 : ¬ 931421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931487 : Nat.Prime 931487 := by norm_num
theorem hc1931487 : (K28Cubic.c1 : ZMod 931487) ≠ 0 := by decide
theorem hpExp931487 : ¬ 931487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931499 : Nat.Prime 931499 := by norm_num
theorem hc1931499 : (K28Cubic.c1 : ZMod 931499) ≠ 0 := by decide
theorem hpExp931499 : ¬ 931499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931529 : Nat.Prime 931529 := by norm_num
theorem hc1931529 : (K28Cubic.c1 : ZMod 931529) ≠ 0 := by decide
theorem hpExp931529 : ¬ 931529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931537 : Nat.Prime 931537 := by norm_num
theorem hc1931537 : (K28Cubic.c1 : ZMod 931537) ≠ 0 := by decide
theorem hpExp931537 : ¬ 931537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931543 : Nat.Prime 931543 := by norm_num
theorem hc1931543 : (K28Cubic.c1 : ZMod 931543) ≠ 0 := by decide
theorem hpExp931543 : ¬ 931543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931573 : Nat.Prime 931573 := by norm_num
theorem hc1931573 : (K28Cubic.c1 : ZMod 931573) ≠ 0 := by decide
theorem hpExp931573 : ¬ 931573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931577 : Nat.Prime 931577 := by norm_num
theorem hc1931577 : (K28Cubic.c1 : ZMod 931577) ≠ 0 := by decide
theorem hpExp931577 : ¬ 931577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931621 : Nat.Prime 931621 := by norm_num
theorem hc1931621 : (K28Cubic.c1 : ZMod 931621) ≠ 0 := by decide
theorem hpExp931621 : ¬ 931621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931639 : Nat.Prime 931639 := by norm_num
theorem hc1931639 : (K28Cubic.c1 : ZMod 931639) ≠ 0 := by decide
theorem hpExp931639 : ¬ 931639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931657 : Nat.Prime 931657 := by norm_num
theorem hc1931657 : (K28Cubic.c1 : ZMod 931657) ≠ 0 := by decide
theorem hpExp931657 : ¬ 931657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931727 : Nat.Prime 931727 := by norm_num
theorem hc1931727 : (K28Cubic.c1 : ZMod 931727) ≠ 0 := by decide
theorem hpExp931727 : ¬ 931727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931729 : Nat.Prime 931729 := by norm_num
theorem hc1931729 : (K28Cubic.c1 : ZMod 931729) ≠ 0 := by decide
theorem hpExp931729 : ¬ 931729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931739 : Nat.Prime 931739 := by norm_num
theorem hc1931739 : (K28Cubic.c1 : ZMod 931739) ≠ 0 := by decide
theorem hpExp931739 : ¬ 931739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931747 : Nat.Prime 931747 := by norm_num
theorem hc1931747 : (K28Cubic.c1 : ZMod 931747) ≠ 0 := by decide
theorem hpExp931747 : ¬ 931747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931751 : Nat.Prime 931751 := by norm_num
theorem hc1931751 : (K28Cubic.c1 : ZMod 931751) ≠ 0 := by decide
theorem hpExp931751 : ¬ 931751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp931757 : Nat.Prime 931757 := by norm_num
theorem hc1931757 : (K28Cubic.c1 : ZMod 931757) ≠ 0 := by decide
theorem hpExp931757 : ¬ 931757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 931757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block73216

/-- Raw-root certificates 73216 through 73471; original columns are stored explicitly. -/
def cert73216 : Fin 256 → RootCert := ![
  { original := ⟨73233, by norm_num⟩, p := 928099, hp := Block73216.hp928099, r := 841571, t := 819370, hrt := by decide, hc1 := Block73216.hc1928099, hpExp := Block73216.hpExp928099, ht := by decide },
  { original := ⟨73234, by norm_num⟩, p := 928153, hp := Block73216.hp928153, r := 889580, t := 309001, hrt := by decide, hc1 := Block73216.hc1928153, hpExp := Block73216.hpExp928153, ht := by decide },
  { original := ⟨73235, by norm_num⟩, p := 928159, hp := Block73216.hp928159, r := 364857, t := 351690, hrt := by decide, hc1 := Block73216.hc1928159, hpExp := Block73216.hpExp928159, ht := by decide },
  { original := ⟨73236, by norm_num⟩, p := 928163, hp := Block73216.hp928163, r := 57655, t := 559071, hrt := by decide, hc1 := Block73216.hc1928163, hpExp := Block73216.hpExp928163, ht := by decide },
  { original := ⟨73237, by norm_num⟩, p := 928223, hp := Block73216.hp928223, r := 122524, t := 633556, hrt := by decide, hc1 := Block73216.hc1928223, hpExp := Block73216.hpExp928223, ht := by decide },
  { original := ⟨73238, by norm_num⟩, p := 928223, hp := Block73216.hp928223, r := 332483, t := 741618, hrt := by decide, hc1 := Block73216.hc1928223, hpExp := Block73216.hpExp928223, ht := by decide },
  { original := ⟨73239, by norm_num⟩, p := 928223, hp := Block73216.hp928223, r := 446427, t := 481272, hrt := by decide, hc1 := Block73216.hc1928223, hpExp := Block73216.hpExp928223, ht := by decide },
  { original := ⟨73240, by norm_num⟩, p := 928231, hp := Block73216.hp928231, r := 48868, t := 85636, hrt := by decide, hc1 := Block73216.hc1928231, hpExp := Block73216.hpExp928231, ht := by decide },
  { original := ⟨73241, by norm_num⟩, p := 928267, hp := Block73216.hp928267, r := 159299, t := 693446, hrt := by decide, hc1 := Block73216.hc1928267, hpExp := Block73216.hpExp928267, ht := by decide },
  { original := ⟨73242, by norm_num⟩, p := 928273, hp := Block73216.hp928273, r := 4171, t := 26186, hrt := by decide, hc1 := Block73216.hc1928273, hpExp := Block73216.hpExp928273, ht := by decide },
  { original := ⟨73243, by norm_num⟩, p := 928273, hp := Block73216.hp928273, r := 177627, t := 23935, hrt := by decide, hc1 := Block73216.hc1928273, hpExp := Block73216.hpExp928273, ht := by decide },
  { original := ⟨73244, by norm_num⟩, p := 928273, hp := Block73216.hp928273, r := 761980, t := 878152, hrt := by decide, hc1 := Block73216.hc1928273, hpExp := Block73216.hpExp928273, ht := by decide },
  { original := ⟨73245, by norm_num⟩, p := 928289, hp := Block73216.hp928289, r := 476357, t := 52643, hrt := by decide, hc1 := Block73216.hc1928289, hpExp := Block73216.hpExp928289, ht := by decide },
  { original := ⟨73246, by norm_num⟩, p := 928313, hp := Block73216.hp928313, r := 189609, t := 501122, hrt := by decide, hc1 := Block73216.hc1928313, hpExp := Block73216.hpExp928313, ht := by decide },
  { original := ⟨73247, by norm_num⟩, p := 928331, hp := Block73216.hp928331, r := 150850, t := 859593, hrt := by decide, hc1 := Block73216.hc1928331, hpExp := Block73216.hpExp928331, ht := by decide },
  { original := ⟨73248, by norm_num⟩, p := 928337, hp := Block73216.hp928337, r := 521983, t := 304882, hrt := by decide, hc1 := Block73216.hc1928337, hpExp := Block73216.hpExp928337, ht := by decide },
  { original := ⟨73249, by norm_num⟩, p := 928351, hp := Block73216.hp928351, r := 453880, t := 370310, hrt := by decide, hc1 := Block73216.hc1928351, hpExp := Block73216.hpExp928351, ht := by decide },
  { original := ⟨73250, by norm_num⟩, p := 928409, hp := Block73216.hp928409, r := 369845, t := 866748, hrt := by decide, hc1 := Block73216.hc1928409, hpExp := Block73216.hpExp928409, ht := by decide },
  { original := ⟨73251, by norm_num⟩, p := 928409, hp := Block73216.hp928409, r := 508586, t := 754624, hrt := by decide, hc1 := Block73216.hc1928409, hpExp := Block73216.hpExp928409, ht := by decide },
  { original := ⟨73252, by norm_num⟩, p := 928409, hp := Block73216.hp928409, r := 652361, t := 235446, hrt := by decide, hc1 := Block73216.hc1928409, hpExp := Block73216.hpExp928409, ht := by decide },
  { original := ⟨73253, by norm_num⟩, p := 928423, hp := Block73216.hp928423, r := 212367, t := 66902, hrt := by decide, hc1 := Block73216.hc1928423, hpExp := Block73216.hpExp928423, ht := by decide },
  { original := ⟨73254, by norm_num⟩, p := 928453, hp := Block73216.hp928453, r := 519762, t := 721707, hrt := by decide, hc1 := Block73216.hc1928453, hpExp := Block73216.hpExp928453, ht := by decide },
  { original := ⟨73255, by norm_num⟩, p := 928457, hp := Block73216.hp928457, r := 224329, t := 835647, hrt := by decide, hc1 := Block73216.hc1928457, hpExp := Block73216.hpExp928457, ht := by decide },
  { original := ⟨73256, by norm_num⟩, p := 928463, hp := Block73216.hp928463, r := 916434, t := 860599, hrt := by decide, hc1 := Block73216.hc1928463, hpExp := Block73216.hpExp928463, ht := by decide },
  { original := ⟨73257, by norm_num⟩, p := 928469, hp := Block73216.hp928469, r := 183682, t := 117002, hrt := by decide, hc1 := Block73216.hc1928469, hpExp := Block73216.hpExp928469, ht := by decide },
  { original := ⟨73258, by norm_num⟩, p := 928469, hp := Block73216.hp928469, r := 589033, t := 408583, hrt := by decide, hc1 := Block73216.hc1928469, hpExp := Block73216.hpExp928469, ht := by decide },
  { original := ⟨73259, by norm_num⟩, p := 928469, hp := Block73216.hp928469, r := 732318, t := 402884, hrt := by decide, hc1 := Block73216.hc1928469, hpExp := Block73216.hpExp928469, ht := by decide },
  { original := ⟨73260, by norm_num⟩, p := 928513, hp := Block73216.hp928513, r := 526916, t := 19082, hrt := by decide, hc1 := Block73216.hc1928513, hpExp := Block73216.hpExp928513, ht := by decide },
  { original := ⟨73261, by norm_num⟩, p := 928547, hp := Block73216.hp928547, r := 157341, t := 493765, hrt := by decide, hc1 := Block73216.hc1928547, hpExp := Block73216.hpExp928547, ht := by decide },
  { original := ⟨73262, by norm_num⟩, p := 928559, hp := Block73216.hp928559, r := 177731, t := 122442, hrt := by decide, hc1 := Block73216.hc1928559, hpExp := Block73216.hpExp928559, ht := by decide },
  { original := ⟨73263, by norm_num⟩, p := 928561, hp := Block73216.hp928561, r := 474713, t := 188150, hrt := by decide, hc1 := Block73216.hc1928561, hpExp := Block73216.hpExp928561, ht := by decide },
  { original := ⟨73264, by norm_num⟩, p := 928607, hp := Block73216.hp928607, r := 891054, t := 694680, hrt := by decide, hc1 := Block73216.hc1928607, hpExp := Block73216.hpExp928607, ht := by decide },
  { original := ⟨73265, by norm_num⟩, p := 928619, hp := Block73216.hp928619, r := 697421, t := 226860, hrt := by decide, hc1 := Block73216.hc1928619, hpExp := Block73216.hpExp928619, ht := by decide },
  { original := ⟨73266, by norm_num⟩, p := 928621, hp := Block73216.hp928621, r := 249402, t := 698905, hrt := by decide, hc1 := Block73216.hc1928621, hpExp := Block73216.hpExp928621, ht := by decide },
  { original := ⟨73267, by norm_num⟩, p := 928637, hp := Block73216.hp928637, r := 11109, t := 158183, hrt := by decide, hc1 := Block73216.hc1928637, hpExp := Block73216.hpExp928637, ht := by decide },
  { original := ⟨73268, by norm_num⟩, p := 928643, hp := Block73216.hp928643, r := 917209, t := 599899, hrt := by decide, hc1 := Block73216.hc1928643, hpExp := Block73216.hpExp928643, ht := by decide },
  { original := ⟨73269, by norm_num⟩, p := 928651, hp := Block73216.hp928651, r := 237242, t := 340570, hrt := by decide, hc1 := Block73216.hc1928651, hpExp := Block73216.hpExp928651, ht := by decide },
  { original := ⟨73270, by norm_num⟩, p := 928651, hp := Block73216.hp928651, r := 598635, t := 175910, hrt := by decide, hc1 := Block73216.hc1928651, hpExp := Block73216.hpExp928651, ht := by decide },
  { original := ⟨73271, by norm_num⟩, p := 928651, hp := Block73216.hp928651, r := 732185, t := 412171, hrt := by decide, hc1 := Block73216.hc1928651, hpExp := Block73216.hpExp928651, ht := by decide },
  { original := ⟨73272, by norm_num⟩, p := 928679, hp := Block73216.hp928679, r := 263940, t := 352694, hrt := by decide, hc1 := Block73216.hc1928679, hpExp := Block73216.hpExp928679, ht := by decide },
  { original := ⟨73273, by norm_num⟩, p := 928679, hp := Block73216.hp928679, r := 406495, t := 570245, hrt := by decide, hc1 := Block73216.hc1928679, hpExp := Block73216.hpExp928679, ht := by decide },
  { original := ⟨73274, by norm_num⟩, p := 928679, hp := Block73216.hp928679, r := 566309, t := 5740, hrt := by decide, hc1 := Block73216.hc1928679, hpExp := Block73216.hpExp928679, ht := by decide },
  { original := ⟨73275, by norm_num⟩, p := 928699, hp := Block73216.hp928699, r := 489515, t := 102688, hrt := by decide, hc1 := Block73216.hc1928699, hpExp := Block73216.hpExp928699, ht := by decide },
  { original := ⟨73276, by norm_num⟩, p := 928699, hp := Block73216.hp928699, r := 686501, t := 35987, hrt := by decide, hc1 := Block73216.hc1928699, hpExp := Block73216.hpExp928699, ht := by decide },
  { original := ⟨73277, by norm_num⟩, p := 928699, hp := Block73216.hp928699, r := 713352, t := 790024, hrt := by decide, hc1 := Block73216.hc1928699, hpExp := Block73216.hpExp928699, ht := by decide },
  { original := ⟨73278, by norm_num⟩, p := 928703, hp := Block73216.hp928703, r := 552407, t := 691530, hrt := by decide, hc1 := Block73216.hc1928703, hpExp := Block73216.hpExp928703, ht := by decide },
  { original := ⟨73279, by norm_num⟩, p := 928769, hp := Block73216.hp928769, r := 486416, t := 437764, hrt := by decide, hc1 := Block73216.hc1928769, hpExp := Block73216.hpExp928769, ht := by decide },
  { original := ⟨73280, by norm_num⟩, p := 928771, hp := Block73216.hp928771, r := 599603, t := 595004, hrt := by decide, hc1 := Block73216.hc1928771, hpExp := Block73216.hpExp928771, ht := by decide },
  { original := ⟨73281, by norm_num⟩, p := 928787, hp := Block73216.hp928787, r := 554001, t := 430455, hrt := by decide, hc1 := Block73216.hc1928787, hpExp := Block73216.hpExp928787, ht := by decide },
  { original := ⟨73282, by norm_num⟩, p := 928799, hp := Block73216.hp928799, r := 22716, t := 875970, hrt := by decide, hc1 := Block73216.hc1928799, hpExp := Block73216.hpExp928799, ht := by decide },
  { original := ⟨73283, by norm_num⟩, p := 928799, hp := Block73216.hp928799, r := 723586, t := 264700, hrt := by decide, hc1 := Block73216.hc1928799, hpExp := Block73216.hpExp928799, ht := by decide },
  { original := ⟨73284, by norm_num⟩, p := 928799, hp := Block73216.hp928799, r := 816014, t := 716928, hrt := by decide, hc1 := Block73216.hc1928799, hpExp := Block73216.hpExp928799, ht := by decide },
  { original := ⟨73285, by norm_num⟩, p := 928817, hp := Block73216.hp928817, r := 857847, t := 340756, hrt := by decide, hc1 := Block73216.hc1928817, hpExp := Block73216.hpExp928817, ht := by decide },
  { original := ⟨73286, by norm_num⟩, p := 928849, hp := Block73216.hp928849, r := 318212, t := 330925, hrt := by decide, hc1 := Block73216.hc1928849, hpExp := Block73216.hpExp928849, ht := by decide },
  { original := ⟨73287, by norm_num⟩, p := 928849, hp := Block73216.hp928849, r := 437444, t := 380819, hrt := by decide, hc1 := Block73216.hc1928849, hpExp := Block73216.hpExp928849, ht := by decide },
  { original := ⟨73288, by norm_num⟩, p := 928849, hp := Block73216.hp928849, r := 467692, t := 217105, hrt := by decide, hc1 := Block73216.hc1928849, hpExp := Block73216.hpExp928849, ht := by decide },
  { original := ⟨73289, by norm_num⟩, p := 928859, hp := Block73216.hp928859, r := 837603, t := 893930, hrt := by decide, hc1 := Block73216.hc1928859, hpExp := Block73216.hpExp928859, ht := by decide },
  { original := ⟨73290, by norm_num⟩, p := 928871, hp := Block73216.hp928871, r := 240975, t := 193936, hrt := by decide, hc1 := Block73216.hc1928871, hpExp := Block73216.hpExp928871, ht := by decide },
  { original := ⟨73291, by norm_num⟩, p := 928933, hp := Block73216.hp928933, r := 86562, t := 465514, hrt := by decide, hc1 := Block73216.hc1928933, hpExp := Block73216.hpExp928933, ht := by decide },
  { original := ⟨73292, by norm_num⟩, p := 928979, hp := Block73216.hp928979, r := 727917, t := 688379, hrt := by decide, hc1 := Block73216.hc1928979, hpExp := Block73216.hpExp928979, ht := by decide },
  { original := ⟨73293, by norm_num⟩, p := 929003, hp := Block73216.hp929003, r := 882128, t := 315309, hrt := by decide, hc1 := Block73216.hc1929003, hpExp := Block73216.hpExp929003, ht := by decide },
  { original := ⟨73294, by norm_num⟩, p := 929011, hp := Block73216.hp929011, r := 318516, t := 802856, hrt := by decide, hc1 := Block73216.hc1929011, hpExp := Block73216.hpExp929011, ht := by decide },
  { original := ⟨73295, by norm_num⟩, p := 929011, hp := Block73216.hp929011, r := 649069, t := 397238, hrt := by decide, hc1 := Block73216.hc1929011, hpExp := Block73216.hpExp929011, ht := by decide },
  { original := ⟨73296, by norm_num⟩, p := 929011, hp := Block73216.hp929011, r := 896935, t := 657928, hrt := by decide, hc1 := Block73216.hc1929011, hpExp := Block73216.hpExp929011, ht := by decide },
  { original := ⟨73297, by norm_num⟩, p := 929029, hp := Block73216.hp929029, r := 236666, t := 659250, hrt := by decide, hc1 := Block73216.hc1929029, hpExp := Block73216.hpExp929029, ht := by decide },
  { original := ⟨73298, by norm_num⟩, p := 929057, hp := Block73216.hp929057, r := 222365, t := 554937, hrt := by decide, hc1 := Block73216.hc1929057, hpExp := Block73216.hpExp929057, ht := by decide },
  { original := ⟨73299, by norm_num⟩, p := 929059, hp := Block73216.hp929059, r := 574043, t := 168935, hrt := by decide, hc1 := Block73216.hc1929059, hpExp := Block73216.hpExp929059, ht := by decide },
  { original := ⟨73300, by norm_num⟩, p := 929063, hp := Block73216.hp929063, r := 502027, t := 794548, hrt := by decide, hc1 := Block73216.hc1929063, hpExp := Block73216.hpExp929063, ht := by decide },
  { original := ⟨73301, by norm_num⟩, p := 929077, hp := Block73216.hp929077, r := 820407, t := 71836, hrt := by decide, hc1 := Block73216.hc1929077, hpExp := Block73216.hpExp929077, ht := by decide },
  { original := ⟨73302, by norm_num⟩, p := 929141, hp := Block73216.hp929141, r := 53002, t := 177348, hrt := by decide, hc1 := Block73216.hc1929141, hpExp := Block73216.hpExp929141, ht := by decide },
  { original := ⟨73303, by norm_num⟩, p := 929141, hp := Block73216.hp929141, r := 179699, t := 782821, hrt := by decide, hc1 := Block73216.hc1929141, hpExp := Block73216.hpExp929141, ht := by decide },
  { original := ⟨73304, by norm_num⟩, p := 929141, hp := Block73216.hp929141, r := 366082, t := 898113, hrt := by decide, hc1 := Block73216.hc1929141, hpExp := Block73216.hpExp929141, ht := by decide },
  { original := ⟨73305, by norm_num⟩, p := 929153, hp := Block73216.hp929153, r := 214839, t := 605694, hrt := by decide, hc1 := Block73216.hc1929153, hpExp := Block73216.hpExp929153, ht := by decide },
  { original := ⟨73306, by norm_num⟩, p := 929161, hp := Block73216.hp929161, r := 738917, t := 462317, hrt := by decide, hc1 := Block73216.hc1929161, hpExp := Block73216.hpExp929161, ht := by decide },
  { original := ⟨73307, by norm_num⟩, p := 929171, hp := Block73216.hp929171, r := 8206, t := 276007, hrt := by decide, hc1 := Block73216.hc1929171, hpExp := Block73216.hpExp929171, ht := by decide },
  { original := ⟨73308, by norm_num⟩, p := 929171, hp := Block73216.hp929171, r := 494993, t := 410360, hrt := by decide, hc1 := Block73216.hc1929171, hpExp := Block73216.hpExp929171, ht := by decide },
  { original := ⟨73309, by norm_num⟩, p := 929171, hp := Block73216.hp929171, r := 598029, t := 242804, hrt := by decide, hc1 := Block73216.hc1929171, hpExp := Block73216.hpExp929171, ht := by decide },
  { original := ⟨73310, by norm_num⟩, p := 929197, hp := Block73216.hp929197, r := 656785, t := 517797, hrt := by decide, hc1 := Block73216.hc1929197, hpExp := Block73216.hpExp929197, ht := by decide },
  { original := ⟨73311, by norm_num⟩, p := 929209, hp := Block73216.hp929209, r := 317139, t := 846336, hrt := by decide, hc1 := Block73216.hc1929209, hpExp := Block73216.hpExp929209, ht := by decide },
  { original := ⟨73312, by norm_num⟩, p := 929239, hp := Block73216.hp929239, r := 131011, t := 141930, hrt := by decide, hc1 := Block73216.hc1929239, hpExp := Block73216.hpExp929239, ht := by decide },
  { original := ⟨73313, by norm_num⟩, p := 929239, hp := Block73216.hp929239, r := 717935, t := 161258, hrt := by decide, hc1 := Block73216.hc1929239, hpExp := Block73216.hpExp929239, ht := by decide },
  { original := ⟨73314, by norm_num⟩, p := 929239, hp := Block73216.hp929239, r := 769454, t := 626051, hrt := by decide, hc1 := Block73216.hc1929239, hpExp := Block73216.hpExp929239, ht := by decide },
  { original := ⟨73315, by norm_num⟩, p := 929251, hp := Block73216.hp929251, r := 202135, t := 72008, hrt := by decide, hc1 := Block73216.hc1929251, hpExp := Block73216.hpExp929251, ht := by decide },
  { original := ⟨73316, by norm_num⟩, p := 929251, hp := Block73216.hp929251, r := 277180, t := 43179, hrt := by decide, hc1 := Block73216.hc1929251, hpExp := Block73216.hpExp929251, ht := by decide },
  { original := ⟨73317, by norm_num⟩, p := 929251, hp := Block73216.hp929251, r := 335471, t := 814064, hrt := by decide, hc1 := Block73216.hc1929251, hpExp := Block73216.hpExp929251, ht := by decide },
  { original := ⟨73318, by norm_num⟩, p := 929261, hp := Block73216.hp929261, r := 185451, t := 225405, hrt := by decide, hc1 := Block73216.hc1929261, hpExp := Block73216.hpExp929261, ht := by decide },
  { original := ⟨73319, by norm_num⟩, p := 929293, hp := Block73216.hp929293, r := 775582, t := 13141, hrt := by decide, hc1 := Block73216.hc1929293, hpExp := Block73216.hpExp929293, ht := by decide },
  { original := ⟨73320, by norm_num⟩, p := 929311, hp := Block73216.hp929311, r := 884824, t := 63144, hrt := by decide, hc1 := Block73216.hc1929311, hpExp := Block73216.hpExp929311, ht := by decide },
  { original := ⟨73321, by norm_num⟩, p := 929323, hp := Block73216.hp929323, r := 264846, t := 113696, hrt := by decide, hc1 := Block73216.hc1929323, hpExp := Block73216.hpExp929323, ht := by decide },
  { original := ⟨73322, by norm_num⟩, p := 929381, hp := Block73216.hp929381, r := 700277, t := 234134, hrt := by decide, hc1 := Block73216.hc1929381, hpExp := Block73216.hpExp929381, ht := by decide },
  { original := ⟨73323, by norm_num⟩, p := 929389, hp := Block73216.hp929389, r := 36211, t := 90078, hrt := by decide, hc1 := Block73216.hc1929389, hpExp := Block73216.hpExp929389, ht := by decide },
  { original := ⟨73324, by norm_num⟩, p := 929399, hp := Block73216.hp929399, r := 72585, t := 419965, hrt := by decide, hc1 := Block73216.hc1929399, hpExp := Block73216.hpExp929399, ht := by decide },
  { original := ⟨73325, by norm_num⟩, p := 929417, hp := Block73216.hp929417, r := 134948, t := 800256, hrt := by decide, hc1 := Block73216.hc1929417, hpExp := Block73216.hpExp929417, ht := by decide },
  { original := ⟨73326, by norm_num⟩, p := 929419, hp := Block73216.hp929419, r := 193102, t := 61202, hrt := by decide, hc1 := Block73216.hc1929419, hpExp := Block73216.hpExp929419, ht := by decide },
  { original := ⟨73327, by norm_num⟩, p := 929431, hp := Block73216.hp929431, r := 409691, t := 798433, hrt := by decide, hc1 := Block73216.hc1929431, hpExp := Block73216.hpExp929431, ht := by decide },
  { original := ⟨73328, by norm_num⟩, p := 929459, hp := Block73216.hp929459, r := 351843, t := 731962, hrt := by decide, hc1 := Block73216.hc1929459, hpExp := Block73216.hpExp929459, ht := by decide },
  { original := ⟨73329, by norm_num⟩, p := 929497, hp := Block73216.hp929497, r := 92547, t := 549211, hrt := by decide, hc1 := Block73216.hc1929497, hpExp := Block73216.hpExp929497, ht := by decide },
  { original := ⟨73330, by norm_num⟩, p := 929497, hp := Block73216.hp929497, r := 146924, t := 868787, hrt := by decide, hc1 := Block73216.hc1929497, hpExp := Block73216.hpExp929497, ht := by decide },
  { original := ⟨73331, by norm_num⟩, p := 929497, hp := Block73216.hp929497, r := 253948, t := 440996, hrt := by decide, hc1 := Block73216.hc1929497, hpExp := Block73216.hpExp929497, ht := by decide },
  { original := ⟨73332, by norm_num⟩, p := 929507, hp := Block73216.hp929507, r := 496464, t := 919302, hrt := by decide, hc1 := Block73216.hc1929507, hpExp := Block73216.hpExp929507, ht := by decide },
  { original := ⟨73333, by norm_num⟩, p := 929549, hp := Block73216.hp929549, r := 123877, t := 49769, hrt := by decide, hc1 := Block73216.hc1929549, hpExp := Block73216.hpExp929549, ht := by decide },
  { original := ⟨73334, by norm_num⟩, p := 929557, hp := Block73216.hp929557, r := 372834, t := 510678, hrt := by decide, hc1 := Block73216.hc1929557, hpExp := Block73216.hpExp929557, ht := by decide },
  { original := ⟨73335, by norm_num⟩, p := 929557, hp := Block73216.hp929557, r := 465866, t := 608482, hrt := by decide, hc1 := Block73216.hc1929557, hpExp := Block73216.hpExp929557, ht := by decide },
  { original := ⟨73336, by norm_num⟩, p := 929557, hp := Block73216.hp929557, r := 776637, t := 739954, hrt := by decide, hc1 := Block73216.hc1929557, hpExp := Block73216.hpExp929557, ht := by decide },
  { original := ⟨73337, by norm_num⟩, p := 929561, hp := Block73216.hp929561, r := 566887, t := 230740, hrt := by decide, hc1 := Block73216.hc1929561, hpExp := Block73216.hpExp929561, ht := by decide },
  { original := ⟨73338, by norm_num⟩, p := 929587, hp := Block73216.hp929587, r := 922626, t := 208976, hrt := by decide, hc1 := Block73216.hc1929587, hpExp := Block73216.hpExp929587, ht := by decide },
  { original := ⟨73339, by norm_num⟩, p := 929609, hp := Block73216.hp929609, r := 42499, t := 376593, hrt := by decide, hc1 := Block73216.hc1929609, hpExp := Block73216.hpExp929609, ht := by decide },
  { original := ⟨73340, by norm_num⟩, p := 929623, hp := Block73216.hp929623, r := 84498, t := 886978, hrt := by decide, hc1 := Block73216.hc1929623, hpExp := Block73216.hpExp929623, ht := by decide },
  { original := ⟨73341, by norm_num⟩, p := 929623, hp := Block73216.hp929623, r := 134645, t := 237914, hrt := by decide, hc1 := Block73216.hc1929623, hpExp := Block73216.hpExp929623, ht := by decide },
  { original := ⟨73342, by norm_num⟩, p := 929623, hp := Block73216.hp929623, r := 299681, t := 734354, hrt := by decide, hc1 := Block73216.hc1929623, hpExp := Block73216.hpExp929623, ht := by decide },
  { original := ⟨73343, by norm_num⟩, p := 929639, hp := Block73216.hp929639, r := 518359, t := 196296, hrt := by decide, hc1 := Block73216.hc1929639, hpExp := Block73216.hpExp929639, ht := by decide },
  { original := ⟨73344, by norm_num⟩, p := 929647, hp := Block73216.hp929647, r := 854829, t := 492170, hrt := by decide, hc1 := Block73216.hc1929647, hpExp := Block73216.hpExp929647, ht := by decide },
  { original := ⟨73345, by norm_num⟩, p := 929671, hp := Block73216.hp929671, r := 190595, t := 156681, hrt := by decide, hc1 := Block73216.hc1929671, hpExp := Block73216.hpExp929671, ht := by decide },
  { original := ⟨73346, by norm_num⟩, p := 929693, hp := Block73216.hp929693, r := 898412, t := 821285, hrt := by decide, hc1 := Block73216.hc1929693, hpExp := Block73216.hpExp929693, ht := by decide },
  { original := ⟨73347, by norm_num⟩, p := 929737, hp := Block73216.hp929737, r := 148309, t := 132702, hrt := by decide, hc1 := Block73216.hc1929737, hpExp := Block73216.hpExp929737, ht := by decide },
  { original := ⟨73348, by norm_num⟩, p := 929777, hp := Block73216.hp929777, r := 393399, t := 2633, hrt := by decide, hc1 := Block73216.hc1929777, hpExp := Block73216.hpExp929777, ht := by decide },
  { original := ⟨73349, by norm_num⟩, p := 929791, hp := Block73216.hp929791, r := 568446, t := 759764, hrt := by decide, hc1 := Block73216.hc1929791, hpExp := Block73216.hpExp929791, ht := by decide },
  { original := ⟨73350, by norm_num⟩, p := 929807, hp := Block73216.hp929807, r := 329037, t := 847616, hrt := by decide, hc1 := Block73216.hc1929807, hpExp := Block73216.hpExp929807, ht := by decide },
  { original := ⟨73351, by norm_num⟩, p := 929809, hp := Block73216.hp929809, r := 53160, t := 154031, hrt := by decide, hc1 := Block73216.hc1929809, hpExp := Block73216.hpExp929809, ht := by decide },
  { original := ⟨73352, by norm_num⟩, p := 929843, hp := Block73216.hp929843, r := 723779, t := 564577, hrt := by decide, hc1 := Block73216.hc1929843, hpExp := Block73216.hpExp929843, ht := by decide },
  { original := ⟨73353, by norm_num⟩, p := 929861, hp := Block73216.hp929861, r := 489077, t := 416473, hrt := by decide, hc1 := Block73216.hc1929861, hpExp := Block73216.hpExp929861, ht := by decide },
  { original := ⟨73354, by norm_num⟩, p := 929869, hp := Block73216.hp929869, r := 41914, t := 650929, hrt := by decide, hc1 := Block73216.hc1929869, hpExp := Block73216.hpExp929869, ht := by decide },
  { original := ⟨73355, by norm_num⟩, p := 929869, hp := Block73216.hp929869, r := 816790, t := 682021, hrt := by decide, hc1 := Block73216.hc1929869, hpExp := Block73216.hpExp929869, ht := by decide },
  { original := ⟨73356, by norm_num⟩, p := 929869, hp := Block73216.hp929869, r := 904048, t := 526788, hrt := by decide, hc1 := Block73216.hc1929869, hpExp := Block73216.hpExp929869, ht := by decide },
  { original := ⟨73357, by norm_num⟩, p := 929881, hp := Block73216.hp929881, r := 172198, t := 394639, hrt := by decide, hc1 := Block73216.hc1929881, hpExp := Block73216.hpExp929881, ht := by decide },
  { original := ⟨73358, by norm_num⟩, p := 929881, hp := Block73216.hp929881, r := 428027, t := 367330, hrt := by decide, hc1 := Block73216.hc1929881, hpExp := Block73216.hpExp929881, ht := by decide },
  { original := ⟨73359, by norm_num⟩, p := 929881, hp := Block73216.hp929881, r := 823689, t := 167912, hrt := by decide, hc1 := Block73216.hc1929881, hpExp := Block73216.hpExp929881, ht := by decide },
  { original := ⟨73360, by norm_num⟩, p := 929897, hp := Block73216.hp929897, r := 7242, t := 873055, hrt := by decide, hc1 := Block73216.hc1929897, hpExp := Block73216.hpExp929897, ht := by decide },
  { original := ⟨73361, by norm_num⟩, p := 929953, hp := Block73216.hp929953, r := 715490, t := 759449, hrt := by decide, hc1 := Block73216.hc1929953, hpExp := Block73216.hpExp929953, ht := by decide },
  { original := ⟨73362, by norm_num⟩, p := 929963, hp := Block73216.hp929963, r := 387602, t := 855624, hrt := by decide, hc1 := Block73216.hc1929963, hpExp := Block73216.hpExp929963, ht := by decide },
  { original := ⟨73363, by norm_num⟩, p := 929977, hp := Block73216.hp929977, r := 256515, t := 564816, hrt := by decide, hc1 := Block73216.hc1929977, hpExp := Block73216.hpExp929977, ht := by decide },
  { original := ⟨73364, by norm_num⟩, p := 929977, hp := Block73216.hp929977, r := 375411, t := 406724, hrt := by decide, hc1 := Block73216.hc1929977, hpExp := Block73216.hpExp929977, ht := by decide },
  { original := ⟨73365, by norm_num⟩, p := 929977, hp := Block73216.hp929977, r := 845804, t := 888414, hrt := by decide, hc1 := Block73216.hc1929977, hpExp := Block73216.hpExp929977, ht := by decide },
  { original := ⟨73366, by norm_num⟩, p := 930011, hp := Block73216.hp930011, r := 269285, t := 442972, hrt := by decide, hc1 := Block73216.hc1930011, hpExp := Block73216.hpExp930011, ht := by decide },
  { original := ⟨73367, by norm_num⟩, p := 930043, hp := Block73216.hp930043, r := 706427, t := 710277, hrt := by decide, hc1 := Block73216.hc1930043, hpExp := Block73216.hpExp930043, ht := by decide },
  { original := ⟨73368, by norm_num⟩, p := 930071, hp := Block73216.hp930071, r := 182106, t := 420971, hrt := by decide, hc1 := Block73216.hc1930071, hpExp := Block73216.hpExp930071, ht := by decide },
  { original := ⟨73369, by norm_num⟩, p := 930071, hp := Block73216.hp930071, r := 278081, t := 812487, hrt := by decide, hc1 := Block73216.hc1930071, hpExp := Block73216.hpExp930071, ht := by decide },
  { original := ⟨73370, by norm_num⟩, p := 930071, hp := Block73216.hp930071, r := 433048, t := 626684, hrt := by decide, hc1 := Block73216.hc1930071, hpExp := Block73216.hpExp930071, ht := by decide },
  { original := ⟨73371, by norm_num⟩, p := 930073, hp := Block73216.hp930073, r := 104434, t := 567475, hrt := by decide, hc1 := Block73216.hc1930073, hpExp := Block73216.hpExp930073, ht := by decide },
  { original := ⟨73372, by norm_num⟩, p := 930077, hp := Block73216.hp930077, r := 210402, t := 492600, hrt := by decide, hc1 := Block73216.hc1930077, hpExp := Block73216.hpExp930077, ht := by decide },
  { original := ⟨73373, by norm_num⟩, p := 930079, hp := Block73216.hp930079, r := 561729, t := 499136, hrt := by decide, hc1 := Block73216.hc1930079, hpExp := Block73216.hpExp930079, ht := by decide },
  { original := ⟨73374, by norm_num⟩, p := 930079, hp := Block73216.hp930079, r := 605474, t := 742313, hrt := by decide, hc1 := Block73216.hc1930079, hpExp := Block73216.hpExp930079, ht := by decide },
  { original := ⟨73375, by norm_num⟩, p := 930079, hp := Block73216.hp930079, r := 737447, t := 618709, hrt := by decide, hc1 := Block73216.hc1930079, hpExp := Block73216.hpExp930079, ht := by decide },
  { original := ⟨73376, by norm_num⟩, p := 930089, hp := Block73216.hp930089, r := 438032, t := 719110, hrt := by decide, hc1 := Block73216.hc1930089, hpExp := Block73216.hpExp930089, ht := by decide },
  { original := ⟨73377, by norm_num⟩, p := 930101, hp := Block73216.hp930101, r := 338373, t := 123984, hrt := by decide, hc1 := Block73216.hc1930101, hpExp := Block73216.hpExp930101, ht := by decide },
  { original := ⟨73378, by norm_num⟩, p := 930113, hp := Block73216.hp930113, r := 561188, t := 751718, hrt := by decide, hc1 := Block73216.hc1930113, hpExp := Block73216.hpExp930113, ht := by decide },
  { original := ⟨73379, by norm_num⟩, p := 930173, hp := Block73216.hp930173, r := 53631, t := 877172, hrt := by decide, hc1 := Block73216.hc1930173, hpExp := Block73216.hpExp930173, ht := by decide },
  { original := ⟨73380, by norm_num⟩, p := 930173, hp := Block73216.hp930173, r := 131092, t := 891865, hrt := by decide, hc1 := Block73216.hc1930173, hpExp := Block73216.hpExp930173, ht := by decide },
  { original := ⟨73381, by norm_num⟩, p := 930173, hp := Block73216.hp930173, r := 885016, t := 91309, hrt := by decide, hc1 := Block73216.hc1930173, hpExp := Block73216.hpExp930173, ht := by decide },
  { original := ⟨73382, by norm_num⟩, p := 930179, hp := Block73216.hp930179, r := 213919, t := 41871, hrt := by decide, hc1 := Block73216.hc1930179, hpExp := Block73216.hpExp930179, ht := by decide },
  { original := ⟨73383, by norm_num⟩, p := 930187, hp := Block73216.hp930187, r := 351989, t := 94163, hrt := by decide, hc1 := Block73216.hc1930187, hpExp := Block73216.hpExp930187, ht := by decide },
  { original := ⟨73384, by norm_num⟩, p := 930191, hp := Block73216.hp930191, r := 648107, t := 542609, hrt := by decide, hc1 := Block73216.hc1930191, hpExp := Block73216.hpExp930191, ht := by decide },
  { original := ⟨73385, by norm_num⟩, p := 930199, hp := Block73216.hp930199, r := 628228, t := 511979, hrt := by decide, hc1 := Block73216.hc1930199, hpExp := Block73216.hpExp930199, ht := by decide },
  { original := ⟨73386, by norm_num⟩, p := 930211, hp := Block73216.hp930211, r := 256299, t := 219054, hrt := by decide, hc1 := Block73216.hc1930211, hpExp := Block73216.hpExp930211, ht := by decide },
  { original := ⟨73387, by norm_num⟩, p := 930229, hp := Block73216.hp930229, r := 719340, t := 204276, hrt := by decide, hc1 := Block73216.hc1930229, hpExp := Block73216.hpExp930229, ht := by decide },
  { original := ⟨73388, by norm_num⟩, p := 930269, hp := Block73216.hp930269, r := 880272, t := 33815, hrt := by decide, hc1 := Block73216.hc1930269, hpExp := Block73216.hpExp930269, ht := by decide },
  { original := ⟨73389, by norm_num⟩, p := 930277, hp := Block73216.hp930277, r := 769375, t := 465370, hrt := by decide, hc1 := Block73216.hc1930277, hpExp := Block73216.hpExp930277, ht := by decide },
  { original := ⟨73390, by norm_num⟩, p := 930287, hp := Block73216.hp930287, r := 11083, t := 114111, hrt := by decide, hc1 := Block73216.hc1930287, hpExp := Block73216.hpExp930287, ht := by decide },
  { original := ⟨73391, by norm_num⟩, p := 930287, hp := Block73216.hp930287, r := 431411, t := 453319, hrt := by decide, hc1 := Block73216.hc1930287, hpExp := Block73216.hpExp930287, ht := by decide },
  { original := ⟨73392, by norm_num⟩, p := 930287, hp := Block73216.hp930287, r := 752876, t := 362857, hrt := by decide, hc1 := Block73216.hc1930287, hpExp := Block73216.hpExp930287, ht := by decide },
  { original := ⟨73393, by norm_num⟩, p := 930337, hp := Block73216.hp930337, r := 691013, t := 497013, hrt := by decide, hc1 := Block73216.hc1930337, hpExp := Block73216.hpExp930337, ht := by decide },
  { original := ⟨73394, by norm_num⟩, p := 930379, hp := Block73216.hp930379, r := 594634, t := 636549, hrt := by decide, hc1 := Block73216.hc1930379, hpExp := Block73216.hpExp930379, ht := by decide },
  { original := ⟨73395, by norm_num⟩, p := 930379, hp := Block73216.hp930379, r := 692806, t := 63861, hrt := by decide, hc1 := Block73216.hc1930379, hpExp := Block73216.hpExp930379, ht := by decide },
  { original := ⟨73396, by norm_num⟩, p := 930379, hp := Block73216.hp930379, r := 708078, t := 229969, hrt := by decide, hc1 := Block73216.hc1930379, hpExp := Block73216.hpExp930379, ht := by decide },
  { original := ⟨73397, by norm_num⟩, p := 930389, hp := Block73216.hp930389, r := 686231, t := 767457, hrt := by decide, hc1 := Block73216.hc1930389, hpExp := Block73216.hpExp930389, ht := by decide },
  { original := ⟨73398, by norm_num⟩, p := 930437, hp := Block73216.hp930437, r := 728950, t := 608761, hrt := by decide, hc1 := Block73216.hc1930437, hpExp := Block73216.hpExp930437, ht := by decide },
  { original := ⟨73399, by norm_num⟩, p := 930469, hp := Block73216.hp930469, r := 628325, t := 126828, hrt := by decide, hc1 := Block73216.hc1930469, hpExp := Block73216.hpExp930469, ht := by decide },
  { original := ⟨73400, by norm_num⟩, p := 930481, hp := Block73216.hp930481, r := 222833, t := 895184, hrt := by decide, hc1 := Block73216.hc1930481, hpExp := Block73216.hpExp930481, ht := by decide },
  { original := ⟨73401, by norm_num⟩, p := 930499, hp := Block73216.hp930499, r := 836607, t := 652138, hrt := by decide, hc1 := Block73216.hc1930499, hpExp := Block73216.hpExp930499, ht := by decide },
  { original := ⟨73402, by norm_num⟩, p := 930509, hp := Block73216.hp930509, r := 666042, t := 364649, hrt := by decide, hc1 := Block73216.hc1930509, hpExp := Block73216.hpExp930509, ht := by decide },
  { original := ⟨73403, by norm_num⟩, p := 930551, hp := Block73216.hp930551, r := 156477, t := 702449, hrt := by decide, hc1 := Block73216.hc1930551, hpExp := Block73216.hpExp930551, ht := by decide },
  { original := ⟨73404, by norm_num⟩, p := 930571, hp := Block73216.hp930571, r := 465765, t := 456384, hrt := by decide, hc1 := Block73216.hc1930571, hpExp := Block73216.hpExp930571, ht := by decide },
  { original := ⟨73405, by norm_num⟩, p := 930583, hp := Block73216.hp930583, r := 560523, t := 400581, hrt := by decide, hc1 := Block73216.hc1930583, hpExp := Block73216.hpExp930583, ht := by decide },
  { original := ⟨73406, by norm_num⟩, p := 930617, hp := Block73216.hp930617, r := 452334, t := 187312, hrt := by decide, hc1 := Block73216.hc1930617, hpExp := Block73216.hpExp930617, ht := by decide },
  { original := ⟨73407, by norm_num⟩, p := 930637, hp := Block73216.hp930637, r := 303471, t := 102246, hrt := by decide, hc1 := Block73216.hc1930637, hpExp := Block73216.hpExp930637, ht := by decide },
  { original := ⟨73408, by norm_num⟩, p := 930637, hp := Block73216.hp930637, r := 509826, t := 569885, hrt := by decide, hc1 := Block73216.hc1930637, hpExp := Block73216.hpExp930637, ht := by decide },
  { original := ⟨73409, by norm_num⟩, p := 930637, hp := Block73216.hp930637, r := 630666, t := 258506, hrt := by decide, hc1 := Block73216.hc1930637, hpExp := Block73216.hpExp930637, ht := by decide },
  { original := ⟨73410, by norm_num⟩, p := 930653, hp := Block73216.hp930653, r := 346265, t := 42071, hrt := by decide, hc1 := Block73216.hc1930653, hpExp := Block73216.hpExp930653, ht := by decide },
  { original := ⟨73411, by norm_num⟩, p := 930653, hp := Block73216.hp930653, r := 389644, t := 879790, hrt := by decide, hc1 := Block73216.hc1930653, hpExp := Block73216.hpExp930653, ht := by decide },
  { original := ⟨73412, by norm_num⟩, p := 930653, hp := Block73216.hp930653, r := 727745, t := 8792, hrt := by decide, hc1 := Block73216.hc1930653, hpExp := Block73216.hpExp930653, ht := by decide },
  { original := ⟨73413, by norm_num⟩, p := 930667, hp := Block73216.hp930667, r := 13574, t := 506189, hrt := by decide, hc1 := Block73216.hc1930667, hpExp := Block73216.hpExp930667, ht := by decide },
  { original := ⟨73414, by norm_num⟩, p := 930667, hp := Block73216.hp930667, r := 15650, t := 109964, hrt := by decide, hc1 := Block73216.hc1930667, hpExp := Block73216.hpExp930667, ht := by decide },
  { original := ⟨73415, by norm_num⟩, p := 930667, hp := Block73216.hp930667, r := 430322, t := 314514, hrt := by decide, hc1 := Block73216.hc1930667, hpExp := Block73216.hpExp930667, ht := by decide },
  { original := ⟨73416, by norm_num⟩, p := 930689, hp := Block73216.hp930689, r := 130418, t := 476011, hrt := by decide, hc1 := Block73216.hc1930689, hpExp := Block73216.hpExp930689, ht := by decide },
  { original := ⟨73417, by norm_num⟩, p := 930719, hp := Block73216.hp930719, r := 773367, t := 714706, hrt := by decide, hc1 := Block73216.hc1930719, hpExp := Block73216.hpExp930719, ht := by decide },
  { original := ⟨73418, by norm_num⟩, p := 930737, hp := Block73216.hp930737, r := 65460, t := 404920, hrt := by decide, hc1 := Block73216.hc1930737, hpExp := Block73216.hpExp930737, ht := by decide },
  { original := ⟨73419, by norm_num⟩, p := 930749, hp := Block73216.hp930749, r := 665006, t := 672747, hrt := by decide, hc1 := Block73216.hc1930749, hpExp := Block73216.hpExp930749, ht := by decide },
  { original := ⟨73420, by norm_num⟩, p := 930773, hp := Block73216.hp930773, r := 629198, t := 73528, hrt := by decide, hc1 := Block73216.hc1930773, hpExp := Block73216.hpExp930773, ht := by decide },
  { original := ⟨73421, by norm_num⟩, p := 930773, hp := Block73216.hp930773, r := 848196, t := 688531, hrt := by decide, hc1 := Block73216.hc1930773, hpExp := Block73216.hpExp930773, ht := by decide },
  { original := ⟨73422, by norm_num⟩, p := 930773, hp := Block73216.hp930773, r := 905450, t := 168714, hrt := by decide, hc1 := Block73216.hc1930773, hpExp := Block73216.hpExp930773, ht := by decide },
  { original := ⟨73423, by norm_num⟩, p := 930779, hp := Block73216.hp930779, r := 702383, t := 62711, hrt := by decide, hc1 := Block73216.hc1930779, hpExp := Block73216.hpExp930779, ht := by decide },
  { original := ⟨73424, by norm_num⟩, p := 930817, hp := Block73216.hp930817, r := 158120, t := 652402, hrt := by decide, hc1 := Block73216.hc1930817, hpExp := Block73216.hpExp930817, ht := by decide },
  { original := ⟨73425, by norm_num⟩, p := 930817, hp := Block73216.hp930817, r := 166371, t := 745003, hrt := by decide, hc1 := Block73216.hc1930817, hpExp := Block73216.hpExp930817, ht := by decide },
  { original := ⟨73426, by norm_num⟩, p := 930817, hp := Block73216.hp930817, r := 679613, t := 464229, hrt := by decide, hc1 := Block73216.hc1930817, hpExp := Block73216.hpExp930817, ht := by decide },
  { original := ⟨73427, by norm_num⟩, p := 930841, hp := Block73216.hp930841, r := 524255, t := 814067, hrt := by decide, hc1 := Block73216.hc1930841, hpExp := Block73216.hpExp930841, ht := by decide },
  { original := ⟨73428, by norm_num⟩, p := 930859, hp := Block73216.hp930859, r := 4230, t := 371332, hrt := by decide, hc1 := Block73216.hc1930859, hpExp := Block73216.hpExp930859, ht := by decide },
  { original := ⟨73429, by norm_num⟩, p := 930863, hp := Block73216.hp930863, r := 110150, t := 914631, hrt := by decide, hc1 := Block73216.hc1930863, hpExp := Block73216.hpExp930863, ht := by decide },
  { original := ⟨73430, by norm_num⟩, p := 930863, hp := Block73216.hp930863, r := 126612, t := 194364, hrt := by decide, hc1 := Block73216.hc1930863, hpExp := Block73216.hpExp930863, ht := by decide },
  { original := ⟨73431, by norm_num⟩, p := 930863, hp := Block73216.hp930863, r := 573331, t := 752731, hrt := by decide, hc1 := Block73216.hc1930863, hpExp := Block73216.hpExp930863, ht := by decide },
  { original := ⟨73432, by norm_num⟩, p := 930889, hp := Block73216.hp930889, r := 210073, t := 551632, hrt := by decide, hc1 := Block73216.hc1930889, hpExp := Block73216.hpExp930889, ht := by decide },
  { original := ⟨73433, by norm_num⟩, p := 930931, hp := Block73216.hp930931, r := 670587, t := 893261, hrt := by decide, hc1 := Block73216.hc1930931, hpExp := Block73216.hpExp930931, ht := by decide },
  { original := ⟨73434, by norm_num⟩, p := 930973, hp := Block73216.hp930973, r := 800487, t := 461526, hrt := by decide, hc1 := Block73216.hc1930973, hpExp := Block73216.hpExp930973, ht := by decide },
  { original := ⟨73435, by norm_num⟩, p := 930977, hp := Block73216.hp930977, r := 928502, t := 343634, hrt := by decide, hc1 := Block73216.hc1930977, hpExp := Block73216.hpExp930977, ht := by decide },
  { original := ⟨73436, by norm_num⟩, p := 930989, hp := Block73216.hp930989, r := 374775, t := 656783, hrt := by decide, hc1 := Block73216.hc1930989, hpExp := Block73216.hpExp930989, ht := by decide },
  { original := ⟨73437, by norm_num⟩, p := 930991, hp := Block73216.hp930991, r := 591913, t := 49050, hrt := by decide, hc1 := Block73216.hc1930991, hpExp := Block73216.hpExp930991, ht := by decide },
  { original := ⟨73438, by norm_num⟩, p := 931067, hp := Block73216.hp931067, r := 50998, t := 162026, hrt := by decide, hc1 := Block73216.hc1931067, hpExp := Block73216.hpExp931067, ht := by decide },
  { original := ⟨73439, by norm_num⟩, p := 931087, hp := Block73216.hp931087, r := 676968, t := 441219, hrt := by decide, hc1 := Block73216.hc1931087, hpExp := Block73216.hpExp931087, ht := by decide },
  { original := ⟨73440, by norm_num⟩, p := 931097, hp := Block73216.hp931097, r := 503475, t := 368198, hrt := by decide, hc1 := Block73216.hc1931097, hpExp := Block73216.hpExp931097, ht := by decide },
  { original := ⟨73441, by norm_num⟩, p := 931123, hp := Block73216.hp931123, r := 522908, t := 351827, hrt := by decide, hc1 := Block73216.hc1931123, hpExp := Block73216.hpExp931123, ht := by decide },
  { original := ⟨73442, by norm_num⟩, p := 931127, hp := Block73216.hp931127, r := 840216, t := 191832, hrt := by decide, hc1 := Block73216.hc1931127, hpExp := Block73216.hpExp931127, ht := by decide },
  { original := ⟨73443, by norm_num⟩, p := 931153, hp := Block73216.hp931153, r := 396024, t := 721737, hrt := by decide, hc1 := Block73216.hc1931153, hpExp := Block73216.hpExp931153, ht := by decide },
  { original := ⟨73444, by norm_num⟩, p := 931153, hp := Block73216.hp931153, r := 583426, t := 821652, hrt := by decide, hc1 := Block73216.hc1931153, hpExp := Block73216.hpExp931153, ht := by decide },
  { original := ⟨73445, by norm_num⟩, p := 931153, hp := Block73216.hp931153, r := 841114, t := 318917, hrt := by decide, hc1 := Block73216.hc1931153, hpExp := Block73216.hpExp931153, ht := by decide },
  { original := ⟨73446, by norm_num⟩, p := 931163, hp := Block73216.hp931163, r := 808692, t := 757779, hrt := by decide, hc1 := Block73216.hc1931163, hpExp := Block73216.hpExp931163, ht := by decide },
  { original := ⟨73447, by norm_num⟩, p := 931169, hp := Block73216.hp931169, r := 593614, t := 864064, hrt := by decide, hc1 := Block73216.hc1931169, hpExp := Block73216.hpExp931169, ht := by decide },
  { original := ⟨73448, by norm_num⟩, p := 931193, hp := Block73216.hp931193, r := 757176, t := 589506, hrt := by decide, hc1 := Block73216.hc1931193, hpExp := Block73216.hpExp931193, ht := by decide },
  { original := ⟨73449, by norm_num⟩, p := 931213, hp := Block73216.hp931213, r := 254763, t := 56966, hrt := by decide, hc1 := Block73216.hc1931213, hpExp := Block73216.hpExp931213, ht := by decide },
  { original := ⟨73450, by norm_num⟩, p := 931213, hp := Block73216.hp931213, r := 578430, t := 74366, hrt := by decide, hc1 := Block73216.hc1931213, hpExp := Block73216.hpExp931213, ht := by decide },
  { original := ⟨73451, by norm_num⟩, p := 931213, hp := Block73216.hp931213, r := 893457, t := 799881, hrt := by decide, hc1 := Block73216.hc1931213, hpExp := Block73216.hpExp931213, ht := by decide },
  { original := ⟨73452, by norm_num⟩, p := 931267, hp := Block73216.hp931267, r := 411028, t := 651402, hrt := by decide, hc1 := Block73216.hc1931267, hpExp := Block73216.hpExp931267, ht := by decide },
  { original := ⟨73453, by norm_num⟩, p := 931289, hp := Block73216.hp931289, r := 696366, t := 831238, hrt := by decide, hc1 := Block73216.hc1931289, hpExp := Block73216.hpExp931289, ht := by decide },
  { original := ⟨73454, by norm_num⟩, p := 931303, hp := Block73216.hp931303, r := 909673, t := 797758, hrt := by decide, hc1 := Block73216.hc1931303, hpExp := Block73216.hpExp931303, ht := by decide },
  { original := ⟨73455, by norm_num⟩, p := 931309, hp := Block73216.hp931309, r := 227272, t := 348363, hrt := by decide, hc1 := Block73216.hc1931309, hpExp := Block73216.hpExp931309, ht := by decide },
  { original := ⟨73456, by norm_num⟩, p := 931313, hp := Block73216.hp931313, r := 110919, t := 846610, hrt := by decide, hc1 := Block73216.hc1931313, hpExp := Block73216.hpExp931313, ht := by decide },
  { original := ⟨73457, by norm_num⟩, p := 931313, hp := Block73216.hp931313, r := 299637, t := 314536, hrt := by decide, hc1 := Block73216.hc1931313, hpExp := Block73216.hpExp931313, ht := by decide },
  { original := ⟨73458, by norm_num⟩, p := 931313, hp := Block73216.hp931313, r := 562061, t := 701480, hrt := by decide, hc1 := Block73216.hc1931313, hpExp := Block73216.hpExp931313, ht := by decide },
  { original := ⟨73459, by norm_num⟩, p := 931319, hp := Block73216.hp931319, r := 437617, t := 41471, hrt := by decide, hc1 := Block73216.hc1931319, hpExp := Block73216.hpExp931319, ht := by decide },
  { original := ⟨73460, by norm_num⟩, p := 931351, hp := Block73216.hp931351, r := 608161, t := 546864, hrt := by decide, hc1 := Block73216.hc1931351, hpExp := Block73216.hpExp931351, ht := by decide },
  { original := ⟨73461, by norm_num⟩, p := 931363, hp := Block73216.hp931363, r := 803536, t := 167784, hrt := by decide, hc1 := Block73216.hc1931363, hpExp := Block73216.hpExp931363, ht := by decide },
  { original := ⟨73462, by norm_num⟩, p := 931417, hp := Block73216.hp931417, r := 379223, t := 139307, hrt := by decide, hc1 := Block73216.hc1931417, hpExp := Block73216.hpExp931417, ht := by decide },
  { original := ⟨73463, by norm_num⟩, p := 931417, hp := Block73216.hp931417, r := 643463, t := 318958, hrt := by decide, hc1 := Block73216.hc1931417, hpExp := Block73216.hpExp931417, ht := by decide },
  { original := ⟨73464, by norm_num⟩, p := 931417, hp := Block73216.hp931417, r := 897152, t := 473152, hrt := by decide, hc1 := Block73216.hc1931417, hpExp := Block73216.hpExp931417, ht := by decide },
  { original := ⟨73465, by norm_num⟩, p := 931421, hp := Block73216.hp931421, r := 804568, t := 846704, hrt := by decide, hc1 := Block73216.hc1931421, hpExp := Block73216.hpExp931421, ht := by decide },
  { original := ⟨73466, by norm_num⟩, p := 931487, hp := Block73216.hp931487, r := 424341, t := 33658, hrt := by decide, hc1 := Block73216.hc1931487, hpExp := Block73216.hpExp931487, ht := by decide },
  { original := ⟨73467, by norm_num⟩, p := 931499, hp := Block73216.hp931499, r := 198348, t := 415865, hrt := by decide, hc1 := Block73216.hc1931499, hpExp := Block73216.hpExp931499, ht := by decide },
  { original := ⟨73468, by norm_num⟩, p := 931529, hp := Block73216.hp931529, r := 84620, t := 310704, hrt := by decide, hc1 := Block73216.hc1931529, hpExp := Block73216.hpExp931529, ht := by decide },
  { original := ⟨73469, by norm_num⟩, p := 931537, hp := Block73216.hp931537, r := 414989, t := 597467, hrt := by decide, hc1 := Block73216.hc1931537, hpExp := Block73216.hpExp931537, ht := by decide },
  { original := ⟨73470, by norm_num⟩, p := 931543, hp := Block73216.hp931543, r := 687862, t := 923613, hrt := by decide, hc1 := Block73216.hc1931543, hpExp := Block73216.hpExp931543, ht := by decide },
  { original := ⟨73471, by norm_num⟩, p := 931573, hp := Block73216.hp931573, r := 515867, t := 222140, hrt := by decide, hc1 := Block73216.hc1931573, hpExp := Block73216.hpExp931573, ht := by decide },
  { original := ⟨73472, by norm_num⟩, p := 931577, hp := Block73216.hp931577, r := 382367, t := 271456, hrt := by decide, hc1 := Block73216.hc1931577, hpExp := Block73216.hpExp931577, ht := by decide },
  { original := ⟨73473, by norm_num⟩, p := 931621, hp := Block73216.hp931621, r := 323836, t := 627270, hrt := by decide, hc1 := Block73216.hc1931621, hpExp := Block73216.hpExp931621, ht := by decide },
  { original := ⟨73474, by norm_num⟩, p := 931639, hp := Block73216.hp931639, r := 242008, t := 480811, hrt := by decide, hc1 := Block73216.hc1931639, hpExp := Block73216.hpExp931639, ht := by decide },
  { original := ⟨73475, by norm_num⟩, p := 931639, hp := Block73216.hp931639, r := 459808, t := 539400, hrt := by decide, hc1 := Block73216.hc1931639, hpExp := Block73216.hpExp931639, ht := by decide },
  { original := ⟨73476, by norm_num⟩, p := 931639, hp := Block73216.hp931639, r := 887834, t := 843067, hrt := by decide, hc1 := Block73216.hc1931639, hpExp := Block73216.hpExp931639, ht := by decide },
  { original := ⟨73477, by norm_num⟩, p := 931657, hp := Block73216.hp931657, r := 892885, t := 798187, hrt := by decide, hc1 := Block73216.hc1931657, hpExp := Block73216.hpExp931657, ht := by decide },
  { original := ⟨73478, by norm_num⟩, p := 931727, hp := Block73216.hp931727, r := 17585, t := 268779, hrt := by decide, hc1 := Block73216.hc1931727, hpExp := Block73216.hpExp931727, ht := by decide },
  { original := ⟨73479, by norm_num⟩, p := 931727, hp := Block73216.hp931727, r := 58646, t := 192635, hrt := by decide, hc1 := Block73216.hc1931727, hpExp := Block73216.hpExp931727, ht := by decide },
  { original := ⟨73480, by norm_num⟩, p := 931727, hp := Block73216.hp931727, r := 830184, t := 470313, hrt := by decide, hc1 := Block73216.hc1931727, hpExp := Block73216.hpExp931727, ht := by decide },
  { original := ⟨73481, by norm_num⟩, p := 931729, hp := Block73216.hp931729, r := 748244, t := 89149, hrt := by decide, hc1 := Block73216.hc1931729, hpExp := Block73216.hpExp931729, ht := by decide },
  { original := ⟨73482, by norm_num⟩, p := 931739, hp := Block73216.hp931739, r := 101832, t := 889952, hrt := by decide, hc1 := Block73216.hc1931739, hpExp := Block73216.hpExp931739, ht := by decide },
  { original := ⟨73483, by norm_num⟩, p := 931739, hp := Block73216.hp931739, r := 294215, t := 362946, hrt := by decide, hc1 := Block73216.hc1931739, hpExp := Block73216.hpExp931739, ht := by decide },
  { original := ⟨73484, by norm_num⟩, p := 931739, hp := Block73216.hp931739, r := 534748, t := 610580, hrt := by decide, hc1 := Block73216.hc1931739, hpExp := Block73216.hpExp931739, ht := by decide },
  { original := ⟨73485, by norm_num⟩, p := 931747, hp := Block73216.hp931747, r := 618882, t := 33847, hrt := by decide, hc1 := Block73216.hc1931747, hpExp := Block73216.hpExp931747, ht := by decide },
  { original := ⟨73486, by norm_num⟩, p := 931751, hp := Block73216.hp931751, r := 66671, t := 18567, hrt := by decide, hc1 := Block73216.hc1931751, hpExp := Block73216.hpExp931751, ht := by decide },
  { original := ⟨73487, by norm_num⟩, p := 931757, hp := Block73216.hp931757, r := 141576, t := 456046, hrt := by decide, hc1 := Block73216.hc1931757, hpExp := Block73216.hpExp931757, ht := by decide },
  { original := ⟨73488, by norm_num⟩, p := 931757, hp := Block73216.hp931757, r := 524603, t := 69514, hrt := by decide, hc1 := Block73216.hc1931757, hpExp := Block73216.hpExp931757, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime73216 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert73216 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert73216_original : CertSeq 73216 cert73216 := by intro i; fin_cases i <;> rfl

theorem cert73216_rawRoot (i : Fin 256) : rawEval (cert73216 i).p (cert73216 i).r = 0 := by
  exact cert_rawRoot (cert73216 i)

@[simp] theorem prime73216_absNorm (i : Fin 256) :
    (prime73216 i).asIdeal.absNorm = (cert73216 i).p := by
  simp [prime73216]

@[simp] theorem prime73216_inertiaDeg (i : Fin 256) :
    (prime73216 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime73216]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert73216_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert73216_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime73216_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime73216_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
