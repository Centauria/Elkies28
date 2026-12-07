import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block82176
theorem hp1051991 : Nat.Prime 1051991 := by norm_num
theorem hc11051991 : (K28Cubic.c1 : ZMod 1051991) ≠ 0 := by decide
theorem hpExp1051991 : ¬ 1051991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1051991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052027 : Nat.Prime 1052027 := by norm_num
theorem hc11052027 : (K28Cubic.c1 : ZMod 1052027) ≠ 0 := by decide
theorem hpExp1052027 : ¬ 1052027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052039 : Nat.Prime 1052039 := by norm_num
theorem hc11052039 : (K28Cubic.c1 : ZMod 1052039) ≠ 0 := by decide
theorem hpExp1052039 : ¬ 1052039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052041 : Nat.Prime 1052041 := by norm_num
theorem hc11052041 : (K28Cubic.c1 : ZMod 1052041) ≠ 0 := by decide
theorem hpExp1052041 : ¬ 1052041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052063 : Nat.Prime 1052063 := by norm_num
theorem hc11052063 : (K28Cubic.c1 : ZMod 1052063) ≠ 0 := by decide
theorem hpExp1052063 : ¬ 1052063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052083 : Nat.Prime 1052083 := by norm_num
theorem hc11052083 : (K28Cubic.c1 : ZMod 1052083) ≠ 0 := by decide
theorem hpExp1052083 : ¬ 1052083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052099 : Nat.Prime 1052099 := by norm_num
theorem hc11052099 : (K28Cubic.c1 : ZMod 1052099) ≠ 0 := by decide
theorem hpExp1052099 : ¬ 1052099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052137 : Nat.Prime 1052137 := by norm_num
theorem hc11052137 : (K28Cubic.c1 : ZMod 1052137) ≠ 0 := by decide
theorem hpExp1052137 : ¬ 1052137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052197 : Nat.Prime 1052197 := by norm_num
theorem hc11052197 : (K28Cubic.c1 : ZMod 1052197) ≠ 0 := by decide
theorem hpExp1052197 : ¬ 1052197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052203 : Nat.Prime 1052203 := by norm_num
theorem hc11052203 : (K28Cubic.c1 : ZMod 1052203) ≠ 0 := by decide
theorem hpExp1052203 : ¬ 1052203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052221 : Nat.Prime 1052221 := by norm_num
theorem hc11052221 : (K28Cubic.c1 : ZMod 1052221) ≠ 0 := by decide
theorem hpExp1052221 : ¬ 1052221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052231 : Nat.Prime 1052231 := by norm_num
theorem hc11052231 : (K28Cubic.c1 : ZMod 1052231) ≠ 0 := by decide
theorem hpExp1052231 : ¬ 1052231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052237 : Nat.Prime 1052237 := by norm_num
theorem hc11052237 : (K28Cubic.c1 : ZMod 1052237) ≠ 0 := by decide
theorem hpExp1052237 : ¬ 1052237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052269 : Nat.Prime 1052269 := by norm_num
theorem hc11052269 : (K28Cubic.c1 : ZMod 1052269) ≠ 0 := by decide
theorem hpExp1052269 : ¬ 1052269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052281 : Nat.Prime 1052281 := by norm_num
theorem hc11052281 : (K28Cubic.c1 : ZMod 1052281) ≠ 0 := by decide
theorem hpExp1052281 : ¬ 1052281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052287 : Nat.Prime 1052287 := by norm_num
theorem hc11052287 : (K28Cubic.c1 : ZMod 1052287) ≠ 0 := by decide
theorem hpExp1052287 : ¬ 1052287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052299 : Nat.Prime 1052299 := by norm_num
theorem hc11052299 : (K28Cubic.c1 : ZMod 1052299) ≠ 0 := by decide
theorem hpExp1052299 : ¬ 1052299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052309 : Nat.Prime 1052309 := by norm_num
theorem hc11052309 : (K28Cubic.c1 : ZMod 1052309) ≠ 0 := by decide
theorem hpExp1052309 : ¬ 1052309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052329 : Nat.Prime 1052329 := by norm_num
theorem hc11052329 : (K28Cubic.c1 : ZMod 1052329) ≠ 0 := by decide
theorem hpExp1052329 : ¬ 1052329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052333 : Nat.Prime 1052333 := by norm_num
theorem hc11052333 : (K28Cubic.c1 : ZMod 1052333) ≠ 0 := by decide
theorem hpExp1052333 : ¬ 1052333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052413 : Nat.Prime 1052413 := by norm_num
theorem hc11052413 : (K28Cubic.c1 : ZMod 1052413) ≠ 0 := by decide
theorem hpExp1052413 : ¬ 1052413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052459 : Nat.Prime 1052459 := by norm_num
theorem hc11052459 : (K28Cubic.c1 : ZMod 1052459) ≠ 0 := by decide
theorem hpExp1052459 : ¬ 1052459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052473 : Nat.Prime 1052473 := by norm_num
theorem hc11052473 : (K28Cubic.c1 : ZMod 1052473) ≠ 0 := by decide
theorem hpExp1052473 : ¬ 1052473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052489 : Nat.Prime 1052489 := by norm_num
theorem hc11052489 : (K28Cubic.c1 : ZMod 1052489) ≠ 0 := by decide
theorem hpExp1052489 : ¬ 1052489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052531 : Nat.Prime 1052531 := by norm_num
theorem hc11052531 : (K28Cubic.c1 : ZMod 1052531) ≠ 0 := by decide
theorem hpExp1052531 : ¬ 1052531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052533 : Nat.Prime 1052533 := by norm_num
theorem hc11052533 : (K28Cubic.c1 : ZMod 1052533) ≠ 0 := by decide
theorem hpExp1052533 : ¬ 1052533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052537 : Nat.Prime 1052537 := by norm_num
theorem hc11052537 : (K28Cubic.c1 : ZMod 1052537) ≠ 0 := by decide
theorem hpExp1052537 : ¬ 1052537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052551 : Nat.Prime 1052551 := by norm_num
theorem hc11052551 : (K28Cubic.c1 : ZMod 1052551) ≠ 0 := by decide
theorem hpExp1052551 : ¬ 1052551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052561 : Nat.Prime 1052561 := by norm_num
theorem hc11052561 : (K28Cubic.c1 : ZMod 1052561) ≠ 0 := by decide
theorem hpExp1052561 : ¬ 1052561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052563 : Nat.Prime 1052563 := by norm_num
theorem hc11052563 : (K28Cubic.c1 : ZMod 1052563) ≠ 0 := by decide
theorem hpExp1052563 : ¬ 1052563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052567 : Nat.Prime 1052567 := by norm_num
theorem hc11052567 : (K28Cubic.c1 : ZMod 1052567) ≠ 0 := by decide
theorem hpExp1052567 : ¬ 1052567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052573 : Nat.Prime 1052573 := by norm_num
theorem hc11052573 : (K28Cubic.c1 : ZMod 1052573) ≠ 0 := by decide
theorem hpExp1052573 : ¬ 1052573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052609 : Nat.Prime 1052609 := by norm_num
theorem hc11052609 : (K28Cubic.c1 : ZMod 1052609) ≠ 0 := by decide
theorem hpExp1052609 : ¬ 1052609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052629 : Nat.Prime 1052629 := by norm_num
theorem hc11052629 : (K28Cubic.c1 : ZMod 1052629) ≠ 0 := by decide
theorem hpExp1052629 : ¬ 1052629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052707 : Nat.Prime 1052707 := by norm_num
theorem hc11052707 : (K28Cubic.c1 : ZMod 1052707) ≠ 0 := by decide
theorem hpExp1052707 : ¬ 1052707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052719 : Nat.Prime 1052719 := by norm_num
theorem hc11052719 : (K28Cubic.c1 : ZMod 1052719) ≠ 0 := by decide
theorem hpExp1052719 : ¬ 1052719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052731 : Nat.Prime 1052731 := by norm_num
theorem hc11052731 : (K28Cubic.c1 : ZMod 1052731) ≠ 0 := by decide
theorem hpExp1052731 : ¬ 1052731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052743 : Nat.Prime 1052743 := by norm_num
theorem hc11052743 : (K28Cubic.c1 : ZMod 1052743) ≠ 0 := by decide
theorem hpExp1052743 : ¬ 1052743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052767 : Nat.Prime 1052767 := by norm_num
theorem hc11052767 : (K28Cubic.c1 : ZMod 1052767) ≠ 0 := by decide
theorem hpExp1052767 : ¬ 1052767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052797 : Nat.Prime 1052797 := by norm_num
theorem hc11052797 : (K28Cubic.c1 : ZMod 1052797) ≠ 0 := by decide
theorem hpExp1052797 : ¬ 1052797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052801 : Nat.Prime 1052801 := by norm_num
theorem hc11052801 : (K28Cubic.c1 : ZMod 1052801) ≠ 0 := by decide
theorem hpExp1052801 : ¬ 1052801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052803 : Nat.Prime 1052803 := by norm_num
theorem hc11052803 : (K28Cubic.c1 : ZMod 1052803) ≠ 0 := by decide
theorem hpExp1052803 : ¬ 1052803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052813 : Nat.Prime 1052813 := by norm_num
theorem hc11052813 : (K28Cubic.c1 : ZMod 1052813) ≠ 0 := by decide
theorem hpExp1052813 : ¬ 1052813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052819 : Nat.Prime 1052819 := by norm_num
theorem hc11052819 : (K28Cubic.c1 : ZMod 1052819) ≠ 0 := by decide
theorem hpExp1052819 : ¬ 1052819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052873 : Nat.Prime 1052873 := by norm_num
theorem hc11052873 : (K28Cubic.c1 : ZMod 1052873) ≠ 0 := by decide
theorem hpExp1052873 : ¬ 1052873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052893 : Nat.Prime 1052893 := by norm_num
theorem hc11052893 : (K28Cubic.c1 : ZMod 1052893) ≠ 0 := by decide
theorem hpExp1052893 : ¬ 1052893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052897 : Nat.Prime 1052897 := by norm_num
theorem hc11052897 : (K28Cubic.c1 : ZMod 1052897) ≠ 0 := by decide
theorem hpExp1052897 : ¬ 1052897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052899 : Nat.Prime 1052899 := by norm_num
theorem hc11052899 : (K28Cubic.c1 : ZMod 1052899) ≠ 0 := by decide
theorem hpExp1052899 : ¬ 1052899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052939 : Nat.Prime 1052939 := by norm_num
theorem hc11052939 : (K28Cubic.c1 : ZMod 1052939) ≠ 0 := by decide
theorem hpExp1052939 : ¬ 1052939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1052981 : Nat.Prime 1052981 := by norm_num
theorem hc11052981 : (K28Cubic.c1 : ZMod 1052981) ≠ 0 := by decide
theorem hpExp1052981 : ¬ 1052981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1052981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053007 : Nat.Prime 1053007 := by norm_num
theorem hc11053007 : (K28Cubic.c1 : ZMod 1053007) ≠ 0 := by decide
theorem hpExp1053007 : ¬ 1053007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053061 : Nat.Prime 1053061 := by norm_num
theorem hc11053061 : (K28Cubic.c1 : ZMod 1053061) ≠ 0 := by decide
theorem hpExp1053061 : ¬ 1053061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053067 : Nat.Prime 1053067 := by norm_num
theorem hc11053067 : (K28Cubic.c1 : ZMod 1053067) ≠ 0 := by decide
theorem hpExp1053067 : ¬ 1053067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053089 : Nat.Prime 1053089 := by norm_num
theorem hc11053089 : (K28Cubic.c1 : ZMod 1053089) ≠ 0 := by decide
theorem hpExp1053089 : ¬ 1053089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053179 : Nat.Prime 1053179 := by norm_num
theorem hc11053179 : (K28Cubic.c1 : ZMod 1053179) ≠ 0 := by decide
theorem hpExp1053179 : ¬ 1053179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053181 : Nat.Prime 1053181 := by norm_num
theorem hc11053181 : (K28Cubic.c1 : ZMod 1053181) ≠ 0 := by decide
theorem hpExp1053181 : ¬ 1053181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053197 : Nat.Prime 1053197 := by norm_num
theorem hc11053197 : (K28Cubic.c1 : ZMod 1053197) ≠ 0 := by decide
theorem hpExp1053197 : ¬ 1053197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053257 : Nat.Prime 1053257 := by norm_num
theorem hc11053257 : (K28Cubic.c1 : ZMod 1053257) ≠ 0 := by decide
theorem hpExp1053257 : ¬ 1053257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053259 : Nat.Prime 1053259 := by norm_num
theorem hc11053259 : (K28Cubic.c1 : ZMod 1053259) ≠ 0 := by decide
theorem hpExp1053259 : ¬ 1053259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053263 : Nat.Prime 1053263 := by norm_num
theorem hc11053263 : (K28Cubic.c1 : ZMod 1053263) ≠ 0 := by decide
theorem hpExp1053263 : ¬ 1053263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053271 : Nat.Prime 1053271 := by norm_num
theorem hc11053271 : (K28Cubic.c1 : ZMod 1053271) ≠ 0 := by decide
theorem hpExp1053271 : ¬ 1053271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053293 : Nat.Prime 1053293 := by norm_num
theorem hc11053293 : (K28Cubic.c1 : ZMod 1053293) ≠ 0 := by decide
theorem hpExp1053293 : ¬ 1053293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053319 : Nat.Prime 1053319 := by norm_num
theorem hc11053319 : (K28Cubic.c1 : ZMod 1053319) ≠ 0 := by decide
theorem hpExp1053319 : ¬ 1053319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053361 : Nat.Prime 1053361 := by norm_num
theorem hc11053361 : (K28Cubic.c1 : ZMod 1053361) ≠ 0 := by decide
theorem hpExp1053361 : ¬ 1053361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053383 : Nat.Prime 1053383 := by norm_num
theorem hc11053383 : (K28Cubic.c1 : ZMod 1053383) ≠ 0 := by decide
theorem hpExp1053383 : ¬ 1053383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053401 : Nat.Prime 1053401 := by norm_num
theorem hc11053401 : (K28Cubic.c1 : ZMod 1053401) ≠ 0 := by decide
theorem hpExp1053401 : ¬ 1053401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053407 : Nat.Prime 1053407 := by norm_num
theorem hc11053407 : (K28Cubic.c1 : ZMod 1053407) ≠ 0 := by decide
theorem hpExp1053407 : ¬ 1053407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053421 : Nat.Prime 1053421 := by norm_num
theorem hc11053421 : (K28Cubic.c1 : ZMod 1053421) ≠ 0 := by decide
theorem hpExp1053421 : ¬ 1053421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053449 : Nat.Prime 1053449 := by norm_num
theorem hc11053449 : (K28Cubic.c1 : ZMod 1053449) ≠ 0 := by decide
theorem hpExp1053449 : ¬ 1053449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053461 : Nat.Prime 1053461 := by norm_num
theorem hc11053461 : (K28Cubic.c1 : ZMod 1053461) ≠ 0 := by decide
theorem hpExp1053461 : ¬ 1053461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053467 : Nat.Prime 1053467 := by norm_num
theorem hc11053467 : (K28Cubic.c1 : ZMod 1053467) ≠ 0 := by decide
theorem hpExp1053467 : ¬ 1053467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053491 : Nat.Prime 1053491 := by norm_num
theorem hc11053491 : (K28Cubic.c1 : ZMod 1053491) ≠ 0 := by decide
theorem hpExp1053491 : ¬ 1053491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053497 : Nat.Prime 1053497 := by norm_num
theorem hc11053497 : (K28Cubic.c1 : ZMod 1053497) ≠ 0 := by decide
theorem hpExp1053497 : ¬ 1053497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053551 : Nat.Prime 1053551 := by norm_num
theorem hc11053551 : (K28Cubic.c1 : ZMod 1053551) ≠ 0 := by decide
theorem hpExp1053551 : ¬ 1053551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053557 : Nat.Prime 1053557 := by norm_num
theorem hc11053557 : (K28Cubic.c1 : ZMod 1053557) ≠ 0 := by decide
theorem hpExp1053557 : ¬ 1053557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053571 : Nat.Prime 1053571 := by norm_num
theorem hc11053571 : (K28Cubic.c1 : ZMod 1053571) ≠ 0 := by decide
theorem hpExp1053571 : ¬ 1053571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053581 : Nat.Prime 1053581 := by norm_num
theorem hc11053581 : (K28Cubic.c1 : ZMod 1053581) ≠ 0 := by decide
theorem hpExp1053581 : ¬ 1053581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053589 : Nat.Prime 1053589 := by norm_num
theorem hc11053589 : (K28Cubic.c1 : ZMod 1053589) ≠ 0 := by decide
theorem hpExp1053589 : ¬ 1053589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053593 : Nat.Prime 1053593 := by norm_num
theorem hc11053593 : (K28Cubic.c1 : ZMod 1053593) ≠ 0 := by decide
theorem hpExp1053593 : ¬ 1053593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053691 : Nat.Prime 1053691 := by norm_num
theorem hc11053691 : (K28Cubic.c1 : ZMod 1053691) ≠ 0 := by decide
theorem hpExp1053691 : ¬ 1053691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053697 : Nat.Prime 1053697 := by norm_num
theorem hc11053697 : (K28Cubic.c1 : ZMod 1053697) ≠ 0 := by decide
theorem hpExp1053697 : ¬ 1053697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053707 : Nat.Prime 1053707 := by norm_num
theorem hc11053707 : (K28Cubic.c1 : ZMod 1053707) ≠ 0 := by decide
theorem hpExp1053707 : ¬ 1053707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053737 : Nat.Prime 1053737 := by norm_num
theorem hc11053737 : (K28Cubic.c1 : ZMod 1053737) ≠ 0 := by decide
theorem hpExp1053737 : ¬ 1053737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053739 : Nat.Prime 1053739 := by norm_num
theorem hc11053739 : (K28Cubic.c1 : ZMod 1053739) ≠ 0 := by decide
theorem hpExp1053739 : ¬ 1053739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053749 : Nat.Prime 1053749 := by norm_num
theorem hc11053749 : (K28Cubic.c1 : ZMod 1053749) ≠ 0 := by decide
theorem hpExp1053749 : ¬ 1053749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053757 : Nat.Prime 1053757 := by norm_num
theorem hc11053757 : (K28Cubic.c1 : ZMod 1053757) ≠ 0 := by decide
theorem hpExp1053757 : ¬ 1053757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053817 : Nat.Prime 1053817 := by norm_num
theorem hc11053817 : (K28Cubic.c1 : ZMod 1053817) ≠ 0 := by decide
theorem hpExp1053817 : ¬ 1053817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053821 : Nat.Prime 1053821 := by norm_num
theorem hc11053821 : (K28Cubic.c1 : ZMod 1053821) ≠ 0 := by decide
theorem hpExp1053821 : ¬ 1053821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053827 : Nat.Prime 1053827 := by norm_num
theorem hc11053827 : (K28Cubic.c1 : ZMod 1053827) ≠ 0 := by decide
theorem hpExp1053827 : ¬ 1053827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053863 : Nat.Prime 1053863 := by norm_num
theorem hc11053863 : (K28Cubic.c1 : ZMod 1053863) ≠ 0 := by decide
theorem hpExp1053863 : ¬ 1053863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053967 : Nat.Prime 1053967 := by norm_num
theorem hc11053967 : (K28Cubic.c1 : ZMod 1053967) ≠ 0 := by decide
theorem hpExp1053967 : ¬ 1053967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053989 : Nat.Prime 1053989 := by norm_num
theorem hc11053989 : (K28Cubic.c1 : ZMod 1053989) ≠ 0 := by decide
theorem hpExp1053989 : ¬ 1053989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1053991 : Nat.Prime 1053991 := by norm_num
theorem hc11053991 : (K28Cubic.c1 : ZMod 1053991) ≠ 0 := by decide
theorem hpExp1053991 : ¬ 1053991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1053991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054003 : Nat.Prime 1054003 := by norm_num
theorem hc11054003 : (K28Cubic.c1 : ZMod 1054003) ≠ 0 := by decide
theorem hpExp1054003 : ¬ 1054003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054007 : Nat.Prime 1054007 := by norm_num
theorem hc11054007 : (K28Cubic.c1 : ZMod 1054007) ≠ 0 := by decide
theorem hpExp1054007 : ¬ 1054007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054013 : Nat.Prime 1054013 := by norm_num
theorem hc11054013 : (K28Cubic.c1 : ZMod 1054013) ≠ 0 := by decide
theorem hpExp1054013 : ¬ 1054013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054033 : Nat.Prime 1054033 := by norm_num
theorem hc11054033 : (K28Cubic.c1 : ZMod 1054033) ≠ 0 := by decide
theorem hpExp1054033 : ¬ 1054033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054043 : Nat.Prime 1054043 := by norm_num
theorem hc11054043 : (K28Cubic.c1 : ZMod 1054043) ≠ 0 := by decide
theorem hpExp1054043 : ¬ 1054043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054061 : Nat.Prime 1054061 := by norm_num
theorem hc11054061 : (K28Cubic.c1 : ZMod 1054061) ≠ 0 := by decide
theorem hpExp1054061 : ¬ 1054061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054073 : Nat.Prime 1054073 := by norm_num
theorem hc11054073 : (K28Cubic.c1 : ZMod 1054073) ≠ 0 := by decide
theorem hpExp1054073 : ¬ 1054073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054091 : Nat.Prime 1054091 := by norm_num
theorem hc11054091 : (K28Cubic.c1 : ZMod 1054091) ≠ 0 := by decide
theorem hpExp1054091 : ¬ 1054091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054169 : Nat.Prime 1054169 := by norm_num
theorem hc11054169 : (K28Cubic.c1 : ZMod 1054169) ≠ 0 := by decide
theorem hpExp1054169 : ¬ 1054169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054171 : Nat.Prime 1054171 := by norm_num
theorem hc11054171 : (K28Cubic.c1 : ZMod 1054171) ≠ 0 := by decide
theorem hpExp1054171 : ¬ 1054171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054199 : Nat.Prime 1054199 := by norm_num
theorem hc11054199 : (K28Cubic.c1 : ZMod 1054199) ≠ 0 := by decide
theorem hpExp1054199 : ¬ 1054199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054201 : Nat.Prime 1054201 := by norm_num
theorem hc11054201 : (K28Cubic.c1 : ZMod 1054201) ≠ 0 := by decide
theorem hpExp1054201 : ¬ 1054201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054213 : Nat.Prime 1054213 := by norm_num
theorem hc11054213 : (K28Cubic.c1 : ZMod 1054213) ≠ 0 := by decide
theorem hpExp1054213 : ¬ 1054213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054219 : Nat.Prime 1054219 := by norm_num
theorem hc11054219 : (K28Cubic.c1 : ZMod 1054219) ≠ 0 := by decide
theorem hpExp1054219 : ¬ 1054219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054243 : Nat.Prime 1054243 := by norm_num
theorem hc11054243 : (K28Cubic.c1 : ZMod 1054243) ≠ 0 := by decide
theorem hpExp1054243 : ¬ 1054243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054267 : Nat.Prime 1054267 := by norm_num
theorem hc11054267 : (K28Cubic.c1 : ZMod 1054267) ≠ 0 := by decide
theorem hpExp1054267 : ¬ 1054267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054301 : Nat.Prime 1054301 := by norm_num
theorem hc11054301 : (K28Cubic.c1 : ZMod 1054301) ≠ 0 := by decide
theorem hpExp1054301 : ¬ 1054301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054303 : Nat.Prime 1054303 := by norm_num
theorem hc11054303 : (K28Cubic.c1 : ZMod 1054303) ≠ 0 := by decide
theorem hpExp1054303 : ¬ 1054303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054309 : Nat.Prime 1054309 := by norm_num
theorem hc11054309 : (K28Cubic.c1 : ZMod 1054309) ≠ 0 := by decide
theorem hpExp1054309 : ¬ 1054309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054321 : Nat.Prime 1054321 := by norm_num
theorem hc11054321 : (K28Cubic.c1 : ZMod 1054321) ≠ 0 := by decide
theorem hpExp1054321 : ¬ 1054321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054337 : Nat.Prime 1054337 := by norm_num
theorem hc11054337 : (K28Cubic.c1 : ZMod 1054337) ≠ 0 := by decide
theorem hpExp1054337 : ¬ 1054337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054363 : Nat.Prime 1054363 := by norm_num
theorem hc11054363 : (K28Cubic.c1 : ZMod 1054363) ≠ 0 := by decide
theorem hpExp1054363 : ¬ 1054363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054369 : Nat.Prime 1054369 := by norm_num
theorem hc11054369 : (K28Cubic.c1 : ZMod 1054369) ≠ 0 := by decide
theorem hpExp1054369 : ¬ 1054369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054381 : Nat.Prime 1054381 := by norm_num
theorem hc11054381 : (K28Cubic.c1 : ZMod 1054381) ≠ 0 := by decide
theorem hpExp1054381 : ¬ 1054381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054423 : Nat.Prime 1054423 := by norm_num
theorem hc11054423 : (K28Cubic.c1 : ZMod 1054423) ≠ 0 := by decide
theorem hpExp1054423 : ¬ 1054423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054439 : Nat.Prime 1054439 := by norm_num
theorem hc11054439 : (K28Cubic.c1 : ZMod 1054439) ≠ 0 := by decide
theorem hpExp1054439 : ¬ 1054439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054441 : Nat.Prime 1054441 := by norm_num
theorem hc11054441 : (K28Cubic.c1 : ZMod 1054441) ≠ 0 := by decide
theorem hpExp1054441 : ¬ 1054441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054477 : Nat.Prime 1054477 := by norm_num
theorem hc11054477 : (K28Cubic.c1 : ZMod 1054477) ≠ 0 := by decide
theorem hpExp1054477 : ¬ 1054477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054483 : Nat.Prime 1054483 := by norm_num
theorem hc11054483 : (K28Cubic.c1 : ZMod 1054483) ≠ 0 := by decide
theorem hpExp1054483 : ¬ 1054483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054523 : Nat.Prime 1054523 := by norm_num
theorem hc11054523 : (K28Cubic.c1 : ZMod 1054523) ≠ 0 := by decide
theorem hpExp1054523 : ¬ 1054523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054549 : Nat.Prime 1054549 := by norm_num
theorem hc11054549 : (K28Cubic.c1 : ZMod 1054549) ≠ 0 := by decide
theorem hpExp1054549 : ¬ 1054549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054577 : Nat.Prime 1054577 := by norm_num
theorem hc11054577 : (K28Cubic.c1 : ZMod 1054577) ≠ 0 := by decide
theorem hpExp1054577 : ¬ 1054577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054583 : Nat.Prime 1054583 := by norm_num
theorem hc11054583 : (K28Cubic.c1 : ZMod 1054583) ≠ 0 := by decide
theorem hpExp1054583 : ¬ 1054583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054597 : Nat.Prime 1054597 := by norm_num
theorem hc11054597 : (K28Cubic.c1 : ZMod 1054597) ≠ 0 := by decide
theorem hpExp1054597 : ¬ 1054597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054607 : Nat.Prime 1054607 := by norm_num
theorem hc11054607 : (K28Cubic.c1 : ZMod 1054607) ≠ 0 := by decide
theorem hpExp1054607 : ¬ 1054607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054609 : Nat.Prime 1054609 := by norm_num
theorem hc11054609 : (K28Cubic.c1 : ZMod 1054609) ≠ 0 := by decide
theorem hpExp1054609 : ¬ 1054609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054621 : Nat.Prime 1054621 := by norm_num
theorem hc11054621 : (K28Cubic.c1 : ZMod 1054621) ≠ 0 := by decide
theorem hpExp1054621 : ¬ 1054621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054639 : Nat.Prime 1054639 := by norm_num
theorem hc11054639 : (K28Cubic.c1 : ZMod 1054639) ≠ 0 := by decide
theorem hpExp1054639 : ¬ 1054639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054649 : Nat.Prime 1054649 := by norm_num
theorem hc11054649 : (K28Cubic.c1 : ZMod 1054649) ≠ 0 := by decide
theorem hpExp1054649 : ¬ 1054649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054673 : Nat.Prime 1054673 := by norm_num
theorem hc11054673 : (K28Cubic.c1 : ZMod 1054673) ≠ 0 := by decide
theorem hpExp1054673 : ¬ 1054673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054679 : Nat.Prime 1054679 := by norm_num
theorem hc11054679 : (K28Cubic.c1 : ZMod 1054679) ≠ 0 := by decide
theorem hpExp1054679 : ¬ 1054679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054721 : Nat.Prime 1054721 := by norm_num
theorem hc11054721 : (K28Cubic.c1 : ZMod 1054721) ≠ 0 := by decide
theorem hpExp1054721 : ¬ 1054721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054723 : Nat.Prime 1054723 := by norm_num
theorem hc11054723 : (K28Cubic.c1 : ZMod 1054723) ≠ 0 := by decide
theorem hpExp1054723 : ¬ 1054723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054733 : Nat.Prime 1054733 := by norm_num
theorem hc11054733 : (K28Cubic.c1 : ZMod 1054733) ≠ 0 := by decide
theorem hpExp1054733 : ¬ 1054733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054769 : Nat.Prime 1054769 := by norm_num
theorem hc11054769 : (K28Cubic.c1 : ZMod 1054769) ≠ 0 := by decide
theorem hpExp1054769 : ¬ 1054769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054813 : Nat.Prime 1054813 := by norm_num
theorem hc11054813 : (K28Cubic.c1 : ZMod 1054813) ≠ 0 := by decide
theorem hpExp1054813 : ¬ 1054813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054831 : Nat.Prime 1054831 := by norm_num
theorem hc11054831 : (K28Cubic.c1 : ZMod 1054831) ≠ 0 := by decide
theorem hpExp1054831 : ¬ 1054831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054843 : Nat.Prime 1054843 := by norm_num
theorem hc11054843 : (K28Cubic.c1 : ZMod 1054843) ≠ 0 := by decide
theorem hpExp1054843 : ¬ 1054843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054853 : Nat.Prime 1054853 := by norm_num
theorem hc11054853 : (K28Cubic.c1 : ZMod 1054853) ≠ 0 := by decide
theorem hpExp1054853 : ¬ 1054853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054927 : Nat.Prime 1054927 := by norm_num
theorem hc11054927 : (K28Cubic.c1 : ZMod 1054927) ≠ 0 := by decide
theorem hpExp1054927 : ¬ 1054927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054931 : Nat.Prime 1054931 := by norm_num
theorem hc11054931 : (K28Cubic.c1 : ZMod 1054931) ≠ 0 := by decide
theorem hpExp1054931 : ¬ 1054931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054951 : Nat.Prime 1054951 := by norm_num
theorem hc11054951 : (K28Cubic.c1 : ZMod 1054951) ≠ 0 := by decide
theorem hpExp1054951 : ¬ 1054951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054957 : Nat.Prime 1054957 := by norm_num
theorem hc11054957 : (K28Cubic.c1 : ZMod 1054957) ≠ 0 := by decide
theorem hpExp1054957 : ¬ 1054957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1054993 : Nat.Prime 1054993 := by norm_num
theorem hc11054993 : (K28Cubic.c1 : ZMod 1054993) ≠ 0 := by decide
theorem hpExp1054993 : ¬ 1054993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1054993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055017 : Nat.Prime 1055017 := by norm_num
theorem hc11055017 : (K28Cubic.c1 : ZMod 1055017) ≠ 0 := by decide
theorem hpExp1055017 : ¬ 1055017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055039 : Nat.Prime 1055039 := by norm_num
theorem hc11055039 : (K28Cubic.c1 : ZMod 1055039) ≠ 0 := by decide
theorem hpExp1055039 : ¬ 1055039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055057 : Nat.Prime 1055057 := by norm_num
theorem hc11055057 : (K28Cubic.c1 : ZMod 1055057) ≠ 0 := by decide
theorem hpExp1055057 : ¬ 1055057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055063 : Nat.Prime 1055063 := by norm_num
theorem hc11055063 : (K28Cubic.c1 : ZMod 1055063) ≠ 0 := by decide
theorem hpExp1055063 : ¬ 1055063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055077 : Nat.Prime 1055077 := by norm_num
theorem hc11055077 : (K28Cubic.c1 : ZMod 1055077) ≠ 0 := by decide
theorem hpExp1055077 : ¬ 1055077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055137 : Nat.Prime 1055137 := by norm_num
theorem hc11055137 : (K28Cubic.c1 : ZMod 1055137) ≠ 0 := by decide
theorem hpExp1055137 : ¬ 1055137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055141 : Nat.Prime 1055141 := by norm_num
theorem hc11055141 : (K28Cubic.c1 : ZMod 1055141) ≠ 0 := by decide
theorem hpExp1055141 : ¬ 1055141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055143 : Nat.Prime 1055143 := by norm_num
theorem hc11055143 : (K28Cubic.c1 : ZMod 1055143) ≠ 0 := by decide
theorem hpExp1055143 : ¬ 1055143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055167 : Nat.Prime 1055167 := by norm_num
theorem hc11055167 : (K28Cubic.c1 : ZMod 1055167) ≠ 0 := by decide
theorem hpExp1055167 : ¬ 1055167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055191 : Nat.Prime 1055191 := by norm_num
theorem hc11055191 : (K28Cubic.c1 : ZMod 1055191) ≠ 0 := by decide
theorem hpExp1055191 : ¬ 1055191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055231 : Nat.Prime 1055231 := by norm_num
theorem hc11055231 : (K28Cubic.c1 : ZMod 1055231) ≠ 0 := by decide
theorem hpExp1055231 : ¬ 1055231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055251 : Nat.Prime 1055251 := by norm_num
theorem hc11055251 : (K28Cubic.c1 : ZMod 1055251) ≠ 0 := by decide
theorem hpExp1055251 : ¬ 1055251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055261 : Nat.Prime 1055261 := by norm_num
theorem hc11055261 : (K28Cubic.c1 : ZMod 1055261) ≠ 0 := by decide
theorem hpExp1055261 : ¬ 1055261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055267 : Nat.Prime 1055267 := by norm_num
theorem hc11055267 : (K28Cubic.c1 : ZMod 1055267) ≠ 0 := by decide
theorem hpExp1055267 : ¬ 1055267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1055269 : Nat.Prime 1055269 := by norm_num
theorem hc11055269 : (K28Cubic.c1 : ZMod 1055269) ≠ 0 := by decide
theorem hpExp1055269 : ¬ 1055269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1055269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block82176

/-- Raw-root certificates 82176 through 82431; original columns are stored explicitly. -/
def cert82176 : Fin 256 → RootCert := ![
  { original := ⟨82193, by norm_num⟩, p := 1051991, hp := Block82176.hp1051991, r := 695537, t := 155856, hrt := by decide, hc1 := Block82176.hc11051991, hpExp := Block82176.hpExp1051991, ht := by decide },
  { original := ⟨82194, by norm_num⟩, p := 1052027, hp := Block82176.hp1052027, r := 339868, t := 537792, hrt := by decide, hc1 := Block82176.hc11052027, hpExp := Block82176.hpExp1052027, ht := by decide },
  { original := ⟨82195, by norm_num⟩, p := 1052039, hp := Block82176.hp1052039, r := 283049, t := 814046, hrt := by decide, hc1 := Block82176.hc11052039, hpExp := Block82176.hpExp1052039, ht := by decide },
  { original := ⟨82196, by norm_num⟩, p := 1052041, hp := Block82176.hp1052041, r := 779158, t := 905729, hrt := by decide, hc1 := Block82176.hc11052041, hpExp := Block82176.hpExp1052041, ht := by decide },
  { original := ⟨82197, by norm_num⟩, p := 1052063, hp := Block82176.hp1052063, r := 58675, t := 555416, hrt := by decide, hc1 := Block82176.hc11052063, hpExp := Block82176.hpExp1052063, ht := by decide },
  { original := ⟨82198, by norm_num⟩, p := 1052063, hp := Block82176.hp1052063, r := 443856, t := 791825, hrt := by decide, hc1 := Block82176.hc11052063, hpExp := Block82176.hpExp1052063, ht := by decide },
  { original := ⟨82199, by norm_num⟩, p := 1052063, hp := Block82176.hp1052063, r := 754718, t := 756885, hrt := by decide, hc1 := Block82176.hc11052063, hpExp := Block82176.hpExp1052063, ht := by decide },
  { original := ⟨82200, by norm_num⟩, p := 1052083, hp := Block82176.hp1052083, r := 207002, t := 25547, hrt := by decide, hc1 := Block82176.hc11052083, hpExp := Block82176.hpExp1052083, ht := by decide },
  { original := ⟨82201, by norm_num⟩, p := 1052099, hp := Block82176.hp1052099, r := 64121, t := 192719, hrt := by decide, hc1 := Block82176.hc11052099, hpExp := Block82176.hpExp1052099, ht := by decide },
  { original := ⟨82202, by norm_num⟩, p := 1052137, hp := Block82176.hp1052137, r := 614011, t := 854249, hrt := by decide, hc1 := Block82176.hc11052137, hpExp := Block82176.hpExp1052137, ht := by decide },
  { original := ⟨82203, by norm_num⟩, p := 1052197, hp := Block82176.hp1052197, r := 779225, t := 221388, hrt := by decide, hc1 := Block82176.hc11052197, hpExp := Block82176.hpExp1052197, ht := by decide },
  { original := ⟨82204, by norm_num⟩, p := 1052203, hp := Block82176.hp1052203, r := 120199, t := 889436, hrt := by decide, hc1 := Block82176.hc11052203, hpExp := Block82176.hpExp1052203, ht := by decide },
  { original := ⟨82205, by norm_num⟩, p := 1052203, hp := Block82176.hp1052203, r := 151539, t := 829522, hrt := by decide, hc1 := Block82176.hc11052203, hpExp := Block82176.hpExp1052203, ht := by decide },
  { original := ⟨82206, by norm_num⟩, p := 1052203, hp := Block82176.hp1052203, r := 663166, t := 385448, hrt := by decide, hc1 := Block82176.hc11052203, hpExp := Block82176.hpExp1052203, ht := by decide },
  { original := ⟨82207, by norm_num⟩, p := 1052221, hp := Block82176.hp1052221, r := 277346, t := 284396, hrt := by decide, hc1 := Block82176.hc11052221, hpExp := Block82176.hpExp1052221, ht := by decide },
  { original := ⟨82208, by norm_num⟩, p := 1052221, hp := Block82176.hp1052221, r := 413074, t := 896576, hrt := by decide, hc1 := Block82176.hc11052221, hpExp := Block82176.hpExp1052221, ht := by decide },
  { original := ⟨82209, by norm_num⟩, p := 1052221, hp := Block82176.hp1052221, r := 728230, t := 923470, hrt := by decide, hc1 := Block82176.hc11052221, hpExp := Block82176.hpExp1052221, ht := by decide },
  { original := ⟨82210, by norm_num⟩, p := 1052231, hp := Block82176.hp1052231, r := 27126, t := 273767, hrt := by decide, hc1 := Block82176.hc11052231, hpExp := Block82176.hpExp1052231, ht := by decide },
  { original := ⟨82211, by norm_num⟩, p := 1052237, hp := Block82176.hp1052237, r := 797187, t := 673118, hrt := by decide, hc1 := Block82176.hc11052237, hpExp := Block82176.hpExp1052237, ht := by decide },
  { original := ⟨82212, by norm_num⟩, p := 1052269, hp := Block82176.hp1052269, r := 752468, t := 258518, hrt := by decide, hc1 := Block82176.hc11052269, hpExp := Block82176.hpExp1052269, ht := by decide },
  { original := ⟨82213, by norm_num⟩, p := 1052281, hp := Block82176.hp1052281, r := 346773, t := 424803, hrt := by decide, hc1 := Block82176.hc11052281, hpExp := Block82176.hpExp1052281, ht := by decide },
  { original := ⟨82214, by norm_num⟩, p := 1052281, hp := Block82176.hp1052281, r := 396629, t := 975729, hrt := by decide, hc1 := Block82176.hc11052281, hpExp := Block82176.hpExp1052281, ht := by decide },
  { original := ⟨82215, by norm_num⟩, p := 1052281, hp := Block82176.hp1052281, r := 845922, t := 704030, hrt := by decide, hc1 := Block82176.hc11052281, hpExp := Block82176.hpExp1052281, ht := by decide },
  { original := ⟨82216, by norm_num⟩, p := 1052287, hp := Block82176.hp1052287, r := 93903, t := 902998, hrt := by decide, hc1 := Block82176.hc11052287, hpExp := Block82176.hpExp1052287, ht := by decide },
  { original := ⟨82217, by norm_num⟩, p := 1052287, hp := Block82176.hp1052287, r := 187638, t := 840736, hrt := by decide, hc1 := Block82176.hc11052287, hpExp := Block82176.hpExp1052287, ht := by decide },
  { original := ⟨82218, by norm_num⟩, p := 1052287, hp := Block82176.hp1052287, r := 1037585, t := 360840, hrt := by decide, hc1 := Block82176.hc11052287, hpExp := Block82176.hpExp1052287, ht := by decide },
  { original := ⟨82219, by norm_num⟩, p := 1052299, hp := Block82176.hp1052299, r := 403629, t := 684751, hrt := by decide, hc1 := Block82176.hc11052299, hpExp := Block82176.hpExp1052299, ht := by decide },
  { original := ⟨82220, by norm_num⟩, p := 1052309, hp := Block82176.hp1052309, r := 103845, t := 580854, hrt := by decide, hc1 := Block82176.hc11052309, hpExp := Block82176.hpExp1052309, ht := by decide },
  { original := ⟨82221, by norm_num⟩, p := 1052329, hp := Block82176.hp1052329, r := 987251, t := 34417, hrt := by decide, hc1 := Block82176.hc11052329, hpExp := Block82176.hpExp1052329, ht := by decide },
  { original := ⟨82222, by norm_num⟩, p := 1052333, hp := Block82176.hp1052333, r := 395133, t := 290870, hrt := by decide, hc1 := Block82176.hc11052333, hpExp := Block82176.hpExp1052333, ht := by decide },
  { original := ⟨82223, by norm_num⟩, p := 1052413, hp := Block82176.hp1052413, r := 170024, t := 284842, hrt := by decide, hc1 := Block82176.hc11052413, hpExp := Block82176.hpExp1052413, ht := by decide },
  { original := ⟨82224, by norm_num⟩, p := 1052459, hp := Block82176.hp1052459, r := 631608, t := 424299, hrt := by decide, hc1 := Block82176.hc11052459, hpExp := Block82176.hpExp1052459, ht := by decide },
  { original := ⟨82225, by norm_num⟩, p := 1052473, hp := Block82176.hp1052473, r := 280718, t := 212791, hrt := by decide, hc1 := Block82176.hc11052473, hpExp := Block82176.hpExp1052473, ht := by decide },
  { original := ⟨82226, by norm_num⟩, p := 1052489, hp := Block82176.hp1052489, r := 236498, t := 171464, hrt := by decide, hc1 := Block82176.hc11052489, hpExp := Block82176.hpExp1052489, ht := by decide },
  { original := ⟨82227, by norm_num⟩, p := 1052489, hp := Block82176.hp1052489, r := 370082, t := 283551, hrt := by decide, hc1 := Block82176.hc11052489, hpExp := Block82176.hpExp1052489, ht := by decide },
  { original := ⟨82228, by norm_num⟩, p := 1052489, hp := Block82176.hp1052489, r := 433377, t := 597474, hrt := by decide, hc1 := Block82176.hc11052489, hpExp := Block82176.hpExp1052489, ht := by decide },
  { original := ⟨82229, by norm_num⟩, p := 1052531, hp := Block82176.hp1052531, r := 995618, t := 32333, hrt := by decide, hc1 := Block82176.hc11052531, hpExp := Block82176.hpExp1052531, ht := by decide },
  { original := ⟨82230, by norm_num⟩, p := 1052533, hp := Block82176.hp1052533, r := 9776, t := 733081, hrt := by decide, hc1 := Block82176.hc11052533, hpExp := Block82176.hpExp1052533, ht := by decide },
  { original := ⟨82231, by norm_num⟩, p := 1052533, hp := Block82176.hp1052533, r := 996075, t := 283653, hrt := by decide, hc1 := Block82176.hc11052533, hpExp := Block82176.hpExp1052533, ht := by decide },
  { original := ⟨82232, by norm_num⟩, p := 1052533, hp := Block82176.hp1052533, r := 1023745, t := 35799, hrt := by decide, hc1 := Block82176.hc11052533, hpExp := Block82176.hpExp1052533, ht := by decide },
  { original := ⟨82233, by norm_num⟩, p := 1052537, hp := Block82176.hp1052537, r := 161626, t := 34402, hrt := by decide, hc1 := Block82176.hc11052537, hpExp := Block82176.hpExp1052537, ht := by decide },
  { original := ⟨82234, by norm_num⟩, p := 1052551, hp := Block82176.hp1052551, r := 185952, t := 282749, hrt := by decide, hc1 := Block82176.hc11052551, hpExp := Block82176.hpExp1052551, ht := by decide },
  { original := ⟨82235, by norm_num⟩, p := 1052551, hp := Block82176.hp1052551, r := 770276, t := 102861, hrt := by decide, hc1 := Block82176.hc11052551, hpExp := Block82176.hpExp1052551, ht := by decide },
  { original := ⟨82236, by norm_num⟩, p := 1052551, hp := Block82176.hp1052551, r := 988236, t := 666941, hrt := by decide, hc1 := Block82176.hc11052551, hpExp := Block82176.hpExp1052551, ht := by decide },
  { original := ⟨82237, by norm_num⟩, p := 1052561, hp := Block82176.hp1052561, r := 157929, t := 419636, hrt := by decide, hc1 := Block82176.hc11052561, hpExp := Block82176.hpExp1052561, ht := by decide },
  { original := ⟨82238, by norm_num⟩, p := 1052561, hp := Block82176.hp1052561, r := 225789, t := 380330, hrt := by decide, hc1 := Block82176.hc11052561, hpExp := Block82176.hpExp1052561, ht := by decide },
  { original := ⟨82239, by norm_num⟩, p := 1052561, hp := Block82176.hp1052561, r := 240015, t := 252595, hrt := by decide, hc1 := Block82176.hc11052561, hpExp := Block82176.hpExp1052561, ht := by decide },
  { original := ⟨82240, by norm_num⟩, p := 1052563, hp := Block82176.hp1052563, r := 245561, t := 318214, hrt := by decide, hc1 := Block82176.hc11052563, hpExp := Block82176.hpExp1052563, ht := by decide },
  { original := ⟨82241, by norm_num⟩, p := 1052563, hp := Block82176.hp1052563, r := 263397, t := 728230, hrt := by decide, hc1 := Block82176.hc11052563, hpExp := Block82176.hpExp1052563, ht := by decide },
  { original := ⟨82242, by norm_num⟩, p := 1052563, hp := Block82176.hp1052563, r := 357168, t := 6119, hrt := by decide, hc1 := Block82176.hc11052563, hpExp := Block82176.hpExp1052563, ht := by decide },
  { original := ⟨82243, by norm_num⟩, p := 1052567, hp := Block82176.hp1052567, r := 881418, t := 184447, hrt := by decide, hc1 := Block82176.hc11052567, hpExp := Block82176.hpExp1052567, ht := by decide },
  { original := ⟨82244, by norm_num⟩, p := 1052573, hp := Block82176.hp1052573, r := 254735, t := 152077, hrt := by decide, hc1 := Block82176.hc11052573, hpExp := Block82176.hpExp1052573, ht := by decide },
  { original := ⟨82245, by norm_num⟩, p := 1052573, hp := Block82176.hp1052573, r := 842969, t := 438389, hrt := by decide, hc1 := Block82176.hc11052573, hpExp := Block82176.hpExp1052573, ht := by decide },
  { original := ⟨82246, by norm_num⟩, p := 1052573, hp := Block82176.hp1052573, r := 1032001, t := 462107, hrt := by decide, hc1 := Block82176.hc11052573, hpExp := Block82176.hpExp1052573, ht := by decide },
  { original := ⟨82247, by norm_num⟩, p := 1052609, hp := Block82176.hp1052609, r := 22160, t := 839280, hrt := by decide, hc1 := Block82176.hc11052609, hpExp := Block82176.hpExp1052609, ht := by decide },
  { original := ⟨82248, by norm_num⟩, p := 1052609, hp := Block82176.hp1052609, r := 582813, t := 737458, hrt := by decide, hc1 := Block82176.hc11052609, hpExp := Block82176.hpExp1052609, ht := by decide },
  { original := ⟨82249, by norm_num⟩, p := 1052609, hp := Block82176.hp1052609, r := 843410, t := 528480, hrt := by decide, hc1 := Block82176.hc11052609, hpExp := Block82176.hpExp1052609, ht := by decide },
  { original := ⟨82250, by norm_num⟩, p := 1052629, hp := Block82176.hp1052629, r := 846497, t := 559570, hrt := by decide, hc1 := Block82176.hc11052629, hpExp := Block82176.hpExp1052629, ht := by decide },
  { original := ⟨82251, by norm_num⟩, p := 1052707, hp := Block82176.hp1052707, r := 648512, t := 633094, hrt := by decide, hc1 := Block82176.hc11052707, hpExp := Block82176.hpExp1052707, ht := by decide },
  { original := ⟨82252, by norm_num⟩, p := 1052707, hp := Block82176.hp1052707, r := 1022588, t := 341618, hrt := by decide, hc1 := Block82176.hc11052707, hpExp := Block82176.hpExp1052707, ht := by decide },
  { original := ⟨82253, by norm_num⟩, p := 1052707, hp := Block82176.hp1052707, r := 1023995, t := 77995, hrt := by decide, hc1 := Block82176.hc11052707, hpExp := Block82176.hpExp1052707, ht := by decide },
  { original := ⟨82254, by norm_num⟩, p := 1052719, hp := Block82176.hp1052719, r := 128306, t := 533004, hrt := by decide, hc1 := Block82176.hc11052719, hpExp := Block82176.hpExp1052719, ht := by decide },
  { original := ⟨82255, by norm_num⟩, p := 1052731, hp := Block82176.hp1052731, r := 398670, t := 987300, hrt := by decide, hc1 := Block82176.hc11052731, hpExp := Block82176.hpExp1052731, ht := by decide },
  { original := ⟨82256, by norm_num⟩, p := 1052743, hp := Block82176.hp1052743, r := 512682, t := 232033, hrt := by decide, hc1 := Block82176.hc11052743, hpExp := Block82176.hpExp1052743, ht := by decide },
  { original := ⟨82257, by norm_num⟩, p := 1052767, hp := Block82176.hp1052767, r := 1035089, t := 867512, hrt := by decide, hc1 := Block82176.hc11052767, hpExp := Block82176.hpExp1052767, ht := by decide },
  { original := ⟨82258, by norm_num⟩, p := 1052797, hp := Block82176.hp1052797, r := 557146, t := 1037897, hrt := by decide, hc1 := Block82176.hc11052797, hpExp := Block82176.hpExp1052797, ht := by decide },
  { original := ⟨82259, by norm_num⟩, p := 1052797, hp := Block82176.hp1052797, r := 611901, t := 501402, hrt := by decide, hc1 := Block82176.hc11052797, hpExp := Block82176.hpExp1052797, ht := by decide },
  { original := ⟨82260, by norm_num⟩, p := 1052797, hp := Block82176.hp1052797, r := 937388, t := 566295, hrt := by decide, hc1 := Block82176.hc11052797, hpExp := Block82176.hpExp1052797, ht := by decide },
  { original := ⟨82261, by norm_num⟩, p := 1052801, hp := Block82176.hp1052801, r := 962452, t := 942673, hrt := by decide, hc1 := Block82176.hc11052801, hpExp := Block82176.hpExp1052801, ht := by decide },
  { original := ⟨82262, by norm_num⟩, p := 1052803, hp := Block82176.hp1052803, r := 59117, t := 440973, hrt := by decide, hc1 := Block82176.hc11052803, hpExp := Block82176.hpExp1052803, ht := by decide },
  { original := ⟨82263, by norm_num⟩, p := 1052813, hp := Block82176.hp1052813, r := 337012, t := 940597, hrt := by decide, hc1 := Block82176.hc11052813, hpExp := Block82176.hpExp1052813, ht := by decide },
  { original := ⟨82264, by norm_num⟩, p := 1052819, hp := Block82176.hp1052819, r := 849224, t := 222516, hrt := by decide, hc1 := Block82176.hc11052819, hpExp := Block82176.hpExp1052819, ht := by decide },
  { original := ⟨82265, by norm_num⟩, p := 1052873, hp := Block82176.hp1052873, r := 394936, t := 74088, hrt := by decide, hc1 := Block82176.hc11052873, hpExp := Block82176.hpExp1052873, ht := by decide },
  { original := ⟨82266, by norm_num⟩, p := 1052893, hp := Block82176.hp1052893, r := 407876, t := 186398, hrt := by decide, hc1 := Block82176.hc11052893, hpExp := Block82176.hpExp1052893, ht := by decide },
  { original := ⟨82267, by norm_num⟩, p := 1052897, hp := Block82176.hp1052897, r := 285895, t := 193592, hrt := by decide, hc1 := Block82176.hc11052897, hpExp := Block82176.hpExp1052897, ht := by decide },
  { original := ⟨82268, by norm_num⟩, p := 1052899, hp := Block82176.hp1052899, r := 34361, t := 293806, hrt := by decide, hc1 := Block82176.hc11052899, hpExp := Block82176.hpExp1052899, ht := by decide },
  { original := ⟨82269, by norm_num⟩, p := 1052939, hp := Block82176.hp1052939, r := 283394, t := 508753, hrt := by decide, hc1 := Block82176.hc11052939, hpExp := Block82176.hpExp1052939, ht := by decide },
  { original := ⟨82270, by norm_num⟩, p := 1052939, hp := Block82176.hp1052939, r := 347942, t := 299953, hrt := by decide, hc1 := Block82176.hc11052939, hpExp := Block82176.hpExp1052939, ht := by decide },
  { original := ⟨82271, by norm_num⟩, p := 1052939, hp := Block82176.hp1052939, r := 430522, t := 244233, hrt := by decide, hc1 := Block82176.hc11052939, hpExp := Block82176.hpExp1052939, ht := by decide },
  { original := ⟨82272, by norm_num⟩, p := 1052981, hp := Block82176.hp1052981, r := 787413, t := 42675, hrt := by decide, hc1 := Block82176.hc11052981, hpExp := Block82176.hpExp1052981, ht := by decide },
  { original := ⟨82273, by norm_num⟩, p := 1053007, hp := Block82176.hp1053007, r := 139149, t := 112723, hrt := by decide, hc1 := Block82176.hc11053007, hpExp := Block82176.hpExp1053007, ht := by decide },
  { original := ⟨82274, by norm_num⟩, p := 1053007, hp := Block82176.hp1053007, r := 447993, t := 461066, hrt := by decide, hc1 := Block82176.hc11053007, hpExp := Block82176.hpExp1053007, ht := by decide },
  { original := ⟨82275, by norm_num⟩, p := 1053007, hp := Block82176.hp1053007, r := 772713, t := 479218, hrt := by decide, hc1 := Block82176.hc11053007, hpExp := Block82176.hpExp1053007, ht := by decide },
  { original := ⟨82276, by norm_num⟩, p := 1053061, hp := Block82176.hp1053061, r := 745081, t := 337869, hrt := by decide, hc1 := Block82176.hc11053061, hpExp := Block82176.hpExp1053061, ht := by decide },
  { original := ⟨82277, by norm_num⟩, p := 1053067, hp := Block82176.hp1053067, r := 794837, t := 36472, hrt := by decide, hc1 := Block82176.hc11053067, hpExp := Block82176.hpExp1053067, ht := by decide },
  { original := ⟨82278, by norm_num⟩, p := 1053089, hp := Block82176.hp1053089, r := 904669, t := 223217, hrt := by decide, hc1 := Block82176.hc11053089, hpExp := Block82176.hpExp1053089, ht := by decide },
  { original := ⟨82279, by norm_num⟩, p := 1053179, hp := Block82176.hp1053179, r := 313097, t := 974425, hrt := by decide, hc1 := Block82176.hc11053179, hpExp := Block82176.hpExp1053179, ht := by decide },
  { original := ⟨82280, by norm_num⟩, p := 1053179, hp := Block82176.hp1053179, r := 440159, t := 948286, hrt := by decide, hc1 := Block82176.hc11053179, hpExp := Block82176.hpExp1053179, ht := by decide },
  { original := ⟨82281, by norm_num⟩, p := 1053179, hp := Block82176.hp1053179, r := 1039485, t := 183647, hrt := by decide, hc1 := Block82176.hc11053179, hpExp := Block82176.hpExp1053179, ht := by decide },
  { original := ⟨82282, by norm_num⟩, p := 1053181, hp := Block82176.hp1053181, r := 111037, t := 633583, hrt := by decide, hc1 := Block82176.hc11053181, hpExp := Block82176.hpExp1053181, ht := by decide },
  { original := ⟨82283, by norm_num⟩, p := 1053197, hp := Block82176.hp1053197, r := 78908, t := 341512, hrt := by decide, hc1 := Block82176.hc11053197, hpExp := Block82176.hpExp1053197, ht := by decide },
  { original := ⟨82284, by norm_num⟩, p := 1053197, hp := Block82176.hp1053197, r := 108154, t := 434760, hrt := by decide, hc1 := Block82176.hc11053197, hpExp := Block82176.hpExp1053197, ht := by decide },
  { original := ⟨82285, by norm_num⟩, p := 1053197, hp := Block82176.hp1053197, r := 627017, t := 276925, hrt := by decide, hc1 := Block82176.hc11053197, hpExp := Block82176.hpExp1053197, ht := by decide },
  { original := ⟨82286, by norm_num⟩, p := 1053257, hp := Block82176.hp1053257, r := 35994, t := 169501, hrt := by decide, hc1 := Block82176.hc11053257, hpExp := Block82176.hpExp1053257, ht := by decide },
  { original := ⟨82287, by norm_num⟩, p := 1053257, hp := Block82176.hp1053257, r := 131034, t := 526827, hrt := by decide, hc1 := Block82176.hc11053257, hpExp := Block82176.hpExp1053257, ht := by decide },
  { original := ⟨82288, by norm_num⟩, p := 1053257, hp := Block82176.hp1053257, r := 750525, t := 356929, hrt := by decide, hc1 := Block82176.hc11053257, hpExp := Block82176.hpExp1053257, ht := by decide },
  { original := ⟨82289, by norm_num⟩, p := 1053259, hp := Block82176.hp1053259, r := 654505, t := 364086, hrt := by decide, hc1 := Block82176.hc11053259, hpExp := Block82176.hpExp1053259, ht := by decide },
  { original := ⟨82290, by norm_num⟩, p := 1053259, hp := Block82176.hp1053259, r := 841064, t := 277199, hrt := by decide, hc1 := Block82176.hc11053259, hpExp := Block82176.hpExp1053259, ht := by decide },
  { original := ⟨82291, by norm_num⟩, p := 1053259, hp := Block82176.hp1053259, r := 937810, t := 411974, hrt := by decide, hc1 := Block82176.hc11053259, hpExp := Block82176.hpExp1053259, ht := by decide },
  { original := ⟨82292, by norm_num⟩, p := 1053263, hp := Block82176.hp1053263, r := 694857, t := 391478, hrt := by decide, hc1 := Block82176.hc11053263, hpExp := Block82176.hpExp1053263, ht := by decide },
  { original := ⟨82293, by norm_num⟩, p := 1053263, hp := Block82176.hp1053263, r := 974412, t := 474600, hrt := by decide, hc1 := Block82176.hc11053263, hpExp := Block82176.hpExp1053263, ht := by decide },
  { original := ⟨82294, by norm_num⟩, p := 1053263, hp := Block82176.hp1053263, r := 1014401, t := 187185, hrt := by decide, hc1 := Block82176.hc11053263, hpExp := Block82176.hpExp1053263, ht := by decide },
  { original := ⟨82295, by norm_num⟩, p := 1053271, hp := Block82176.hp1053271, r := 285390, t := 606457, hrt := by decide, hc1 := Block82176.hc11053271, hpExp := Block82176.hpExp1053271, ht := by decide },
  { original := ⟨82296, by norm_num⟩, p := 1053293, hp := Block82176.hp1053293, r := 451141, t := 554497, hrt := by decide, hc1 := Block82176.hc11053293, hpExp := Block82176.hpExp1053293, ht := by decide },
  { original := ⟨82297, by norm_num⟩, p := 1053319, hp := Block82176.hp1053319, r := 388874, t := 352819, hrt := by decide, hc1 := Block82176.hc11053319, hpExp := Block82176.hpExp1053319, ht := by decide },
  { original := ⟨82298, by norm_num⟩, p := 1053319, hp := Block82176.hp1053319, r := 558175, t := 851503, hrt := by decide, hc1 := Block82176.hc11053319, hpExp := Block82176.hpExp1053319, ht := by decide },
  { original := ⟨82299, by norm_num⟩, p := 1053319, hp := Block82176.hp1053319, r := 625318, t := 902316, hrt := by decide, hc1 := Block82176.hc11053319, hpExp := Block82176.hpExp1053319, ht := by decide },
  { original := ⟨82300, by norm_num⟩, p := 1053361, hp := Block82176.hp1053361, r := 922941, t := 718911, hrt := by decide, hc1 := Block82176.hc11053361, hpExp := Block82176.hpExp1053361, ht := by decide },
  { original := ⟨82301, by norm_num⟩, p := 1053383, hp := Block82176.hp1053383, r := 89075, t := 432849, hrt := by decide, hc1 := Block82176.hc11053383, hpExp := Block82176.hpExp1053383, ht := by decide },
  { original := ⟨82302, by norm_num⟩, p := 1053401, hp := Block82176.hp1053401, r := 815078, t := 1046992, hrt := by decide, hc1 := Block82176.hc11053401, hpExp := Block82176.hpExp1053401, ht := by decide },
  { original := ⟨82303, by norm_num⟩, p := 1053407, hp := Block82176.hp1053407, r := 249756, t := 89479, hrt := by decide, hc1 := Block82176.hc11053407, hpExp := Block82176.hpExp1053407, ht := by decide },
  { original := ⟨82304, by norm_num⟩, p := 1053421, hp := Block82176.hp1053421, r := 23542, t := 770349, hrt := by decide, hc1 := Block82176.hc11053421, hpExp := Block82176.hpExp1053421, ht := by decide },
  { original := ⟨82305, by norm_num⟩, p := 1053449, hp := Block82176.hp1053449, r := 799434, t := 793240, hrt := by decide, hc1 := Block82176.hc11053449, hpExp := Block82176.hpExp1053449, ht := by decide },
  { original := ⟨82306, by norm_num⟩, p := 1053461, hp := Block82176.hp1053461, r := 371017, t := 800534, hrt := by decide, hc1 := Block82176.hc11053461, hpExp := Block82176.hpExp1053461, ht := by decide },
  { original := ⟨82307, by norm_num⟩, p := 1053467, hp := Block82176.hp1053467, r := 422965, t := 184133, hrt := by decide, hc1 := Block82176.hc11053467, hpExp := Block82176.hpExp1053467, ht := by decide },
  { original := ⟨82308, by norm_num⟩, p := 1053491, hp := Block82176.hp1053491, r := 946303, t := 604842, hrt := by decide, hc1 := Block82176.hc11053491, hpExp := Block82176.hpExp1053491, ht := by decide },
  { original := ⟨82309, by norm_num⟩, p := 1053497, hp := Block82176.hp1053497, r := 941145, t := 891880, hrt := by decide, hc1 := Block82176.hc11053497, hpExp := Block82176.hpExp1053497, ht := by decide },
  { original := ⟨82310, by norm_num⟩, p := 1053551, hp := Block82176.hp1053551, r := 316079, t := 321687, hrt := by decide, hc1 := Block82176.hc11053551, hpExp := Block82176.hpExp1053551, ht := by decide },
  { original := ⟨82311, by norm_num⟩, p := 1053557, hp := Block82176.hp1053557, r := 192504, t := 647357, hrt := by decide, hc1 := Block82176.hc11053557, hpExp := Block82176.hpExp1053557, ht := by decide },
  { original := ⟨82312, by norm_num⟩, p := 1053571, hp := Block82176.hp1053571, r := 447394, t := 841479, hrt := by decide, hc1 := Block82176.hc11053571, hpExp := Block82176.hpExp1053571, ht := by decide },
  { original := ⟨82313, by norm_num⟩, p := 1053581, hp := Block82176.hp1053581, r := 656931, t := 145678, hrt := by decide, hc1 := Block82176.hc11053581, hpExp := Block82176.hpExp1053581, ht := by decide },
  { original := ⟨82314, by norm_num⟩, p := 1053589, hp := Block82176.hp1053589, r := 904765, t := 178882, hrt := by decide, hc1 := Block82176.hc11053589, hpExp := Block82176.hpExp1053589, ht := by decide },
  { original := ⟨82315, by norm_num⟩, p := 1053593, hp := Block82176.hp1053593, r := 3779, t := 531854, hrt := by decide, hc1 := Block82176.hc11053593, hpExp := Block82176.hpExp1053593, ht := by decide },
  { original := ⟨82316, by norm_num⟩, p := 1053593, hp := Block82176.hp1053593, r := 91069, t := 615392, hrt := by decide, hc1 := Block82176.hc11053593, hpExp := Block82176.hpExp1053593, ht := by decide },
  { original := ⟨82317, by norm_num⟩, p := 1053593, hp := Block82176.hp1053593, r := 355391, t := 959940, hrt := by decide, hc1 := Block82176.hc11053593, hpExp := Block82176.hpExp1053593, ht := by decide },
  { original := ⟨82318, by norm_num⟩, p := 1053691, hp := Block82176.hp1053691, r := 995560, t := 811045, hrt := by decide, hc1 := Block82176.hc11053691, hpExp := Block82176.hpExp1053691, ht := by decide },
  { original := ⟨82319, by norm_num⟩, p := 1053697, hp := Block82176.hp1053697, r := 351916, t := 826338, hrt := by decide, hc1 := Block82176.hc11053697, hpExp := Block82176.hpExp1053697, ht := by decide },
  { original := ⟨82320, by norm_num⟩, p := 1053697, hp := Block82176.hp1053697, r := 400586, t := 527944, hrt := by decide, hc1 := Block82176.hc11053697, hpExp := Block82176.hpExp1053697, ht := by decide },
  { original := ⟨82321, by norm_num⟩, p := 1053697, hp := Block82176.hp1053697, r := 462282, t := 753112, hrt := by decide, hc1 := Block82176.hc11053697, hpExp := Block82176.hpExp1053697, ht := by decide },
  { original := ⟨82322, by norm_num⟩, p := 1053707, hp := Block82176.hp1053707, r := 306595, t := 994697, hrt := by decide, hc1 := Block82176.hc11053707, hpExp := Block82176.hpExp1053707, ht := by decide },
  { original := ⟨82323, by norm_num⟩, p := 1053737, hp := Block82176.hp1053737, r := 1052469, t := 944159, hrt := by decide, hc1 := Block82176.hc11053737, hpExp := Block82176.hpExp1053737, ht := by decide },
  { original := ⟨82324, by norm_num⟩, p := 1053739, hp := Block82176.hp1053739, r := 18476, t := 1037375, hrt := by decide, hc1 := Block82176.hc11053739, hpExp := Block82176.hpExp1053739, ht := by decide },
  { original := ⟨82325, by norm_num⟩, p := 1053749, hp := Block82176.hp1053749, r := 270748, t := 547104, hrt := by decide, hc1 := Block82176.hc11053749, hpExp := Block82176.hpExp1053749, ht := by decide },
  { original := ⟨82326, by norm_num⟩, p := 1053757, hp := Block82176.hp1053757, r := 730774, t := 740209, hrt := by decide, hc1 := Block82176.hc11053757, hpExp := Block82176.hpExp1053757, ht := by decide },
  { original := ⟨82327, by norm_num⟩, p := 1053817, hp := Block82176.hp1053817, r := 685414, t := 509077, hrt := by decide, hc1 := Block82176.hc11053817, hpExp := Block82176.hpExp1053817, ht := by decide },
  { original := ⟨82328, by norm_num⟩, p := 1053821, hp := Block82176.hp1053821, r := 347351, t := 13424, hrt := by decide, hc1 := Block82176.hc11053821, hpExp := Block82176.hpExp1053821, ht := by decide },
  { original := ⟨82329, by norm_num⟩, p := 1053827, hp := Block82176.hp1053827, r := 1522, t := 576245, hrt := by decide, hc1 := Block82176.hc11053827, hpExp := Block82176.hpExp1053827, ht := by decide },
  { original := ⟨82330, by norm_num⟩, p := 1053863, hp := Block82176.hp1053863, r := 580064, t := 827601, hrt := by decide, hc1 := Block82176.hc11053863, hpExp := Block82176.hpExp1053863, ht := by decide },
  { original := ⟨82331, by norm_num⟩, p := 1053967, hp := Block82176.hp1053967, r := 510067, t := 1016739, hrt := by decide, hc1 := Block82176.hc11053967, hpExp := Block82176.hpExp1053967, ht := by decide },
  { original := ⟨82332, by norm_num⟩, p := 1053989, hp := Block82176.hp1053989, r := 1010344, t := 677105, hrt := by decide, hc1 := Block82176.hc11053989, hpExp := Block82176.hpExp1053989, ht := by decide },
  { original := ⟨82333, by norm_num⟩, p := 1053991, hp := Block82176.hp1053991, r := 670378, t := 729605, hrt := by decide, hc1 := Block82176.hc11053991, hpExp := Block82176.hpExp1053991, ht := by decide },
  { original := ⟨82334, by norm_num⟩, p := 1054003, hp := Block82176.hp1054003, r := 168819, t := 582346, hrt := by decide, hc1 := Block82176.hc11054003, hpExp := Block82176.hpExp1054003, ht := by decide },
  { original := ⟨82335, by norm_num⟩, p := 1054003, hp := Block82176.hp1054003, r := 293436, t := 432458, hrt := by decide, hc1 := Block82176.hc11054003, hpExp := Block82176.hpExp1054003, ht := by decide },
  { original := ⟨82336, by norm_num⟩, p := 1054003, hp := Block82176.hp1054003, r := 842369, t := 39199, hrt := by decide, hc1 := Block82176.hc11054003, hpExp := Block82176.hpExp1054003, ht := by decide },
  { original := ⟨82337, by norm_num⟩, p := 1054007, hp := Block82176.hp1054007, r := 210557, t := 693691, hrt := by decide, hc1 := Block82176.hc11054007, hpExp := Block82176.hpExp1054007, ht := by decide },
  { original := ⟨82338, by norm_num⟩, p := 1054013, hp := Block82176.hp1054013, r := 879903, t := 805142, hrt := by decide, hc1 := Block82176.hc11054013, hpExp := Block82176.hpExp1054013, ht := by decide },
  { original := ⟨82339, by norm_num⟩, p := 1054033, hp := Block82176.hp1054033, r := 538074, t := 119621, hrt := by decide, hc1 := Block82176.hc11054033, hpExp := Block82176.hpExp1054033, ht := by decide },
  { original := ⟨82340, by norm_num⟩, p := 1054043, hp := Block82176.hp1054043, r := 639534, t := 192709, hrt := by decide, hc1 := Block82176.hc11054043, hpExp := Block82176.hpExp1054043, ht := by decide },
  { original := ⟨82341, by norm_num⟩, p := 1054061, hp := Block82176.hp1054061, r := 889979, t := 179016, hrt := by decide, hc1 := Block82176.hc11054061, hpExp := Block82176.hpExp1054061, ht := by decide },
  { original := ⟨82342, by norm_num⟩, p := 1054073, hp := Block82176.hp1054073, r := 289575, t := 751152, hrt := by decide, hc1 := Block82176.hc11054073, hpExp := Block82176.hpExp1054073, ht := by decide },
  { original := ⟨82343, by norm_num⟩, p := 1054073, hp := Block82176.hp1054073, r := 544184, t := 194471, hrt := by decide, hc1 := Block82176.hc11054073, hpExp := Block82176.hpExp1054073, ht := by decide },
  { original := ⟨82344, by norm_num⟩, p := 1054073, hp := Block82176.hp1054073, r := 854373, t := 108450, hrt := by decide, hc1 := Block82176.hc11054073, hpExp := Block82176.hpExp1054073, ht := by decide },
  { original := ⟨82345, by norm_num⟩, p := 1054091, hp := Block82176.hp1054091, r := 441356, t := 316322, hrt := by decide, hc1 := Block82176.hc11054091, hpExp := Block82176.hpExp1054091, ht := by decide },
  { original := ⟨82346, by norm_num⟩, p := 1054091, hp := Block82176.hp1054091, r := 544260, t := 482219, hrt := by decide, hc1 := Block82176.hc11054091, hpExp := Block82176.hpExp1054091, ht := by decide },
  { original := ⟨82347, by norm_num⟩, p := 1054091, hp := Block82176.hp1054091, r := 726844, t := 255550, hrt := by decide, hc1 := Block82176.hc11054091, hpExp := Block82176.hpExp1054091, ht := by decide },
  { original := ⟨82348, by norm_num⟩, p := 1054169, hp := Block82176.hp1054169, r := 308504, t := 31356, hrt := by decide, hc1 := Block82176.hc11054169, hpExp := Block82176.hpExp1054169, ht := by decide },
  { original := ⟨82349, by norm_num⟩, p := 1054169, hp := Block82176.hp1054169, r := 451709, t := 326013, hrt := by decide, hc1 := Block82176.hc11054169, hpExp := Block82176.hpExp1054169, ht := by decide },
  { original := ⟨82350, by norm_num⟩, p := 1054169, hp := Block82176.hp1054169, r := 748805, t := 696800, hrt := by decide, hc1 := Block82176.hc11054169, hpExp := Block82176.hpExp1054169, ht := by decide },
  { original := ⟨82351, by norm_num⟩, p := 1054171, hp := Block82176.hp1054171, r := 8369, t := 625793, hrt := by decide, hc1 := Block82176.hc11054171, hpExp := Block82176.hpExp1054171, ht := by decide },
  { original := ⟨82352, by norm_num⟩, p := 1054199, hp := Block82176.hp1054199, r := 131581, t := 124509, hrt := by decide, hc1 := Block82176.hc11054199, hpExp := Block82176.hpExp1054199, ht := by decide },
  { original := ⟨82353, by norm_num⟩, p := 1054199, hp := Block82176.hp1054199, r := 687296, t := 923413, hrt := by decide, hc1 := Block82176.hc11054199, hpExp := Block82176.hpExp1054199, ht := by decide },
  { original := ⟨82354, by norm_num⟩, p := 1054199, hp := Block82176.hp1054199, r := 997752, t := 6277, hrt := by decide, hc1 := Block82176.hc11054199, hpExp := Block82176.hpExp1054199, ht := by decide },
  { original := ⟨82355, by norm_num⟩, p := 1054201, hp := Block82176.hp1054201, r := 1043035, t := 857085, hrt := by decide, hc1 := Block82176.hc11054201, hpExp := Block82176.hpExp1054201, ht := by decide },
  { original := ⟨82356, by norm_num⟩, p := 1054213, hp := Block82176.hp1054213, r := 681966, t := 309215, hrt := by decide, hc1 := Block82176.hc11054213, hpExp := Block82176.hpExp1054213, ht := by decide },
  { original := ⟨82357, by norm_num⟩, p := 1054219, hp := Block82176.hp1054219, r := 467816, t := 134256, hrt := by decide, hc1 := Block82176.hc11054219, hpExp := Block82176.hpExp1054219, ht := by decide },
  { original := ⟨82358, by norm_num⟩, p := 1054219, hp := Block82176.hp1054219, r := 620563, t := 816881, hrt := by decide, hc1 := Block82176.hc11054219, hpExp := Block82176.hpExp1054219, ht := by decide },
  { original := ⟨82359, by norm_num⟩, p := 1054219, hp := Block82176.hp1054219, r := 1007215, t := 103082, hrt := by decide, hc1 := Block82176.hc11054219, hpExp := Block82176.hpExp1054219, ht := by decide },
  { original := ⟨82360, by norm_num⟩, p := 1054243, hp := Block82176.hp1054243, r := 349425, t := 193818, hrt := by decide, hc1 := Block82176.hc11054243, hpExp := Block82176.hpExp1054243, ht := by decide },
  { original := ⟨82361, by norm_num⟩, p := 1054243, hp := Block82176.hp1054243, r := 593666, t := 904627, hrt := by decide, hc1 := Block82176.hc11054243, hpExp := Block82176.hpExp1054243, ht := by decide },
  { original := ⟨82362, by norm_num⟩, p := 1054243, hp := Block82176.hp1054243, r := 979155, t := 1010041, hrt := by decide, hc1 := Block82176.hc11054243, hpExp := Block82176.hpExp1054243, ht := by decide },
  { original := ⟨82363, by norm_num⟩, p := 1054267, hp := Block82176.hp1054267, r := 130621, t := 999489, hrt := by decide, hc1 := Block82176.hc11054267, hpExp := Block82176.hpExp1054267, ht := by decide },
  { original := ⟨82364, by norm_num⟩, p := 1054301, hp := Block82176.hp1054301, r := 820925, t := 247503, hrt := by decide, hc1 := Block82176.hc11054301, hpExp := Block82176.hpExp1054301, ht := by decide },
  { original := ⟨82365, by norm_num⟩, p := 1054303, hp := Block82176.hp1054303, r := 264312, t := 291193, hrt := by decide, hc1 := Block82176.hc11054303, hpExp := Block82176.hpExp1054303, ht := by decide },
  { original := ⟨82366, by norm_num⟩, p := 1054303, hp := Block82176.hp1054303, r := 487593, t := 498864, hrt := by decide, hc1 := Block82176.hc11054303, hpExp := Block82176.hpExp1054303, ht := by decide },
  { original := ⟨82367, by norm_num⟩, p := 1054303, hp := Block82176.hp1054303, r := 755452, t := 264246, hrt := by decide, hc1 := Block82176.hc11054303, hpExp := Block82176.hpExp1054303, ht := by decide },
  { original := ⟨82368, by norm_num⟩, p := 1054309, hp := Block82176.hp1054309, r := 628562, t := 1026353, hrt := by decide, hc1 := Block82176.hc11054309, hpExp := Block82176.hpExp1054309, ht := by decide },
  { original := ⟨82369, by norm_num⟩, p := 1054321, hp := Block82176.hp1054321, r := 333505, t := 617235, hrt := by decide, hc1 := Block82176.hc11054321, hpExp := Block82176.hpExp1054321, ht := by decide },
  { original := ⟨82370, by norm_num⟩, p := 1054321, hp := Block82176.hp1054321, r := 856971, t := 1804, hrt := by decide, hc1 := Block82176.hc11054321, hpExp := Block82176.hpExp1054321, ht := by decide },
  { original := ⟨82371, by norm_num⟩, p := 1054321, hp := Block82176.hp1054321, r := 871029, t := 435282, hrt := by decide, hc1 := Block82176.hc11054321, hpExp := Block82176.hpExp1054321, ht := by decide },
  { original := ⟨82372, by norm_num⟩, p := 1054337, hp := Block82176.hp1054337, r := 155772, t := 596487, hrt := by decide, hc1 := Block82176.hc11054337, hpExp := Block82176.hpExp1054337, ht := by decide },
  { original := ⟨82373, by norm_num⟩, p := 1054337, hp := Block82176.hp1054337, r := 922339, t := 913306, hrt := by decide, hc1 := Block82176.hc11054337, hpExp := Block82176.hpExp1054337, ht := by decide },
  { original := ⟨82374, by norm_num⟩, p := 1054337, hp := Block82176.hp1054337, r := 941554, t := 598881, hrt := by decide, hc1 := Block82176.hc11054337, hpExp := Block82176.hpExp1054337, ht := by decide },
  { original := ⟨82375, by norm_num⟩, p := 1054363, hp := Block82176.hp1054363, r := 225664, t := 159852, hrt := by decide, hc1 := Block82176.hc11054363, hpExp := Block82176.hpExp1054363, ht := by decide },
  { original := ⟨82376, by norm_num⟩, p := 1054369, hp := Block82176.hp1054369, r := 803857, t := 183707, hrt := by decide, hc1 := Block82176.hc11054369, hpExp := Block82176.hpExp1054369, ht := by decide },
  { original := ⟨82377, by norm_num⟩, p := 1054381, hp := Block82176.hp1054381, r := 638628, t := 416648, hrt := by decide, hc1 := Block82176.hc11054381, hpExp := Block82176.hpExp1054381, ht := by decide },
  { original := ⟨82378, by norm_num⟩, p := 1054423, hp := Block82176.hp1054423, r := 903564, t := 706349, hrt := by decide, hc1 := Block82176.hc11054423, hpExp := Block82176.hpExp1054423, ht := by decide },
  { original := ⟨82379, by norm_num⟩, p := 1054423, hp := Block82176.hp1054423, r := 994259, t := 438514, hrt := by decide, hc1 := Block82176.hc11054423, hpExp := Block82176.hpExp1054423, ht := by decide },
  { original := ⟨82380, by norm_num⟩, p := 1054423, hp := Block82176.hp1054423, r := 1042534, t := 963983, hrt := by decide, hc1 := Block82176.hc11054423, hpExp := Block82176.hpExp1054423, ht := by decide },
  { original := ⟨82381, by norm_num⟩, p := 1054439, hp := Block82176.hp1054439, r := 566088, t := 509962, hrt := by decide, hc1 := Block82176.hc11054439, hpExp := Block82176.hpExp1054439, ht := by decide },
  { original := ⟨82382, by norm_num⟩, p := 1054441, hp := Block82176.hp1054441, r := 909209, t := 356904, hrt := by decide, hc1 := Block82176.hc11054441, hpExp := Block82176.hpExp1054441, ht := by decide },
  { original := ⟨82383, by norm_num⟩, p := 1054477, hp := Block82176.hp1054477, r := 92781, t := 622471, hrt := by decide, hc1 := Block82176.hc11054477, hpExp := Block82176.hpExp1054477, ht := by decide },
  { original := ⟨82384, by norm_num⟩, p := 1054483, hp := Block82176.hp1054483, r := 849938, t := 1044411, hrt := by decide, hc1 := Block82176.hc11054483, hpExp := Block82176.hpExp1054483, ht := by decide },
  { original := ⟨82385, by norm_num⟩, p := 1054523, hp := Block82176.hp1054523, r := 857974, t := 386289, hrt := by decide, hc1 := Block82176.hc11054523, hpExp := Block82176.hpExp1054523, ht := by decide },
  { original := ⟨82386, by norm_num⟩, p := 1054549, hp := Block82176.hp1054549, r := 690940, t := 378752, hrt := by decide, hc1 := Block82176.hc11054549, hpExp := Block82176.hpExp1054549, ht := by decide },
  { original := ⟨82387, by norm_num⟩, p := 1054577, hp := Block82176.hp1054577, r := 101121, t := 507069, hrt := by decide, hc1 := Block82176.hc11054577, hpExp := Block82176.hpExp1054577, ht := by decide },
  { original := ⟨82388, by norm_num⟩, p := 1054577, hp := Block82176.hp1054577, r := 543004, t := 272235, hrt := by decide, hc1 := Block82176.hc11054577, hpExp := Block82176.hpExp1054577, ht := by decide },
  { original := ⟨82389, by norm_num⟩, p := 1054577, hp := Block82176.hp1054577, r := 952357, t := 275273, hrt := by decide, hc1 := Block82176.hc11054577, hpExp := Block82176.hpExp1054577, ht := by decide },
  { original := ⟨82390, by norm_num⟩, p := 1054583, hp := Block82176.hp1054583, r := 730414, t := 139021, hrt := by decide, hc1 := Block82176.hc11054583, hpExp := Block82176.hpExp1054583, ht := by decide },
  { original := ⟨82391, by norm_num⟩, p := 1054597, hp := Block82176.hp1054597, r := 714746, t := 298887, hrt := by decide, hc1 := Block82176.hc11054597, hpExp := Block82176.hpExp1054597, ht := by decide },
  { original := ⟨82392, by norm_num⟩, p := 1054607, hp := Block82176.hp1054607, r := 215532, t := 373195, hrt := by decide, hc1 := Block82176.hc11054607, hpExp := Block82176.hpExp1054607, ht := by decide },
  { original := ⟨82393, by norm_num⟩, p := 1054609, hp := Block82176.hp1054609, r := 201502, t := 370548, hrt := by decide, hc1 := Block82176.hc11054609, hpExp := Block82176.hpExp1054609, ht := by decide },
  { original := ⟨82394, by norm_num⟩, p := 1054621, hp := Block82176.hp1054621, r := 545875, t := 825624, hrt := by decide, hc1 := Block82176.hc11054621, hpExp := Block82176.hpExp1054621, ht := by decide },
  { original := ⟨82395, by norm_num⟩, p := 1054621, hp := Block82176.hp1054621, r := 689567, t := 967784, hrt := by decide, hc1 := Block82176.hc11054621, hpExp := Block82176.hpExp1054621, ht := by decide },
  { original := ⟨82396, by norm_num⟩, p := 1054621, hp := Block82176.hp1054621, r := 1027941, t := 315834, hrt := by decide, hc1 := Block82176.hc11054621, hpExp := Block82176.hpExp1054621, ht := by decide },
  { original := ⟨82397, by norm_num⟩, p := 1054639, hp := Block82176.hp1054639, r := 568000, t := 1043571, hrt := by decide, hc1 := Block82176.hc11054639, hpExp := Block82176.hpExp1054639, ht := by decide },
  { original := ⟨82398, by norm_num⟩, p := 1054649, hp := Block82176.hp1054649, r := 23986, t := 1054304, hrt := by decide, hc1 := Block82176.hc11054649, hpExp := Block82176.hpExp1054649, ht := by decide },
  { original := ⟨82399, by norm_num⟩, p := 1054649, hp := Block82176.hp1054649, r := 113595, t := 159719, hrt := by decide, hc1 := Block82176.hc11054649, hpExp := Block82176.hpExp1054649, ht := by decide },
  { original := ⟨82400, by norm_num⟩, p := 1054649, hp := Block82176.hp1054649, r := 774576, t := 895275, hrt := by decide, hc1 := Block82176.hc11054649, hpExp := Block82176.hpExp1054649, ht := by decide },
  { original := ⟨82401, by norm_num⟩, p := 1054673, hp := Block82176.hp1054673, r := 537479, t := 1021128, hrt := by decide, hc1 := Block82176.hc11054673, hpExp := Block82176.hpExp1054673, ht := by decide },
  { original := ⟨82402, by norm_num⟩, p := 1054679, hp := Block82176.hp1054679, r := 294983, t := 953282, hrt := by decide, hc1 := Block82176.hc11054679, hpExp := Block82176.hpExp1054679, ht := by decide },
  { original := ⟨82403, by norm_num⟩, p := 1054679, hp := Block82176.hp1054679, r := 385962, t := 481553, hrt := by decide, hc1 := Block82176.hc11054679, hpExp := Block82176.hpExp1054679, ht := by decide },
  { original := ⟨82404, by norm_num⟩, p := 1054679, hp := Block82176.hp1054679, r := 588912, t := 674523, hrt := by decide, hc1 := Block82176.hc11054679, hpExp := Block82176.hpExp1054679, ht := by decide },
  { original := ⟨82405, by norm_num⟩, p := 1054721, hp := Block82176.hp1054721, r := 225733, t := 165503, hrt := by decide, hc1 := Block82176.hc11054721, hpExp := Block82176.hpExp1054721, ht := by decide },
  { original := ⟨82406, by norm_num⟩, p := 1054721, hp := Block82176.hp1054721, r := 975590, t := 762728, hrt := by decide, hc1 := Block82176.hc11054721, hpExp := Block82176.hpExp1054721, ht := by decide },
  { original := ⟨82407, by norm_num⟩, p := 1054721, hp := Block82176.hp1054721, r := 986161, t := 126490, hrt := by decide, hc1 := Block82176.hc11054721, hpExp := Block82176.hpExp1054721, ht := by decide },
  { original := ⟨82408, by norm_num⟩, p := 1054723, hp := Block82176.hp1054723, r := 930003, t := 29811, hrt := by decide, hc1 := Block82176.hc11054723, hpExp := Block82176.hpExp1054723, ht := by decide },
  { original := ⟨82409, by norm_num⟩, p := 1054733, hp := Block82176.hp1054733, r := 414922, t := 485487, hrt := by decide, hc1 := Block82176.hc11054733, hpExp := Block82176.hpExp1054733, ht := by decide },
  { original := ⟨82410, by norm_num⟩, p := 1054733, hp := Block82176.hp1054733, r := 597090, t := 1034124, hrt := by decide, hc1 := Block82176.hc11054733, hpExp := Block82176.hpExp1054733, ht := by decide },
  { original := ⟨82411, by norm_num⟩, p := 1054733, hp := Block82176.hp1054733, r := 734379, t := 589855, hrt := by decide, hc1 := Block82176.hc11054733, hpExp := Block82176.hpExp1054733, ht := by decide },
  { original := ⟨82412, by norm_num⟩, p := 1054769, hp := Block82176.hp1054769, r := 504285, t := 318, hrt := by decide, hc1 := Block82176.hc11054769, hpExp := Block82176.hpExp1054769, ht := by decide },
  { original := ⟨82413, by norm_num⟩, p := 1054813, hp := Block82176.hp1054813, r := 891462, t := 109543, hrt := by decide, hc1 := Block82176.hc11054813, hpExp := Block82176.hpExp1054813, ht := by decide },
  { original := ⟨82414, by norm_num⟩, p := 1054831, hp := Block82176.hp1054831, r := 723793, t := 130564, hrt := by decide, hc1 := Block82176.hc11054831, hpExp := Block82176.hpExp1054831, ht := by decide },
  { original := ⟨82415, by norm_num⟩, p := 1054843, hp := Block82176.hp1054843, r := 324214, t := 1034507, hrt := by decide, hc1 := Block82176.hc11054843, hpExp := Block82176.hpExp1054843, ht := by decide },
  { original := ⟨82416, by norm_num⟩, p := 1054853, hp := Block82176.hp1054853, r := 478758, t := 256593, hrt := by decide, hc1 := Block82176.hc11054853, hpExp := Block82176.hpExp1054853, ht := by decide },
  { original := ⟨82417, by norm_num⟩, p := 1054927, hp := Block82176.hp1054927, r := 618653, t := 459838, hrt := by decide, hc1 := Block82176.hc11054927, hpExp := Block82176.hpExp1054927, ht := by decide },
  { original := ⟨82418, by norm_num⟩, p := 1054931, hp := Block82176.hp1054931, r := 531375, t := 311459, hrt := by decide, hc1 := Block82176.hc11054931, hpExp := Block82176.hpExp1054931, ht := by decide },
  { original := ⟨82419, by norm_num⟩, p := 1054951, hp := Block82176.hp1054951, r := 850176, t := 209802, hrt := by decide, hc1 := Block82176.hc11054951, hpExp := Block82176.hpExp1054951, ht := by decide },
  { original := ⟨82420, by norm_num⟩, p := 1054957, hp := Block82176.hp1054957, r := 489026, t := 520468, hrt := by decide, hc1 := Block82176.hc11054957, hpExp := Block82176.hpExp1054957, ht := by decide },
  { original := ⟨82421, by norm_num⟩, p := 1054957, hp := Block82176.hp1054957, r := 606871, t := 1027442, hrt := by decide, hc1 := Block82176.hc11054957, hpExp := Block82176.hpExp1054957, ht := by decide },
  { original := ⟨82422, by norm_num⟩, p := 1054957, hp := Block82176.hp1054957, r := 780937, t := 562004, hrt := by decide, hc1 := Block82176.hc11054957, hpExp := Block82176.hpExp1054957, ht := by decide },
  { original := ⟨82423, by norm_num⟩, p := 1054993, hp := Block82176.hp1054993, r := 740141, t := 380356, hrt := by decide, hc1 := Block82176.hc11054993, hpExp := Block82176.hpExp1054993, ht := by decide },
  { original := ⟨82424, by norm_num⟩, p := 1055017, hp := Block82176.hp1055017, r := 337679, t := 42611, hrt := by decide, hc1 := Block82176.hc11055017, hpExp := Block82176.hpExp1055017, ht := by decide },
  { original := ⟨82425, by norm_num⟩, p := 1055017, hp := Block82176.hp1055017, r := 587155, t := 639011, hrt := by decide, hc1 := Block82176.hc11055017, hpExp := Block82176.hpExp1055017, ht := by decide },
  { original := ⟨82426, by norm_num⟩, p := 1055017, hp := Block82176.hp1055017, r := 1018146, t := 373395, hrt := by decide, hc1 := Block82176.hc11055017, hpExp := Block82176.hpExp1055017, ht := by decide },
  { original := ⟨82427, by norm_num⟩, p := 1055039, hp := Block82176.hp1055039, r := 208590, t := 754098, hrt := by decide, hc1 := Block82176.hc11055039, hpExp := Block82176.hpExp1055039, ht := by decide },
  { original := ⟨82428, by norm_num⟩, p := 1055039, hp := Block82176.hp1055039, r := 446474, t := 760196, hrt := by decide, hc1 := Block82176.hc11055039, hpExp := Block82176.hpExp1055039, ht := by decide },
  { original := ⟨82429, by norm_num⟩, p := 1055039, hp := Block82176.hp1055039, r := 780278, t := 595784, hrt := by decide, hc1 := Block82176.hc11055039, hpExp := Block82176.hpExp1055039, ht := by decide },
  { original := ⟨82430, by norm_num⟩, p := 1055057, hp := Block82176.hp1055057, r := 81433, t := 243866, hrt := by decide, hc1 := Block82176.hc11055057, hpExp := Block82176.hpExp1055057, ht := by decide },
  { original := ⟨82431, by norm_num⟩, p := 1055063, hp := Block82176.hp1055063, r := 131626, t := 260632, hrt := by decide, hc1 := Block82176.hc11055063, hpExp := Block82176.hpExp1055063, ht := by decide },
  { original := ⟨82432, by norm_num⟩, p := 1055077, hp := Block82176.hp1055077, r := 156261, t := 737081, hrt := by decide, hc1 := Block82176.hc11055077, hpExp := Block82176.hpExp1055077, ht := by decide },
  { original := ⟨82433, by norm_num⟩, p := 1055137, hp := Block82176.hp1055137, r := 615045, t := 935912, hrt := by decide, hc1 := Block82176.hc11055137, hpExp := Block82176.hpExp1055137, ht := by decide },
  { original := ⟨82434, by norm_num⟩, p := 1055141, hp := Block82176.hp1055141, r := 252927, t := 694473, hrt := by decide, hc1 := Block82176.hc11055141, hpExp := Block82176.hpExp1055141, ht := by decide },
  { original := ⟨82435, by norm_num⟩, p := 1055141, hp := Block82176.hp1055141, r := 282753, t := 759488, hrt := by decide, hc1 := Block82176.hc11055141, hpExp := Block82176.hpExp1055141, ht := by decide },
  { original := ⟨82436, by norm_num⟩, p := 1055141, hp := Block82176.hp1055141, r := 596800, t := 656321, hrt := by decide, hc1 := Block82176.hc11055141, hpExp := Block82176.hpExp1055141, ht := by decide },
  { original := ⟨82437, by norm_num⟩, p := 1055143, hp := Block82176.hp1055143, r := 716280, t := 42231, hrt := by decide, hc1 := Block82176.hc11055143, hpExp := Block82176.hpExp1055143, ht := by decide },
  { original := ⟨82438, by norm_num⟩, p := 1055167, hp := Block82176.hp1055167, r := 600726, t := 408112, hrt := by decide, hc1 := Block82176.hc11055167, hpExp := Block82176.hpExp1055167, ht := by decide },
  { original := ⟨82439, by norm_num⟩, p := 1055191, hp := Block82176.hp1055191, r := 729138, t := 253883, hrt := by decide, hc1 := Block82176.hc11055191, hpExp := Block82176.hpExp1055191, ht := by decide },
  { original := ⟨82440, by norm_num⟩, p := 1055231, hp := Block82176.hp1055231, r := 30142, t := 273891, hrt := by decide, hc1 := Block82176.hc11055231, hpExp := Block82176.hpExp1055231, ht := by decide },
  { original := ⟨82441, by norm_num⟩, p := 1055251, hp := Block82176.hp1055251, r := 77077, t := 833839, hrt := by decide, hc1 := Block82176.hc11055251, hpExp := Block82176.hpExp1055251, ht := by decide },
  { original := ⟨82442, by norm_num⟩, p := 1055261, hp := Block82176.hp1055261, r := 1012613, t := 683057, hrt := by decide, hc1 := Block82176.hc11055261, hpExp := Block82176.hpExp1055261, ht := by decide },
  { original := ⟨82443, by norm_num⟩, p := 1055267, hp := Block82176.hp1055267, r := 209013, t := 507529, hrt := by decide, hc1 := Block82176.hc11055267, hpExp := Block82176.hpExp1055267, ht := by decide },
  { original := ⟨82444, by norm_num⟩, p := 1055267, hp := Block82176.hp1055267, r := 375493, t := 243468, hrt := by decide, hc1 := Block82176.hc11055267, hpExp := Block82176.hpExp1055267, ht := by decide },
  { original := ⟨82445, by norm_num⟩, p := 1055267, hp := Block82176.hp1055267, r := 956870, t := 304270, hrt := by decide, hc1 := Block82176.hc11055267, hpExp := Block82176.hpExp1055267, ht := by decide },
  { original := ⟨82446, by norm_num⟩, p := 1055269, hp := Block82176.hp1055269, r := 400345, t := 593570, hrt := by decide, hc1 := Block82176.hc11055269, hpExp := Block82176.hpExp1055269, ht := by decide },
  { original := ⟨82447, by norm_num⟩, p := 1055269, hp := Block82176.hp1055269, r := 457269, t := 737388, hrt := by decide, hc1 := Block82176.hc11055269, hpExp := Block82176.hpExp1055269, ht := by decide },
  { original := ⟨82448, by norm_num⟩, p := 1055269, hp := Block82176.hp1055269, r := 679361, t := 779580, hrt := by decide, hc1 := Block82176.hc11055269, hpExp := Block82176.hpExp1055269, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime82176 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert82176 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert82176_original : CertSeq 82176 cert82176 := by intro i; fin_cases i <;> rfl

theorem cert82176_rawRoot (i : Fin 256) : rawEval (cert82176 i).p (cert82176 i).r = 0 := by
  exact cert_rawRoot (cert82176 i)

@[simp] theorem prime82176_absNorm (i : Fin 256) :
    (prime82176 i).asIdeal.absNorm = (cert82176 i).p := by
  simp [prime82176]

@[simp] theorem prime82176_inertiaDeg (i : Fin 256) :
    (prime82176 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime82176]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert82176_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert82176_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime82176_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime82176_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
