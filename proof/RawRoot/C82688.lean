import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block82688
theorem hp1058479 : Nat.Prime 1058479 := by norm_num
theorem hc11058479 : (K28Cubic.c1 : ZMod 1058479) ≠ 0 := by decide
theorem hpExp1058479 : ¬ 1058479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058489 : Nat.Prime 1058489 := by norm_num
theorem hc11058489 : (K28Cubic.c1 : ZMod 1058489) ≠ 0 := by decide
theorem hpExp1058489 : ¬ 1058489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058507 : Nat.Prime 1058507 := by norm_num
theorem hc11058507 : (K28Cubic.c1 : ZMod 1058507) ≠ 0 := by decide
theorem hpExp1058507 : ¬ 1058507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058549 : Nat.Prime 1058549 := by norm_num
theorem hc11058549 : (K28Cubic.c1 : ZMod 1058549) ≠ 0 := by decide
theorem hpExp1058549 : ¬ 1058549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058567 : Nat.Prime 1058567 := by norm_num
theorem hc11058567 : (K28Cubic.c1 : ZMod 1058567) ≠ 0 := by decide
theorem hpExp1058567 : ¬ 1058567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058597 : Nat.Prime 1058597 := by norm_num
theorem hc11058597 : (K28Cubic.c1 : ZMod 1058597) ≠ 0 := by decide
theorem hpExp1058597 : ¬ 1058597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058627 : Nat.Prime 1058627 := by norm_num
theorem hc11058627 : (K28Cubic.c1 : ZMod 1058627) ≠ 0 := by decide
theorem hpExp1058627 : ¬ 1058627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058639 : Nat.Prime 1058639 := by norm_num
theorem hc11058639 : (K28Cubic.c1 : ZMod 1058639) ≠ 0 := by decide
theorem hpExp1058639 : ¬ 1058639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058663 : Nat.Prime 1058663 := by norm_num
theorem hc11058663 : (K28Cubic.c1 : ZMod 1058663) ≠ 0 := by decide
theorem hpExp1058663 : ¬ 1058663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058677 : Nat.Prime 1058677 := by norm_num
theorem hc11058677 : (K28Cubic.c1 : ZMod 1058677) ≠ 0 := by decide
theorem hpExp1058677 : ¬ 1058677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058683 : Nat.Prime 1058683 := by norm_num
theorem hc11058683 : (K28Cubic.c1 : ZMod 1058683) ≠ 0 := by decide
theorem hpExp1058683 : ¬ 1058683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058693 : Nat.Prime 1058693 := by norm_num
theorem hc11058693 : (K28Cubic.c1 : ZMod 1058693) ≠ 0 := by decide
theorem hpExp1058693 : ¬ 1058693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058731 : Nat.Prime 1058731 := by norm_num
theorem hc11058731 : (K28Cubic.c1 : ZMod 1058731) ≠ 0 := by decide
theorem hpExp1058731 : ¬ 1058731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058749 : Nat.Prime 1058749 := by norm_num
theorem hc11058749 : (K28Cubic.c1 : ZMod 1058749) ≠ 0 := by decide
theorem hpExp1058749 : ¬ 1058749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058753 : Nat.Prime 1058753 := by norm_num
theorem hc11058753 : (K28Cubic.c1 : ZMod 1058753) ≠ 0 := by decide
theorem hpExp1058753 : ¬ 1058753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058767 : Nat.Prime 1058767 := by norm_num
theorem hc11058767 : (K28Cubic.c1 : ZMod 1058767) ≠ 0 := by decide
theorem hpExp1058767 : ¬ 1058767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058773 : Nat.Prime 1058773 := by norm_num
theorem hc11058773 : (K28Cubic.c1 : ZMod 1058773) ≠ 0 := by decide
theorem hpExp1058773 : ¬ 1058773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058791 : Nat.Prime 1058791 := by norm_num
theorem hc11058791 : (K28Cubic.c1 : ZMod 1058791) ≠ 0 := by decide
theorem hpExp1058791 : ¬ 1058791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058803 : Nat.Prime 1058803 := by norm_num
theorem hc11058803 : (K28Cubic.c1 : ZMod 1058803) ≠ 0 := by decide
theorem hpExp1058803 : ¬ 1058803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058839 : Nat.Prime 1058839 := by norm_num
theorem hc11058839 : (K28Cubic.c1 : ZMod 1058839) ≠ 0 := by decide
theorem hpExp1058839 : ¬ 1058839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058921 : Nat.Prime 1058921 := by norm_num
theorem hc11058921 : (K28Cubic.c1 : ZMod 1058921) ≠ 0 := by decide
theorem hpExp1058921 : ¬ 1058921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058951 : Nat.Prime 1058951 := by norm_num
theorem hc11058951 : (K28Cubic.c1 : ZMod 1058951) ≠ 0 := by decide
theorem hpExp1058951 : ¬ 1058951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058983 : Nat.Prime 1058983 := by norm_num
theorem hc11058983 : (K28Cubic.c1 : ZMod 1058983) ≠ 0 := by decide
theorem hpExp1058983 : ¬ 1058983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1058999 : Nat.Prime 1058999 := by norm_num
theorem hc11058999 : (K28Cubic.c1 : ZMod 1058999) ≠ 0 := by decide
theorem hpExp1058999 : ¬ 1058999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1058999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059007 : Nat.Prime 1059007 := by norm_num
theorem hc11059007 : (K28Cubic.c1 : ZMod 1059007) ≠ 0 := by decide
theorem hpExp1059007 : ¬ 1059007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059017 : Nat.Prime 1059017 := by norm_num
theorem hc11059017 : (K28Cubic.c1 : ZMod 1059017) ≠ 0 := by decide
theorem hpExp1059017 : ¬ 1059017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059059 : Nat.Prime 1059059 := by norm_num
theorem hc11059059 : (K28Cubic.c1 : ZMod 1059059) ≠ 0 := by decide
theorem hpExp1059059 : ¬ 1059059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059061 : Nat.Prime 1059061 := by norm_num
theorem hc11059061 : (K28Cubic.c1 : ZMod 1059061) ≠ 0 := by decide
theorem hpExp1059061 : ¬ 1059061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059067 : Nat.Prime 1059067 := by norm_num
theorem hc11059067 : (K28Cubic.c1 : ZMod 1059067) ≠ 0 := by decide
theorem hpExp1059067 : ¬ 1059067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059073 : Nat.Prime 1059073 := by norm_num
theorem hc11059073 : (K28Cubic.c1 : ZMod 1059073) ≠ 0 := by decide
theorem hpExp1059073 : ¬ 1059073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059131 : Nat.Prime 1059131 := by norm_num
theorem hc11059131 : (K28Cubic.c1 : ZMod 1059131) ≠ 0 := by decide
theorem hpExp1059131 : ¬ 1059131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059169 : Nat.Prime 1059169 := by norm_num
theorem hc11059169 : (K28Cubic.c1 : ZMod 1059169) ≠ 0 := by decide
theorem hpExp1059169 : ¬ 1059169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059209 : Nat.Prime 1059209 := by norm_num
theorem hc11059209 : (K28Cubic.c1 : ZMod 1059209) ≠ 0 := by decide
theorem hpExp1059209 : ¬ 1059209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059217 : Nat.Prime 1059217 := by norm_num
theorem hc11059217 : (K28Cubic.c1 : ZMod 1059217) ≠ 0 := by decide
theorem hpExp1059217 : ¬ 1059217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059221 : Nat.Prime 1059221 := by norm_num
theorem hc11059221 : (K28Cubic.c1 : ZMod 1059221) ≠ 0 := by decide
theorem hpExp1059221 : ¬ 1059221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059251 : Nat.Prime 1059251 := by norm_num
theorem hc11059251 : (K28Cubic.c1 : ZMod 1059251) ≠ 0 := by decide
theorem hpExp1059251 : ¬ 1059251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059257 : Nat.Prime 1059257 := by norm_num
theorem hc11059257 : (K28Cubic.c1 : ZMod 1059257) ≠ 0 := by decide
theorem hpExp1059257 : ¬ 1059257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059259 : Nat.Prime 1059259 := by norm_num
theorem hc11059259 : (K28Cubic.c1 : ZMod 1059259) ≠ 0 := by decide
theorem hpExp1059259 : ¬ 1059259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059263 : Nat.Prime 1059263 := by norm_num
theorem hc11059263 : (K28Cubic.c1 : ZMod 1059263) ≠ 0 := by decide
theorem hpExp1059263 : ¬ 1059263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059271 : Nat.Prime 1059271 := by norm_num
theorem hc11059271 : (K28Cubic.c1 : ZMod 1059271) ≠ 0 := by decide
theorem hpExp1059271 : ¬ 1059271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059293 : Nat.Prime 1059293 := by norm_num
theorem hc11059293 : (K28Cubic.c1 : ZMod 1059293) ≠ 0 := by decide
theorem hpExp1059293 : ¬ 1059293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059313 : Nat.Prime 1059313 := by norm_num
theorem hc11059313 : (K28Cubic.c1 : ZMod 1059313) ≠ 0 := by decide
theorem hpExp1059313 : ¬ 1059313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059323 : Nat.Prime 1059323 := by norm_num
theorem hc11059323 : (K28Cubic.c1 : ZMod 1059323) ≠ 0 := by decide
theorem hpExp1059323 : ¬ 1059323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059343 : Nat.Prime 1059343 := by norm_num
theorem hc11059343 : (K28Cubic.c1 : ZMod 1059343) ≠ 0 := by decide
theorem hpExp1059343 : ¬ 1059343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059349 : Nat.Prime 1059349 := by norm_num
theorem hc11059349 : (K28Cubic.c1 : ZMod 1059349) ≠ 0 := by decide
theorem hpExp1059349 : ¬ 1059349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059413 : Nat.Prime 1059413 := by norm_num
theorem hc11059413 : (K28Cubic.c1 : ZMod 1059413) ≠ 0 := by decide
theorem hpExp1059413 : ¬ 1059413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059419 : Nat.Prime 1059419 := by norm_num
theorem hc11059419 : (K28Cubic.c1 : ZMod 1059419) ≠ 0 := by decide
theorem hpExp1059419 : ¬ 1059419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059467 : Nat.Prime 1059467 := by norm_num
theorem hc11059467 : (K28Cubic.c1 : ZMod 1059467) ≠ 0 := by decide
theorem hpExp1059467 : ¬ 1059467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059479 : Nat.Prime 1059479 := by norm_num
theorem hc11059479 : (K28Cubic.c1 : ZMod 1059479) ≠ 0 := by decide
theorem hpExp1059479 : ¬ 1059479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059517 : Nat.Prime 1059517 := by norm_num
theorem hc11059517 : (K28Cubic.c1 : ZMod 1059517) ≠ 0 := by decide
theorem hpExp1059517 : ¬ 1059517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059547 : Nat.Prime 1059547 := by norm_num
theorem hc11059547 : (K28Cubic.c1 : ZMod 1059547) ≠ 0 := by decide
theorem hpExp1059547 : ¬ 1059547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059571 : Nat.Prime 1059571 := by norm_num
theorem hc11059571 : (K28Cubic.c1 : ZMod 1059571) ≠ 0 := by decide
theorem hpExp1059571 : ¬ 1059571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059613 : Nat.Prime 1059613 := by norm_num
theorem hc11059613 : (K28Cubic.c1 : ZMod 1059613) ≠ 0 := by decide
theorem hpExp1059613 : ¬ 1059613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059671 : Nat.Prime 1059671 := by norm_num
theorem hc11059671 : (K28Cubic.c1 : ZMod 1059671) ≠ 0 := by decide
theorem hpExp1059671 : ¬ 1059671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059683 : Nat.Prime 1059683 := by norm_num
theorem hc11059683 : (K28Cubic.c1 : ZMod 1059683) ≠ 0 := by decide
theorem hpExp1059683 : ¬ 1059683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059701 : Nat.Prime 1059701 := by norm_num
theorem hc11059701 : (K28Cubic.c1 : ZMod 1059701) ≠ 0 := by decide
theorem hpExp1059701 : ¬ 1059701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059703 : Nat.Prime 1059703 := by norm_num
theorem hc11059703 : (K28Cubic.c1 : ZMod 1059703) ≠ 0 := by decide
theorem hpExp1059703 : ¬ 1059703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059713 : Nat.Prime 1059713 := by norm_num
theorem hc11059713 : (K28Cubic.c1 : ZMod 1059713) ≠ 0 := by decide
theorem hpExp1059713 : ¬ 1059713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059743 : Nat.Prime 1059743 := by norm_num
theorem hc11059743 : (K28Cubic.c1 : ZMod 1059743) ≠ 0 := by decide
theorem hpExp1059743 : ¬ 1059743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059749 : Nat.Prime 1059749 := by norm_num
theorem hc11059749 : (K28Cubic.c1 : ZMod 1059749) ≠ 0 := by decide
theorem hpExp1059749 : ¬ 1059749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059769 : Nat.Prime 1059769 := by norm_num
theorem hc11059769 : (K28Cubic.c1 : ZMod 1059769) ≠ 0 := by decide
theorem hpExp1059769 : ¬ 1059769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059823 : Nat.Prime 1059823 := by norm_num
theorem hc11059823 : (K28Cubic.c1 : ZMod 1059823) ≠ 0 := by decide
theorem hpExp1059823 : ¬ 1059823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059847 : Nat.Prime 1059847 := by norm_num
theorem hc11059847 : (K28Cubic.c1 : ZMod 1059847) ≠ 0 := by decide
theorem hpExp1059847 : ¬ 1059847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059857 : Nat.Prime 1059857 := by norm_num
theorem hc11059857 : (K28Cubic.c1 : ZMod 1059857) ≠ 0 := by decide
theorem hpExp1059857 : ¬ 1059857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059871 : Nat.Prime 1059871 := by norm_num
theorem hc11059871 : (K28Cubic.c1 : ZMod 1059871) ≠ 0 := by decide
theorem hpExp1059871 : ¬ 1059871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059889 : Nat.Prime 1059889 := by norm_num
theorem hc11059889 : (K28Cubic.c1 : ZMod 1059889) ≠ 0 := by decide
theorem hpExp1059889 : ¬ 1059889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059893 : Nat.Prime 1059893 := by norm_num
theorem hc11059893 : (K28Cubic.c1 : ZMod 1059893) ≠ 0 := by decide
theorem hpExp1059893 : ¬ 1059893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059923 : Nat.Prime 1059923 := by norm_num
theorem hc11059923 : (K28Cubic.c1 : ZMod 1059923) ≠ 0 := by decide
theorem hpExp1059923 : ¬ 1059923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059937 : Nat.Prime 1059937 := by norm_num
theorem hc11059937 : (K28Cubic.c1 : ZMod 1059937) ≠ 0 := by decide
theorem hpExp1059937 : ¬ 1059937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1059941 : Nat.Prime 1059941 := by norm_num
theorem hc11059941 : (K28Cubic.c1 : ZMod 1059941) ≠ 0 := by decide
theorem hpExp1059941 : ¬ 1059941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1059941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060009 : Nat.Prime 1060009 := by norm_num
theorem hc11060009 : (K28Cubic.c1 : ZMod 1060009) ≠ 0 := by decide
theorem hpExp1060009 : ¬ 1060009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060019 : Nat.Prime 1060019 := by norm_num
theorem hc11060019 : (K28Cubic.c1 : ZMod 1060019) ≠ 0 := by decide
theorem hpExp1060019 : ¬ 1060019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060021 : Nat.Prime 1060021 := by norm_num
theorem hc11060021 : (K28Cubic.c1 : ZMod 1060021) ≠ 0 := by decide
theorem hpExp1060021 : ¬ 1060021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060039 : Nat.Prime 1060039 := by norm_num
theorem hc11060039 : (K28Cubic.c1 : ZMod 1060039) ≠ 0 := by decide
theorem hpExp1060039 : ¬ 1060039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060043 : Nat.Prime 1060043 := by norm_num
theorem hc11060043 : (K28Cubic.c1 : ZMod 1060043) ≠ 0 := by decide
theorem hpExp1060043 : ¬ 1060043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060061 : Nat.Prime 1060061 := by norm_num
theorem hc11060061 : (K28Cubic.c1 : ZMod 1060061) ≠ 0 := by decide
theorem hpExp1060061 : ¬ 1060061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060091 : Nat.Prime 1060091 := by norm_num
theorem hc11060091 : (K28Cubic.c1 : ZMod 1060091) ≠ 0 := by decide
theorem hpExp1060091 : ¬ 1060091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060123 : Nat.Prime 1060123 := by norm_num
theorem hc11060123 : (K28Cubic.c1 : ZMod 1060123) ≠ 0 := by decide
theorem hpExp1060123 : ¬ 1060123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060151 : Nat.Prime 1060151 := by norm_num
theorem hc11060151 : (K28Cubic.c1 : ZMod 1060151) ≠ 0 := by decide
theorem hpExp1060151 : ¬ 1060151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060201 : Nat.Prime 1060201 := by norm_num
theorem hc11060201 : (K28Cubic.c1 : ZMod 1060201) ≠ 0 := by decide
theorem hpExp1060201 : ¬ 1060201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060207 : Nat.Prime 1060207 := by norm_num
theorem hc11060207 : (K28Cubic.c1 : ZMod 1060207) ≠ 0 := by decide
theorem hpExp1060207 : ¬ 1060207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060223 : Nat.Prime 1060223 := by norm_num
theorem hc11060223 : (K28Cubic.c1 : ZMod 1060223) ≠ 0 := by decide
theorem hpExp1060223 : ¬ 1060223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060237 : Nat.Prime 1060237 := by norm_num
theorem hc11060237 : (K28Cubic.c1 : ZMod 1060237) ≠ 0 := by decide
theorem hpExp1060237 : ¬ 1060237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060249 : Nat.Prime 1060249 := by norm_num
theorem hc11060249 : (K28Cubic.c1 : ZMod 1060249) ≠ 0 := by decide
theorem hpExp1060249 : ¬ 1060249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060253 : Nat.Prime 1060253 := by norm_num
theorem hc11060253 : (K28Cubic.c1 : ZMod 1060253) ≠ 0 := by decide
theorem hpExp1060253 : ¬ 1060253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060271 : Nat.Prime 1060271 := by norm_num
theorem hc11060271 : (K28Cubic.c1 : ZMod 1060271) ≠ 0 := by decide
theorem hpExp1060271 : ¬ 1060271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060313 : Nat.Prime 1060313 := by norm_num
theorem hc11060313 : (K28Cubic.c1 : ZMod 1060313) ≠ 0 := by decide
theorem hpExp1060313 : ¬ 1060313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060343 : Nat.Prime 1060343 := by norm_num
theorem hc11060343 : (K28Cubic.c1 : ZMod 1060343) ≠ 0 := by decide
theorem hpExp1060343 : ¬ 1060343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060349 : Nat.Prime 1060349 := by norm_num
theorem hc11060349 : (K28Cubic.c1 : ZMod 1060349) ≠ 0 := by decide
theorem hpExp1060349 : ¬ 1060349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060357 : Nat.Prime 1060357 := by norm_num
theorem hc11060357 : (K28Cubic.c1 : ZMod 1060357) ≠ 0 := by decide
theorem hpExp1060357 : ¬ 1060357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060361 : Nat.Prime 1060361 := by norm_num
theorem hc11060361 : (K28Cubic.c1 : ZMod 1060361) ≠ 0 := by decide
theorem hpExp1060361 : ¬ 1060361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060379 : Nat.Prime 1060379 := by norm_num
theorem hc11060379 : (K28Cubic.c1 : ZMod 1060379) ≠ 0 := by decide
theorem hpExp1060379 : ¬ 1060379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060391 : Nat.Prime 1060391 := by norm_num
theorem hc11060391 : (K28Cubic.c1 : ZMod 1060391) ≠ 0 := by decide
theorem hpExp1060391 : ¬ 1060391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060393 : Nat.Prime 1060393 := by norm_num
theorem hc11060393 : (K28Cubic.c1 : ZMod 1060393) ≠ 0 := by decide
theorem hpExp1060393 : ¬ 1060393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060403 : Nat.Prime 1060403 := by norm_num
theorem hc11060403 : (K28Cubic.c1 : ZMod 1060403) ≠ 0 := by decide
theorem hpExp1060403 : ¬ 1060403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060427 : Nat.Prime 1060427 := by norm_num
theorem hc11060427 : (K28Cubic.c1 : ZMod 1060427) ≠ 0 := by decide
theorem hpExp1060427 : ¬ 1060427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060441 : Nat.Prime 1060441 := by norm_num
theorem hc11060441 : (K28Cubic.c1 : ZMod 1060441) ≠ 0 := by decide
theorem hpExp1060441 : ¬ 1060441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060453 : Nat.Prime 1060453 := by norm_num
theorem hc11060453 : (K28Cubic.c1 : ZMod 1060453) ≠ 0 := by decide
theorem hpExp1060453 : ¬ 1060453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060469 : Nat.Prime 1060469 := by norm_num
theorem hc11060469 : (K28Cubic.c1 : ZMod 1060469) ≠ 0 := by decide
theorem hpExp1060469 : ¬ 1060469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060487 : Nat.Prime 1060487 := by norm_num
theorem hc11060487 : (K28Cubic.c1 : ZMod 1060487) ≠ 0 := by decide
theorem hpExp1060487 : ¬ 1060487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060519 : Nat.Prime 1060519 := by norm_num
theorem hc11060519 : (K28Cubic.c1 : ZMod 1060519) ≠ 0 := by decide
theorem hpExp1060519 : ¬ 1060519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060529 : Nat.Prime 1060529 := by norm_num
theorem hc11060529 : (K28Cubic.c1 : ZMod 1060529) ≠ 0 := by decide
theorem hpExp1060529 : ¬ 1060529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060567 : Nat.Prime 1060567 := by norm_num
theorem hc11060567 : (K28Cubic.c1 : ZMod 1060567) ≠ 0 := by decide
theorem hpExp1060567 : ¬ 1060567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060571 : Nat.Prime 1060571 := by norm_num
theorem hc11060571 : (K28Cubic.c1 : ZMod 1060571) ≠ 0 := by decide
theorem hpExp1060571 : ¬ 1060571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060589 : Nat.Prime 1060589 := by norm_num
theorem hc11060589 : (K28Cubic.c1 : ZMod 1060589) ≠ 0 := by decide
theorem hpExp1060589 : ¬ 1060589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060673 : Nat.Prime 1060673 := by norm_num
theorem hc11060673 : (K28Cubic.c1 : ZMod 1060673) ≠ 0 := by decide
theorem hpExp1060673 : ¬ 1060673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060687 : Nat.Prime 1060687 := by norm_num
theorem hc11060687 : (K28Cubic.c1 : ZMod 1060687) ≠ 0 := by decide
theorem hpExp1060687 : ¬ 1060687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060721 : Nat.Prime 1060721 := by norm_num
theorem hc11060721 : (K28Cubic.c1 : ZMod 1060721) ≠ 0 := by decide
theorem hpExp1060721 : ¬ 1060721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060739 : Nat.Prime 1060739 := by norm_num
theorem hc11060739 : (K28Cubic.c1 : ZMod 1060739) ≠ 0 := by decide
theorem hpExp1060739 : ¬ 1060739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060747 : Nat.Prime 1060747 := by norm_num
theorem hc11060747 : (K28Cubic.c1 : ZMod 1060747) ≠ 0 := by decide
theorem hpExp1060747 : ¬ 1060747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060781 : Nat.Prime 1060781 := by norm_num
theorem hc11060781 : (K28Cubic.c1 : ZMod 1060781) ≠ 0 := by decide
theorem hpExp1060781 : ¬ 1060781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060867 : Nat.Prime 1060867 := by norm_num
theorem hc11060867 : (K28Cubic.c1 : ZMod 1060867) ≠ 0 := by decide
theorem hpExp1060867 : ¬ 1060867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060883 : Nat.Prime 1060883 := by norm_num
theorem hc11060883 : (K28Cubic.c1 : ZMod 1060883) ≠ 0 := by decide
theorem hpExp1060883 : ¬ 1060883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060937 : Nat.Prime 1060937 := by norm_num
theorem hc11060937 : (K28Cubic.c1 : ZMod 1060937) ≠ 0 := by decide
theorem hpExp1060937 : ¬ 1060937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060949 : Nat.Prime 1060949 := by norm_num
theorem hc11060949 : (K28Cubic.c1 : ZMod 1060949) ≠ 0 := by decide
theorem hpExp1060949 : ¬ 1060949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060963 : Nat.Prime 1060963 := by norm_num
theorem hc11060963 : (K28Cubic.c1 : ZMod 1060963) ≠ 0 := by decide
theorem hpExp1060963 : ¬ 1060963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060981 : Nat.Prime 1060981 := by norm_num
theorem hc11060981 : (K28Cubic.c1 : ZMod 1060981) ≠ 0 := by decide
theorem hpExp1060981 : ¬ 1060981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060991 : Nat.Prime 1060991 := by norm_num
theorem hc11060991 : (K28Cubic.c1 : ZMod 1060991) ≠ 0 := by decide
theorem hpExp1060991 : ¬ 1060991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1060993 : Nat.Prime 1060993 := by norm_num
theorem hc11060993 : (K28Cubic.c1 : ZMod 1060993) ≠ 0 := by decide
theorem hpExp1060993 : ¬ 1060993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1060993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061033 : Nat.Prime 1061033 := by norm_num
theorem hc11061033 : (K28Cubic.c1 : ZMod 1061033) ≠ 0 := by decide
theorem hpExp1061033 : ¬ 1061033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061057 : Nat.Prime 1061057 := by norm_num
theorem hc11061057 : (K28Cubic.c1 : ZMod 1061057) ≠ 0 := by decide
theorem hpExp1061057 : ¬ 1061057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061069 : Nat.Prime 1061069 := by norm_num
theorem hc11061069 : (K28Cubic.c1 : ZMod 1061069) ≠ 0 := by decide
theorem hpExp1061069 : ¬ 1061069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061087 : Nat.Prime 1061087 := by norm_num
theorem hc11061087 : (K28Cubic.c1 : ZMod 1061087) ≠ 0 := by decide
theorem hpExp1061087 : ¬ 1061087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061101 : Nat.Prime 1061101 := by norm_num
theorem hc11061101 : (K28Cubic.c1 : ZMod 1061101) ≠ 0 := by decide
theorem hpExp1061101 : ¬ 1061101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061107 : Nat.Prime 1061107 := by norm_num
theorem hc11061107 : (K28Cubic.c1 : ZMod 1061107) ≠ 0 := by decide
theorem hpExp1061107 : ¬ 1061107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061117 : Nat.Prime 1061117 := by norm_num
theorem hc11061117 : (K28Cubic.c1 : ZMod 1061117) ≠ 0 := by decide
theorem hpExp1061117 : ¬ 1061117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061129 : Nat.Prime 1061129 := by norm_num
theorem hc11061129 : (K28Cubic.c1 : ZMod 1061129) ≠ 0 := by decide
theorem hpExp1061129 : ¬ 1061129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061141 : Nat.Prime 1061141 := by norm_num
theorem hc11061141 : (K28Cubic.c1 : ZMod 1061141) ≠ 0 := by decide
theorem hpExp1061141 : ¬ 1061141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061143 : Nat.Prime 1061143 := by norm_num
theorem hc11061143 : (K28Cubic.c1 : ZMod 1061143) ≠ 0 := by decide
theorem hpExp1061143 : ¬ 1061143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061149 : Nat.Prime 1061149 := by norm_num
theorem hc11061149 : (K28Cubic.c1 : ZMod 1061149) ≠ 0 := by decide
theorem hpExp1061149 : ¬ 1061149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061171 : Nat.Prime 1061171 := by norm_num
theorem hc11061171 : (K28Cubic.c1 : ZMod 1061171) ≠ 0 := by decide
theorem hpExp1061171 : ¬ 1061171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061189 : Nat.Prime 1061189 := by norm_num
theorem hc11061189 : (K28Cubic.c1 : ZMod 1061189) ≠ 0 := by decide
theorem hpExp1061189 : ¬ 1061189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061227 : Nat.Prime 1061227 := by norm_num
theorem hc11061227 : (K28Cubic.c1 : ZMod 1061227) ≠ 0 := by decide
theorem hpExp1061227 : ¬ 1061227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061251 : Nat.Prime 1061251 := by norm_num
theorem hc11061251 : (K28Cubic.c1 : ZMod 1061251) ≠ 0 := by decide
theorem hpExp1061251 : ¬ 1061251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061261 : Nat.Prime 1061261 := by norm_num
theorem hc11061261 : (K28Cubic.c1 : ZMod 1061261) ≠ 0 := by decide
theorem hpExp1061261 : ¬ 1061261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061287 : Nat.Prime 1061287 := by norm_num
theorem hc11061287 : (K28Cubic.c1 : ZMod 1061287) ≠ 0 := by decide
theorem hpExp1061287 : ¬ 1061287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061297 : Nat.Prime 1061297 := by norm_num
theorem hc11061297 : (K28Cubic.c1 : ZMod 1061297) ≠ 0 := by decide
theorem hpExp1061297 : ¬ 1061297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061317 : Nat.Prime 1061317 := by norm_num
theorem hc11061317 : (K28Cubic.c1 : ZMod 1061317) ≠ 0 := by decide
theorem hpExp1061317 : ¬ 1061317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061323 : Nat.Prime 1061323 := by norm_num
theorem hc11061323 : (K28Cubic.c1 : ZMod 1061323) ≠ 0 := by decide
theorem hpExp1061323 : ¬ 1061323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061363 : Nat.Prime 1061363 := by norm_num
theorem hc11061363 : (K28Cubic.c1 : ZMod 1061363) ≠ 0 := by decide
theorem hpExp1061363 : ¬ 1061363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061377 : Nat.Prime 1061377 := by norm_num
theorem hc11061377 : (K28Cubic.c1 : ZMod 1061377) ≠ 0 := by decide
theorem hpExp1061377 : ¬ 1061377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061393 : Nat.Prime 1061393 := by norm_num
theorem hc11061393 : (K28Cubic.c1 : ZMod 1061393) ≠ 0 := by decide
theorem hpExp1061393 : ¬ 1061393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061407 : Nat.Prime 1061407 := by norm_num
theorem hc11061407 : (K28Cubic.c1 : ZMod 1061407) ≠ 0 := by decide
theorem hpExp1061407 : ¬ 1061407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061441 : Nat.Prime 1061441 := by norm_num
theorem hc11061441 : (K28Cubic.c1 : ZMod 1061441) ≠ 0 := by decide
theorem hpExp1061441 : ¬ 1061441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061453 : Nat.Prime 1061453 := by norm_num
theorem hc11061453 : (K28Cubic.c1 : ZMod 1061453) ≠ 0 := by decide
theorem hpExp1061453 : ¬ 1061453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061483 : Nat.Prime 1061483 := by norm_num
theorem hc11061483 : (K28Cubic.c1 : ZMod 1061483) ≠ 0 := by decide
theorem hpExp1061483 : ¬ 1061483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061527 : Nat.Prime 1061527 := by norm_num
theorem hc11061527 : (K28Cubic.c1 : ZMod 1061527) ≠ 0 := by decide
theorem hpExp1061527 : ¬ 1061527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061569 : Nat.Prime 1061569 := by norm_num
theorem hc11061569 : (K28Cubic.c1 : ZMod 1061569) ≠ 0 := by decide
theorem hpExp1061569 : ¬ 1061569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061573 : Nat.Prime 1061573 := by norm_num
theorem hc11061573 : (K28Cubic.c1 : ZMod 1061573) ≠ 0 := by decide
theorem hpExp1061573 : ¬ 1061573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061591 : Nat.Prime 1061591 := by norm_num
theorem hc11061591 : (K28Cubic.c1 : ZMod 1061591) ≠ 0 := by decide
theorem hpExp1061591 : ¬ 1061591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061597 : Nat.Prime 1061597 := by norm_num
theorem hc11061597 : (K28Cubic.c1 : ZMod 1061597) ≠ 0 := by decide
theorem hpExp1061597 : ¬ 1061597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061609 : Nat.Prime 1061609 := by norm_num
theorem hc11061609 : (K28Cubic.c1 : ZMod 1061609) ≠ 0 := by decide
theorem hpExp1061609 : ¬ 1061609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061617 : Nat.Prime 1061617 := by norm_num
theorem hc11061617 : (K28Cubic.c1 : ZMod 1061617) ≠ 0 := by decide
theorem hpExp1061617 : ¬ 1061617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061623 : Nat.Prime 1061623 := by norm_num
theorem hc11061623 : (K28Cubic.c1 : ZMod 1061623) ≠ 0 := by decide
theorem hpExp1061623 : ¬ 1061623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061629 : Nat.Prime 1061629 := by norm_num
theorem hc11061629 : (K28Cubic.c1 : ZMod 1061629) ≠ 0 := by decide
theorem hpExp1061629 : ¬ 1061629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061677 : Nat.Prime 1061677 := by norm_num
theorem hc11061677 : (K28Cubic.c1 : ZMod 1061677) ≠ 0 := by decide
theorem hpExp1061677 : ¬ 1061677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061689 : Nat.Prime 1061689 := by norm_num
theorem hc11061689 : (K28Cubic.c1 : ZMod 1061689) ≠ 0 := by decide
theorem hpExp1061689 : ¬ 1061689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061699 : Nat.Prime 1061699 := by norm_num
theorem hc11061699 : (K28Cubic.c1 : ZMod 1061699) ≠ 0 := by decide
theorem hpExp1061699 : ¬ 1061699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061707 : Nat.Prime 1061707 := by norm_num
theorem hc11061707 : (K28Cubic.c1 : ZMod 1061707) ≠ 0 := by decide
theorem hpExp1061707 : ¬ 1061707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061737 : Nat.Prime 1061737 := by norm_num
theorem hc11061737 : (K28Cubic.c1 : ZMod 1061737) ≠ 0 := by decide
theorem hpExp1061737 : ¬ 1061737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061759 : Nat.Prime 1061759 := by norm_num
theorem hc11061759 : (K28Cubic.c1 : ZMod 1061759) ≠ 0 := by decide
theorem hpExp1061759 : ¬ 1061759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061779 : Nat.Prime 1061779 := by norm_num
theorem hc11061779 : (K28Cubic.c1 : ZMod 1061779) ≠ 0 := by decide
theorem hpExp1061779 : ¬ 1061779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061783 : Nat.Prime 1061783 := by norm_num
theorem hc11061783 : (K28Cubic.c1 : ZMod 1061783) ≠ 0 := by decide
theorem hpExp1061783 : ¬ 1061783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061831 : Nat.Prime 1061831 := by norm_num
theorem hc11061831 : (K28Cubic.c1 : ZMod 1061831) ≠ 0 := by decide
theorem hpExp1061831 : ¬ 1061831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061867 : Nat.Prime 1061867 := by norm_num
theorem hc11061867 : (K28Cubic.c1 : ZMod 1061867) ≠ 0 := by decide
theorem hpExp1061867 : ¬ 1061867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061869 : Nat.Prime 1061869 := by norm_num
theorem hc11061869 : (K28Cubic.c1 : ZMod 1061869) ≠ 0 := by decide
theorem hpExp1061869 : ¬ 1061869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061903 : Nat.Prime 1061903 := by norm_num
theorem hc11061903 : (K28Cubic.c1 : ZMod 1061903) ≠ 0 := by decide
theorem hpExp1061903 : ¬ 1061903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061909 : Nat.Prime 1061909 := by norm_num
theorem hc11061909 : (K28Cubic.c1 : ZMod 1061909) ≠ 0 := by decide
theorem hpExp1061909 : ¬ 1061909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061911 : Nat.Prime 1061911 := by norm_num
theorem hc11061911 : (K28Cubic.c1 : ZMod 1061911) ≠ 0 := by decide
theorem hpExp1061911 : ¬ 1061911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061959 : Nat.Prime 1061959 := by norm_num
theorem hc11061959 : (K28Cubic.c1 : ZMod 1061959) ≠ 0 := by decide
theorem hpExp1061959 : ¬ 1061959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1061993 : Nat.Prime 1061993 := by norm_num
theorem hc11061993 : (K28Cubic.c1 : ZMod 1061993) ≠ 0 := by decide
theorem hpExp1061993 : ¬ 1061993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1061993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block82688

/-- Raw-root certificates 82688 through 82943; original columns are stored explicitly. -/
def cert82688 : Fin 256 → RootCert := ![
  { original := ⟨82705, by norm_num⟩, p := 1058479, hp := Block82688.hp1058479, r := 419220, t := 722352, hrt := by decide, hc1 := Block82688.hc11058479, hpExp := Block82688.hpExp1058479, ht := by decide },
  { original := ⟨82706, by norm_num⟩, p := 1058479, hp := Block82688.hp1058479, r := 684171, t := 960335, hrt := by decide, hc1 := Block82688.hc11058479, hpExp := Block82688.hpExp1058479, ht := by decide },
  { original := ⟨82707, by norm_num⟩, p := 1058489, hp := Block82688.hp1058489, r := 452523, t := 899111, hrt := by decide, hc1 := Block82688.hc11058489, hpExp := Block82688.hpExp1058489, ht := by decide },
  { original := ⟨82708, by norm_num⟩, p := 1058507, hp := Block82688.hp1058507, r := 275822, t := 197975, hrt := by decide, hc1 := Block82688.hc11058507, hpExp := Block82688.hpExp1058507, ht := by decide },
  { original := ⟨82709, by norm_num⟩, p := 1058549, hp := Block82688.hp1058549, r := 495468, t := 734829, hrt := by decide, hc1 := Block82688.hc11058549, hpExp := Block82688.hpExp1058549, ht := by decide },
  { original := ⟨82710, by norm_num⟩, p := 1058567, hp := Block82688.hp1058567, r := 864252, t := 266747, hrt := by decide, hc1 := Block82688.hc11058567, hpExp := Block82688.hpExp1058567, ht := by decide },
  { original := ⟨82711, by norm_num⟩, p := 1058597, hp := Block82688.hp1058597, r := 645857, t := 332821, hrt := by decide, hc1 := Block82688.hc11058597, hpExp := Block82688.hpExp1058597, ht := by decide },
  { original := ⟨82712, by norm_num⟩, p := 1058597, hp := Block82688.hp1058597, r := 767643, t := 42802, hrt := by decide, hc1 := Block82688.hc11058597, hpExp := Block82688.hpExp1058597, ht := by decide },
  { original := ⟨82713, by norm_num⟩, p := 1058597, hp := Block82688.hp1058597, r := 951453, t := 682974, hrt := by decide, hc1 := Block82688.hc11058597, hpExp := Block82688.hpExp1058597, ht := by decide },
  { original := ⟨82714, by norm_num⟩, p := 1058627, hp := Block82688.hp1058627, r := 682646, t := 320552, hrt := by decide, hc1 := Block82688.hc11058627, hpExp := Block82688.hpExp1058627, ht := by decide },
  { original := ⟨82715, by norm_num⟩, p := 1058639, hp := Block82688.hp1058639, r := 46084, t := 136332, hrt := by decide, hc1 := Block82688.hc11058639, hpExp := Block82688.hpExp1058639, ht := by decide },
  { original := ⟨82716, by norm_num⟩, p := 1058639, hp := Block82688.hp1058639, r := 746662, t := 375214, hrt := by decide, hc1 := Block82688.hc11058639, hpExp := Block82688.hpExp1058639, ht := by decide },
  { original := ⟨82717, by norm_num⟩, p := 1058639, hp := Block82688.hp1058639, r := 906816, t := 547093, hrt := by decide, hc1 := Block82688.hc11058639, hpExp := Block82688.hpExp1058639, ht := by decide },
  { original := ⟨82718, by norm_num⟩, p := 1058663, hp := Block82688.hp1058663, r := 440795, t := 911827, hrt := by decide, hc1 := Block82688.hc11058663, hpExp := Block82688.hpExp1058663, ht := by decide },
  { original := ⟨82719, by norm_num⟩, p := 1058677, hp := Block82688.hp1058677, r := 630320, t := 306975, hrt := by decide, hc1 := Block82688.hc11058677, hpExp := Block82688.hpExp1058677, ht := by decide },
  { original := ⟨82720, by norm_num⟩, p := 1058683, hp := Block82688.hp1058683, r := 968159, t := 665596, hrt := by decide, hc1 := Block82688.hc11058683, hpExp := Block82688.hpExp1058683, ht := by decide },
  { original := ⟨82721, by norm_num⟩, p := 1058693, hp := Block82688.hp1058693, r := 539428, t := 962918, hrt := by decide, hc1 := Block82688.hc11058693, hpExp := Block82688.hpExp1058693, ht := by decide },
  { original := ⟨82722, by norm_num⟩, p := 1058731, hp := Block82688.hp1058731, r := 1032207, t := 161225, hrt := by decide, hc1 := Block82688.hc11058731, hpExp := Block82688.hpExp1058731, ht := by decide },
  { original := ⟨82723, by norm_num⟩, p := 1058749, hp := Block82688.hp1058749, r := 329259, t := 96088, hrt := by decide, hc1 := Block82688.hc11058749, hpExp := Block82688.hpExp1058749, ht := by decide },
  { original := ⟨82724, by norm_num⟩, p := 1058749, hp := Block82688.hp1058749, r := 415043, t := 720399, hrt := by decide, hc1 := Block82688.hc11058749, hpExp := Block82688.hpExp1058749, ht := by decide },
  { original := ⟨82725, by norm_num⟩, p := 1058749, hp := Block82688.hp1058749, r := 1017528, t := 242262, hrt := by decide, hc1 := Block82688.hc11058749, hpExp := Block82688.hpExp1058749, ht := by decide },
  { original := ⟨82726, by norm_num⟩, p := 1058753, hp := Block82688.hp1058753, r := 61230, t := 453228, hrt := by decide, hc1 := Block82688.hc11058753, hpExp := Block82688.hpExp1058753, ht := by decide },
  { original := ⟨82727, by norm_num⟩, p := 1058753, hp := Block82688.hp1058753, r := 253681, t := 1004285, hrt := by decide, hc1 := Block82688.hc11058753, hpExp := Block82688.hpExp1058753, ht := by decide },
  { original := ⟨82728, by norm_num⟩, p := 1058753, hp := Block82688.hp1058753, r := 1047926, t := 659993, hrt := by decide, hc1 := Block82688.hc11058753, hpExp := Block82688.hpExp1058753, ht := by decide },
  { original := ⟨82729, by norm_num⟩, p := 1058767, hp := Block82688.hp1058767, r := 427038, t := 795905, hrt := by decide, hc1 := Block82688.hc11058767, hpExp := Block82688.hpExp1058767, ht := by decide },
  { original := ⟨82730, by norm_num⟩, p := 1058773, hp := Block82688.hp1058773, r := 42377, t := 748635, hrt := by decide, hc1 := Block82688.hc11058773, hpExp := Block82688.hpExp1058773, ht := by decide },
  { original := ⟨82731, by norm_num⟩, p := 1058773, hp := Block82688.hp1058773, r := 79955, t := 325347, hrt := by decide, hc1 := Block82688.hc11058773, hpExp := Block82688.hpExp1058773, ht := by decide },
  { original := ⟨82732, by norm_num⟩, p := 1058773, hp := Block82688.hp1058773, r := 969177, t := 1043564, hrt := by decide, hc1 := Block82688.hc11058773, hpExp := Block82688.hpExp1058773, ht := by decide },
  { original := ⟨82733, by norm_num⟩, p := 1058791, hp := Block82688.hp1058791, r := 644142, t := 641892, hrt := by decide, hc1 := Block82688.hc11058791, hpExp := Block82688.hpExp1058791, ht := by decide },
  { original := ⟨82734, by norm_num⟩, p := 1058803, hp := Block82688.hp1058803, r := 54313, t := 9167, hrt := by decide, hc1 := Block82688.hc11058803, hpExp := Block82688.hpExp1058803, ht := by decide },
  { original := ⟨82735, by norm_num⟩, p := 1058803, hp := Block82688.hp1058803, r := 55498, t := 590906, hrt := by decide, hc1 := Block82688.hc11058803, hpExp := Block82688.hpExp1058803, ht := by decide },
  { original := ⟨82736, by norm_num⟩, p := 1058803, hp := Block82688.hp1058803, r := 719751, t := 458730, hrt := by decide, hc1 := Block82688.hc11058803, hpExp := Block82688.hpExp1058803, ht := by decide },
  { original := ⟨82737, by norm_num⟩, p := 1058839, hp := Block82688.hp1058839, r := 144852, t := 616142, hrt := by decide, hc1 := Block82688.hc11058839, hpExp := Block82688.hpExp1058839, ht := by decide },
  { original := ⟨82738, by norm_num⟩, p := 1058921, hp := Block82688.hp1058921, r := 1058772, t := 251207, hrt := by decide, hc1 := Block82688.hc11058921, hpExp := Block82688.hpExp1058921, ht := by decide },
  { original := ⟨82739, by norm_num⟩, p := 1058951, hp := Block82688.hp1058951, r := 219763, t := 1040600, hrt := by decide, hc1 := Block82688.hc11058951, hpExp := Block82688.hpExp1058951, ht := by decide },
  { original := ⟨82740, by norm_num⟩, p := 1058983, hp := Block82688.hp1058983, r := 71381, t := 238155, hrt := by decide, hc1 := Block82688.hc11058983, hpExp := Block82688.hpExp1058983, ht := by decide },
  { original := ⟨82741, by norm_num⟩, p := 1058983, hp := Block82688.hp1058983, r := 494472, t := 248929, hrt := by decide, hc1 := Block82688.hc11058983, hpExp := Block82688.hpExp1058983, ht := by decide },
  { original := ⟨82742, by norm_num⟩, p := 1058983, hp := Block82688.hp1058983, r := 632751, t := 571899, hrt := by decide, hc1 := Block82688.hc11058983, hpExp := Block82688.hpExp1058983, ht := by decide },
  { original := ⟨82743, by norm_num⟩, p := 1058999, hp := Block82688.hp1058999, r := 764063, t := 129748, hrt := by decide, hc1 := Block82688.hc11058999, hpExp := Block82688.hpExp1058999, ht := by decide },
  { original := ⟨82744, by norm_num⟩, p := 1059007, hp := Block82688.hp1059007, r := 354491, t := 9285, hrt := by decide, hc1 := Block82688.hc11059007, hpExp := Block82688.hpExp1059007, ht := by decide },
  { original := ⟨82745, by norm_num⟩, p := 1059017, hp := Block82688.hp1059017, r := 550466, t := 88740, hrt := by decide, hc1 := Block82688.hc11059017, hpExp := Block82688.hpExp1059017, ht := by decide },
  { original := ⟨82746, by norm_num⟩, p := 1059059, hp := Block82688.hp1059059, r := 693317, t := 351351, hrt := by decide, hc1 := Block82688.hc11059059, hpExp := Block82688.hpExp1059059, ht := by decide },
  { original := ⟨82747, by norm_num⟩, p := 1059061, hp := Block82688.hp1059061, r := 458491, t := 452575, hrt := by decide, hc1 := Block82688.hc11059061, hpExp := Block82688.hpExp1059061, ht := by decide },
  { original := ⟨82748, by norm_num⟩, p := 1059067, hp := Block82688.hp1059067, r := 733264, t := 923173, hrt := by decide, hc1 := Block82688.hc11059067, hpExp := Block82688.hpExp1059067, ht := by decide },
  { original := ⟨82749, by norm_num⟩, p := 1059073, hp := Block82688.hp1059073, r := 765098, t := 584740, hrt := by decide, hc1 := Block82688.hc11059073, hpExp := Block82688.hpExp1059073, ht := by decide },
  { original := ⟨82750, by norm_num⟩, p := 1059073, hp := Block82688.hp1059073, r := 858602, t := 500174, hrt := by decide, hc1 := Block82688.hc11059073, hpExp := Block82688.hpExp1059073, ht := by decide },
  { original := ⟨82751, by norm_num⟩, p := 1059073, hp := Block82688.hp1059073, r := 930877, t := 1033232, hrt := by decide, hc1 := Block82688.hc11059073, hpExp := Block82688.hpExp1059073, ht := by decide },
  { original := ⟨82752, by norm_num⟩, p := 1059131, hp := Block82688.hp1059131, r := 816210, t := 225060, hrt := by decide, hc1 := Block82688.hc11059131, hpExp := Block82688.hpExp1059131, ht := by decide },
  { original := ⟨82753, by norm_num⟩, p := 1059169, hp := Block82688.hp1059169, r := 435233, t := 184595, hrt := by decide, hc1 := Block82688.hc11059169, hpExp := Block82688.hpExp1059169, ht := by decide },
  { original := ⟨82754, by norm_num⟩, p := 1059209, hp := Block82688.hp1059209, r := 736426, t := 16305, hrt := by decide, hc1 := Block82688.hc11059209, hpExp := Block82688.hpExp1059209, ht := by decide },
  { original := ⟨82755, by norm_num⟩, p := 1059217, hp := Block82688.hp1059217, r := 456538, t := 122071, hrt := by decide, hc1 := Block82688.hc11059217, hpExp := Block82688.hpExp1059217, ht := by decide },
  { original := ⟨82756, by norm_num⟩, p := 1059217, hp := Block82688.hp1059217, r := 620803, t := 75288, hrt := by decide, hc1 := Block82688.hc11059217, hpExp := Block82688.hpExp1059217, ht := by decide },
  { original := ⟨82757, by norm_num⟩, p := 1059217, hp := Block82688.hp1059217, r := 1044746, t := 861858, hrt := by decide, hc1 := Block82688.hc11059217, hpExp := Block82688.hpExp1059217, ht := by decide },
  { original := ⟨82758, by norm_num⟩, p := 1059221, hp := Block82688.hp1059221, r := 6528, t := 154488, hrt := by decide, hc1 := Block82688.hc11059221, hpExp := Block82688.hpExp1059221, ht := by decide },
  { original := ⟨82759, by norm_num⟩, p := 1059221, hp := Block82688.hp1059221, r := 515402, t := 993679, hrt := by decide, hc1 := Block82688.hc11059221, hpExp := Block82688.hpExp1059221, ht := by decide },
  { original := ⟨82760, by norm_num⟩, p := 1059221, hp := Block82688.hp1059221, r := 1039153, t := 970275, hrt := by decide, hc1 := Block82688.hc11059221, hpExp := Block82688.hpExp1059221, ht := by decide },
  { original := ⟨82761, by norm_num⟩, p := 1059251, hp := Block82688.hp1059251, r := 148724, t := 952403, hrt := by decide, hc1 := Block82688.hc11059251, hpExp := Block82688.hpExp1059251, ht := by decide },
  { original := ⟨82762, by norm_num⟩, p := 1059251, hp := Block82688.hp1059251, r := 159796, t := 215539, hrt := by decide, hc1 := Block82688.hc11059251, hpExp := Block82688.hpExp1059251, ht := by decide },
  { original := ⟨82763, by norm_num⟩, p := 1059251, hp := Block82688.hp1059251, r := 302623, t := 950560, hrt := by decide, hc1 := Block82688.hc11059251, hpExp := Block82688.hpExp1059251, ht := by decide },
  { original := ⟨82764, by norm_num⟩, p := 1059257, hp := Block82688.hp1059257, r := 279892, t := 623299, hrt := by decide, hc1 := Block82688.hc11059257, hpExp := Block82688.hpExp1059257, ht := by decide },
  { original := ⟨82765, by norm_num⟩, p := 1059257, hp := Block82688.hp1059257, r := 719404, t := 284265, hrt := by decide, hc1 := Block82688.hc11059257, hpExp := Block82688.hpExp1059257, ht := by decide },
  { original := ⟨82766, by norm_num⟩, p := 1059257, hp := Block82688.hp1059257, r := 728419, t := 151693, hrt := by decide, hc1 := Block82688.hc11059257, hpExp := Block82688.hpExp1059257, ht := by decide },
  { original := ⟨82767, by norm_num⟩, p := 1059259, hp := Block82688.hp1059259, r := 1012580, t := 762601, hrt := by decide, hc1 := Block82688.hc11059259, hpExp := Block82688.hpExp1059259, ht := by decide },
  { original := ⟨82768, by norm_num⟩, p := 1059263, hp := Block82688.hp1059263, r := 378742, t := 706646, hrt := by decide, hc1 := Block82688.hc11059263, hpExp := Block82688.hpExp1059263, ht := by decide },
  { original := ⟨82769, by norm_num⟩, p := 1059263, hp := Block82688.hp1059263, r := 527962, t := 1027884, hrt := by decide, hc1 := Block82688.hc11059263, hpExp := Block82688.hpExp1059263, ht := by decide },
  { original := ⟨82770, by norm_num⟩, p := 1059263, hp := Block82688.hp1059263, r := 733902, t := 383996, hrt := by decide, hc1 := Block82688.hc11059263, hpExp := Block82688.hpExp1059263, ht := by decide },
  { original := ⟨82771, by norm_num⟩, p := 1059271, hp := Block82688.hp1059271, r := 62165, t := 762219, hrt := by decide, hc1 := Block82688.hc11059271, hpExp := Block82688.hpExp1059271, ht := by decide },
  { original := ⟨82772, by norm_num⟩, p := 1059293, hp := Block82688.hp1059293, r := 115892, t := 424474, hrt := by decide, hc1 := Block82688.hc11059293, hpExp := Block82688.hpExp1059293, ht := by decide },
  { original := ⟨82773, by norm_num⟩, p := 1059313, hp := Block82688.hp1059313, r := 1020566, t := 597914, hrt := by decide, hc1 := Block82688.hc11059313, hpExp := Block82688.hpExp1059313, ht := by decide },
  { original := ⟨82774, by norm_num⟩, p := 1059323, hp := Block82688.hp1059323, r := 522984, t := 973694, hrt := by decide, hc1 := Block82688.hc11059323, hpExp := Block82688.hpExp1059323, ht := by decide },
  { original := ⟨82775, by norm_num⟩, p := 1059323, hp := Block82688.hp1059323, r := 974672, t := 869882, hrt := by decide, hc1 := Block82688.hc11059323, hpExp := Block82688.hpExp1059323, ht := by decide },
  { original := ⟨82776, by norm_num⟩, p := 1059323, hp := Block82688.hp1059323, r := 1020425, t := 275070, hrt := by decide, hc1 := Block82688.hc11059323, hpExp := Block82688.hpExp1059323, ht := by decide },
  { original := ⟨82777, by norm_num⟩, p := 1059343, hp := Block82688.hp1059343, r := 413400, t := 955028, hrt := by decide, hc1 := Block82688.hc11059343, hpExp := Block82688.hpExp1059343, ht := by decide },
  { original := ⟨82778, by norm_num⟩, p := 1059349, hp := Block82688.hp1059349, r := 7380, t := 636202, hrt := by decide, hc1 := Block82688.hc11059349, hpExp := Block82688.hpExp1059349, ht := by decide },
  { original := ⟨82779, by norm_num⟩, p := 1059349, hp := Block82688.hp1059349, r := 159173, t := 768017, hrt := by decide, hc1 := Block82688.hc11059349, hpExp := Block82688.hpExp1059349, ht := by decide },
  { original := ⟨82780, by norm_num⟩, p := 1059349, hp := Block82688.hp1059349, r := 789041, t := 714479, hrt := by decide, hc1 := Block82688.hc11059349, hpExp := Block82688.hpExp1059349, ht := by decide },
  { original := ⟨82781, by norm_num⟩, p := 1059413, hp := Block82688.hp1059413, r := 393270, t := 680600, hrt := by decide, hc1 := Block82688.hc11059413, hpExp := Block82688.hpExp1059413, ht := by decide },
  { original := ⟨82782, by norm_num⟩, p := 1059419, hp := Block82688.hp1059419, r := 826554, t := 727645, hrt := by decide, hc1 := Block82688.hc11059419, hpExp := Block82688.hpExp1059419, ht := by decide },
  { original := ⟨82783, by norm_num⟩, p := 1059467, hp := Block82688.hp1059467, r := 586779, t := 137645, hrt := by decide, hc1 := Block82688.hc11059467, hpExp := Block82688.hpExp1059467, ht := by decide },
  { original := ⟨82784, by norm_num⟩, p := 1059479, hp := Block82688.hp1059479, r := 79956, t := 411763, hrt := by decide, hc1 := Block82688.hc11059479, hpExp := Block82688.hpExp1059479, ht := by decide },
  { original := ⟨82785, by norm_num⟩, p := 1059517, hp := Block82688.hp1059517, r := 441531, t := 50300, hrt := by decide, hc1 := Block82688.hc11059517, hpExp := Block82688.hpExp1059517, ht := by decide },
  { original := ⟨82786, by norm_num⟩, p := 1059547, hp := Block82688.hp1059547, r := 48952, t := 596391, hrt := by decide, hc1 := Block82688.hc11059547, hpExp := Block82688.hpExp1059547, ht := by decide },
  { original := ⟨82787, by norm_num⟩, p := 1059547, hp := Block82688.hp1059547, r := 443495, t := 3445, hrt := by decide, hc1 := Block82688.hc11059547, hpExp := Block82688.hpExp1059547, ht := by decide },
  { original := ⟨82788, by norm_num⟩, p := 1059547, hp := Block82688.hp1059547, r := 920196, t := 459711, hrt := by decide, hc1 := Block82688.hc11059547, hpExp := Block82688.hpExp1059547, ht := by decide },
  { original := ⟨82789, by norm_num⟩, p := 1059571, hp := Block82688.hp1059571, r := 811621, t := 954358, hrt := by decide, hc1 := Block82688.hc11059571, hpExp := Block82688.hpExp1059571, ht := by decide },
  { original := ⟨82790, by norm_num⟩, p := 1059613, hp := Block82688.hp1059613, r := 27653, t := 996499, hrt := by decide, hc1 := Block82688.hc11059613, hpExp := Block82688.hpExp1059613, ht := by decide },
  { original := ⟨82791, by norm_num⟩, p := 1059671, hp := Block82688.hp1059671, r := 223842, t := 52355, hrt := by decide, hc1 := Block82688.hc11059671, hpExp := Block82688.hpExp1059671, ht := by decide },
  { original := ⟨82792, by norm_num⟩, p := 1059671, hp := Block82688.hp1059671, r := 322649, t := 285428, hrt := by decide, hc1 := Block82688.hc11059671, hpExp := Block82688.hpExp1059671, ht := by decide },
  { original := ⟨82793, by norm_num⟩, p := 1059671, hp := Block82688.hp1059671, r := 972969, t := 721888, hrt := by decide, hc1 := Block82688.hc11059671, hpExp := Block82688.hpExp1059671, ht := by decide },
  { original := ⟨82794, by norm_num⟩, p := 1059683, hp := Block82688.hp1059683, r := 516803, t := 629833, hrt := by decide, hc1 := Block82688.hc11059683, hpExp := Block82688.hpExp1059683, ht := by decide },
  { original := ⟨82795, by norm_num⟩, p := 1059701, hp := Block82688.hp1059701, r := 803403, t := 318197, hrt := by decide, hc1 := Block82688.hc11059701, hpExp := Block82688.hpExp1059701, ht := by decide },
  { original := ⟨82796, by norm_num⟩, p := 1059703, hp := Block82688.hp1059703, r := 406506, t := 597028, hrt := by decide, hc1 := Block82688.hc11059703, hpExp := Block82688.hpExp1059703, ht := by decide },
  { original := ⟨82797, by norm_num⟩, p := 1059713, hp := Block82688.hp1059713, r := 47904, t := 425946, hrt := by decide, hc1 := Block82688.hc11059713, hpExp := Block82688.hpExp1059713, ht := by decide },
  { original := ⟨82798, by norm_num⟩, p := 1059713, hp := Block82688.hp1059713, r := 230589, t := 1052460, hrt := by decide, hc1 := Block82688.hc11059713, hpExp := Block82688.hpExp1059713, ht := by decide },
  { original := ⟨82799, by norm_num⟩, p := 1059713, hp := Block82688.hp1059713, r := 245899, t := 641020, hrt := by decide, hc1 := Block82688.hc11059713, hpExp := Block82688.hpExp1059713, ht := by decide },
  { original := ⟨82800, by norm_num⟩, p := 1059743, hp := Block82688.hp1059743, r := 574662, t := 332972, hrt := by decide, hc1 := Block82688.hc11059743, hpExp := Block82688.hpExp1059743, ht := by decide },
  { original := ⟨82801, by norm_num⟩, p := 1059749, hp := Block82688.hp1059749, r := 96903, t := 684174, hrt := by decide, hc1 := Block82688.hc11059749, hpExp := Block82688.hpExp1059749, ht := by decide },
  { original := ⟨82802, by norm_num⟩, p := 1059769, hp := Block82688.hp1059769, r := 910988, t := 309834, hrt := by decide, hc1 := Block82688.hc11059769, hpExp := Block82688.hpExp1059769, ht := by decide },
  { original := ⟨82803, by norm_num⟩, p := 1059823, hp := Block82688.hp1059823, r := 494215, t := 283324, hrt := by decide, hc1 := Block82688.hc11059823, hpExp := Block82688.hpExp1059823, ht := by decide },
  { original := ⟨82804, by norm_num⟩, p := 1059847, hp := Block82688.hp1059847, r := 772185, t := 598851, hrt := by decide, hc1 := Block82688.hc11059847, hpExp := Block82688.hpExp1059847, ht := by decide },
  { original := ⟨82805, by norm_num⟩, p := 1059857, hp := Block82688.hp1059857, r := 65906, t := 142566, hrt := by decide, hc1 := Block82688.hc11059857, hpExp := Block82688.hpExp1059857, ht := by decide },
  { original := ⟨82806, by norm_num⟩, p := 1059871, hp := Block82688.hp1059871, r := 790297, t := 938427, hrt := by decide, hc1 := Block82688.hc11059871, hpExp := Block82688.hpExp1059871, ht := by decide },
  { original := ⟨82807, by norm_num⟩, p := 1059889, hp := Block82688.hp1059889, r := 467443, t := 1043198, hrt := by decide, hc1 := Block82688.hc11059889, hpExp := Block82688.hpExp1059889, ht := by decide },
  { original := ⟨82808, by norm_num⟩, p := 1059893, hp := Block82688.hp1059893, r := 633000, t := 491855, hrt := by decide, hc1 := Block82688.hc11059893, hpExp := Block82688.hpExp1059893, ht := by decide },
  { original := ⟨82809, by norm_num⟩, p := 1059893, hp := Block82688.hp1059893, r := 800145, t := 981932, hrt := by decide, hc1 := Block82688.hc11059893, hpExp := Block82688.hpExp1059893, ht := by decide },
  { original := ⟨82810, by norm_num⟩, p := 1059893, hp := Block82688.hp1059893, r := 1011730, t := 645999, hrt := by decide, hc1 := Block82688.hc11059893, hpExp := Block82688.hpExp1059893, ht := by decide },
  { original := ⟨82811, by norm_num⟩, p := 1059923, hp := Block82688.hp1059923, r := 864239, t := 388334, hrt := by decide, hc1 := Block82688.hc11059923, hpExp := Block82688.hpExp1059923, ht := by decide },
  { original := ⟨82812, by norm_num⟩, p := 1059937, hp := Block82688.hp1059937, r := 729861, t := 552480, hrt := by decide, hc1 := Block82688.hc11059937, hpExp := Block82688.hpExp1059937, ht := by decide },
  { original := ⟨82813, by norm_num⟩, p := 1059941, hp := Block82688.hp1059941, r := 120450, t := 141022, hrt := by decide, hc1 := Block82688.hc11059941, hpExp := Block82688.hpExp1059941, ht := by decide },
  { original := ⟨82814, by norm_num⟩, p := 1060009, hp := Block82688.hp1060009, r := 487763, t := 629456, hrt := by decide, hc1 := Block82688.hc11060009, hpExp := Block82688.hpExp1060009, ht := by decide },
  { original := ⟨82815, by norm_num⟩, p := 1060019, hp := Block82688.hp1060019, r := 884275, t := 753300, hrt := by decide, hc1 := Block82688.hc11060019, hpExp := Block82688.hpExp1060019, ht := by decide },
  { original := ⟨82816, by norm_num⟩, p := 1060021, hp := Block82688.hp1060021, r := 929741, t := 460187, hrt := by decide, hc1 := Block82688.hc11060021, hpExp := Block82688.hpExp1060021, ht := by decide },
  { original := ⟨82817, by norm_num⟩, p := 1060039, hp := Block82688.hp1060039, r := 351156, t := 1031923, hrt := by decide, hc1 := Block82688.hc11060039, hpExp := Block82688.hpExp1060039, ht := by decide },
  { original := ⟨82818, by norm_num⟩, p := 1060043, hp := Block82688.hp1060043, r := 246450, t := 723146, hrt := by decide, hc1 := Block82688.hc11060043, hpExp := Block82688.hpExp1060043, ht := by decide },
  { original := ⟨82819, by norm_num⟩, p := 1060043, hp := Block82688.hp1060043, r := 354471, t := 467370, hrt := by decide, hc1 := Block82688.hc11060043, hpExp := Block82688.hpExp1060043, ht := by decide },
  { original := ⟨82820, by norm_num⟩, p := 1060043, hp := Block82688.hp1060043, r := 569105, t := 929570, hrt := by decide, hc1 := Block82688.hc11060043, hpExp := Block82688.hpExp1060043, ht := by decide },
  { original := ⟨82821, by norm_num⟩, p := 1060061, hp := Block82688.hp1060061, r := 613567, t := 485450, hrt := by decide, hc1 := Block82688.hc11060061, hpExp := Block82688.hpExp1060061, ht := by decide },
  { original := ⟨82822, by norm_num⟩, p := 1060091, hp := Block82688.hp1060091, r := 575034, t := 845383, hrt := by decide, hc1 := Block82688.hc11060091, hpExp := Block82688.hpExp1060091, ht := by decide },
  { original := ⟨82823, by norm_num⟩, p := 1060123, hp := Block82688.hp1060123, r := 821822, t := 452355, hrt := by decide, hc1 := Block82688.hc11060123, hpExp := Block82688.hpExp1060123, ht := by decide },
  { original := ⟨82824, by norm_num⟩, p := 1060151, hp := Block82688.hp1060151, r := 355610, t := 465790, hrt := by decide, hc1 := Block82688.hc11060151, hpExp := Block82688.hpExp1060151, ht := by decide },
  { original := ⟨82825, by norm_num⟩, p := 1060201, hp := Block82688.hp1060201, r := 240189, t := 335694, hrt := by decide, hc1 := Block82688.hc11060201, hpExp := Block82688.hpExp1060201, ht := by decide },
  { original := ⟨82826, by norm_num⟩, p := 1060207, hp := Block82688.hp1060207, r := 169177, t := 471115, hrt := by decide, hc1 := Block82688.hc11060207, hpExp := Block82688.hpExp1060207, ht := by decide },
  { original := ⟨82827, by norm_num⟩, p := 1060223, hp := Block82688.hp1060223, r := 25857, t := 538593, hrt := by decide, hc1 := Block82688.hc11060223, hpExp := Block82688.hpExp1060223, ht := by decide },
  { original := ⟨82828, by norm_num⟩, p := 1060237, hp := Block82688.hp1060237, r := 370857, t := 22008, hrt := by decide, hc1 := Block82688.hc11060237, hpExp := Block82688.hpExp1060237, ht := by decide },
  { original := ⟨82829, by norm_num⟩, p := 1060237, hp := Block82688.hp1060237, r := 551014, t := 459561, hrt := by decide, hc1 := Block82688.hc11060237, hpExp := Block82688.hpExp1060237, ht := by decide },
  { original := ⟨82830, by norm_num⟩, p := 1060237, hp := Block82688.hp1060237, r := 615049, t := 578668, hrt := by decide, hc1 := Block82688.hc11060237, hpExp := Block82688.hpExp1060237, ht := by decide },
  { original := ⟨82831, by norm_num⟩, p := 1060249, hp := Block82688.hp1060249, r := 220591, t := 835924, hrt := by decide, hc1 := Block82688.hc11060249, hpExp := Block82688.hpExp1060249, ht := by decide },
  { original := ⟨82832, by norm_num⟩, p := 1060253, hp := Block82688.hp1060253, r := 636337, t := 379186, hrt := by decide, hc1 := Block82688.hc11060253, hpExp := Block82688.hpExp1060253, ht := by decide },
  { original := ⟨82833, by norm_num⟩, p := 1060271, hp := Block82688.hp1060271, r := 795833, t := 6497, hrt := by decide, hc1 := Block82688.hc11060271, hpExp := Block82688.hpExp1060271, ht := by decide },
  { original := ⟨82834, by norm_num⟩, p := 1060313, hp := Block82688.hp1060313, r := 36543, t := 678017, hrt := by decide, hc1 := Block82688.hc11060313, hpExp := Block82688.hpExp1060313, ht := by decide },
  { original := ⟨82835, by norm_num⟩, p := 1060343, hp := Block82688.hp1060343, r := 881934, t := 295852, hrt := by decide, hc1 := Block82688.hc11060343, hpExp := Block82688.hpExp1060343, ht := by decide },
  { original := ⟨82836, by norm_num⟩, p := 1060349, hp := Block82688.hp1060349, r := 49271, t := 228873, hrt := by decide, hc1 := Block82688.hc11060349, hpExp := Block82688.hpExp1060349, ht := by decide },
  { original := ⟨82837, by norm_num⟩, p := 1060357, hp := Block82688.hp1060357, r := 132836, t := 917993, hrt := by decide, hc1 := Block82688.hc11060357, hpExp := Block82688.hpExp1060357, ht := by decide },
  { original := ⟨82838, by norm_num⟩, p := 1060361, hp := Block82688.hp1060361, r := 83418, t := 597647, hrt := by decide, hc1 := Block82688.hc11060361, hpExp := Block82688.hpExp1060361, ht := by decide },
  { original := ⟨82839, by norm_num⟩, p := 1060361, hp := Block82688.hp1060361, r := 822521, t := 858216, hrt := by decide, hc1 := Block82688.hc11060361, hpExp := Block82688.hpExp1060361, ht := by decide },
  { original := ⟨82840, by norm_num⟩, p := 1060361, hp := Block82688.hp1060361, r := 839126, t := 664859, hrt := by decide, hc1 := Block82688.hc11060361, hpExp := Block82688.hpExp1060361, ht := by decide },
  { original := ⟨82841, by norm_num⟩, p := 1060379, hp := Block82688.hp1060379, r := 362473, t := 131292, hrt := by decide, hc1 := Block82688.hc11060379, hpExp := Block82688.hpExp1060379, ht := by decide },
  { original := ⟨82842, by norm_num⟩, p := 1060391, hp := Block82688.hp1060391, r := 413255, t := 296098, hrt := by decide, hc1 := Block82688.hc11060391, hpExp := Block82688.hpExp1060391, ht := by decide },
  { original := ⟨82843, by norm_num⟩, p := 1060391, hp := Block82688.hp1060391, r := 807557, t := 132411, hrt := by decide, hc1 := Block82688.hc11060391, hpExp := Block82688.hpExp1060391, ht := by decide },
  { original := ⟨82844, by norm_num⟩, p := 1060391, hp := Block82688.hp1060391, r := 838871, t := 631882, hrt := by decide, hc1 := Block82688.hc11060391, hpExp := Block82688.hpExp1060391, ht := by decide },
  { original := ⟨82845, by norm_num⟩, p := 1060393, hp := Block82688.hp1060393, r := 332868, t := 664411, hrt := by decide, hc1 := Block82688.hc11060393, hpExp := Block82688.hpExp1060393, ht := by decide },
  { original := ⟨82846, by norm_num⟩, p := 1060403, hp := Block82688.hp1060403, r := 989645, t := 685206, hrt := by decide, hc1 := Block82688.hc11060403, hpExp := Block82688.hpExp1060403, ht := by decide },
  { original := ⟨82847, by norm_num⟩, p := 1060427, hp := Block82688.hp1060427, r := 327750, t := 857674, hrt := by decide, hc1 := Block82688.hc11060427, hpExp := Block82688.hpExp1060427, ht := by decide },
  { original := ⟨82848, by norm_num⟩, p := 1060427, hp := Block82688.hp1060427, r := 665557, t := 83766, hrt := by decide, hc1 := Block82688.hc11060427, hpExp := Block82688.hpExp1060427, ht := by decide },
  { original := ⟨82849, by norm_num⟩, p := 1060427, hp := Block82688.hp1060427, r := 968493, t := 118987, hrt := by decide, hc1 := Block82688.hc11060427, hpExp := Block82688.hpExp1060427, ht := by decide },
  { original := ⟨82850, by norm_num⟩, p := 1060441, hp := Block82688.hp1060441, r := 154612, t := 105186, hrt := by decide, hc1 := Block82688.hc11060441, hpExp := Block82688.hpExp1060441, ht := by decide },
  { original := ⟨82851, by norm_num⟩, p := 1060441, hp := Block82688.hp1060441, r := 189104, t := 402175, hrt := by decide, hc1 := Block82688.hc11060441, hpExp := Block82688.hpExp1060441, ht := by decide },
  { original := ⟨82852, by norm_num⟩, p := 1060441, hp := Block82688.hp1060441, r := 348845, t := 553080, hrt := by decide, hc1 := Block82688.hc11060441, hpExp := Block82688.hpExp1060441, ht := by decide },
  { original := ⟨82853, by norm_num⟩, p := 1060453, hp := Block82688.hp1060453, r := 774034, t := 902220, hrt := by decide, hc1 := Block82688.hc11060453, hpExp := Block82688.hpExp1060453, ht := by decide },
  { original := ⟨82854, by norm_num⟩, p := 1060469, hp := Block82688.hp1060469, r := 421118, t := 590790, hrt := by decide, hc1 := Block82688.hc11060469, hpExp := Block82688.hpExp1060469, ht := by decide },
  { original := ⟨82855, by norm_num⟩, p := 1060487, hp := Block82688.hp1060487, r := 859194, t := 124611, hrt := by decide, hc1 := Block82688.hc11060487, hpExp := Block82688.hpExp1060487, ht := by decide },
  { original := ⟨82856, by norm_num⟩, p := 1060519, hp := Block82688.hp1060519, r := 663189, t := 556040, hrt := by decide, hc1 := Block82688.hc11060519, hpExp := Block82688.hpExp1060519, ht := by decide },
  { original := ⟨82857, by norm_num⟩, p := 1060529, hp := Block82688.hp1060529, r := 302193, t := 273085, hrt := by decide, hc1 := Block82688.hc11060529, hpExp := Block82688.hpExp1060529, ht := by decide },
  { original := ⟨82858, by norm_num⟩, p := 1060567, hp := Block82688.hp1060567, r := 682665, t := 468755, hrt := by decide, hc1 := Block82688.hc11060567, hpExp := Block82688.hpExp1060567, ht := by decide },
  { original := ⟨82859, by norm_num⟩, p := 1060571, hp := Block82688.hp1060571, r := 716456, t := 989352, hrt := by decide, hc1 := Block82688.hc11060571, hpExp := Block82688.hpExp1060571, ht := by decide },
  { original := ⟨82860, by norm_num⟩, p := 1060589, hp := Block82688.hp1060589, r := 906503, t := 337725, hrt := by decide, hc1 := Block82688.hc11060589, hpExp := Block82688.hpExp1060589, ht := by decide },
  { original := ⟨82861, by norm_num⟩, p := 1060673, hp := Block82688.hp1060673, r := 480781, t := 83433, hrt := by decide, hc1 := Block82688.hc11060673, hpExp := Block82688.hpExp1060673, ht := by decide },
  { original := ⟨82862, by norm_num⟩, p := 1060687, hp := Block82688.hp1060687, r := 396485, t := 842609, hrt := by decide, hc1 := Block82688.hc11060687, hpExp := Block82688.hpExp1060687, ht := by decide },
  { original := ⟨82863, by norm_num⟩, p := 1060721, hp := Block82688.hp1060721, r := 287090, t := 755348, hrt := by decide, hc1 := Block82688.hc11060721, hpExp := Block82688.hpExp1060721, ht := by decide },
  { original := ⟨82864, by norm_num⟩, p := 1060721, hp := Block82688.hp1060721, r := 485561, t := 860312, hrt := by decide, hc1 := Block82688.hc11060721, hpExp := Block82688.hpExp1060721, ht := by decide },
  { original := ⟨82865, by norm_num⟩, p := 1060721, hp := Block82688.hp1060721, r := 932248, t := 505782, hrt := by decide, hc1 := Block82688.hc11060721, hpExp := Block82688.hpExp1060721, ht := by decide },
  { original := ⟨82866, by norm_num⟩, p := 1060739, hp := Block82688.hp1060739, r := 68005, t := 9900, hrt := by decide, hc1 := Block82688.hc11060739, hpExp := Block82688.hpExp1060739, ht := by decide },
  { original := ⟨82867, by norm_num⟩, p := 1060747, hp := Block82688.hp1060747, r := 58882, t := 912539, hrt := by decide, hc1 := Block82688.hc11060747, hpExp := Block82688.hpExp1060747, ht := by decide },
  { original := ⟨82868, by norm_num⟩, p := 1060747, hp := Block82688.hp1060747, r := 143405, t := 890474, hrt := by decide, hc1 := Block82688.hc11060747, hpExp := Block82688.hpExp1060747, ht := by decide },
  { original := ⟨82869, by norm_num⟩, p := 1060747, hp := Block82688.hp1060747, r := 165800, t := 318481, hrt := by decide, hc1 := Block82688.hc11060747, hpExp := Block82688.hpExp1060747, ht := by decide },
  { original := ⟨82870, by norm_num⟩, p := 1060781, hp := Block82688.hp1060781, r := 583581, t := 698771, hrt := by decide, hc1 := Block82688.hc11060781, hpExp := Block82688.hpExp1060781, ht := by decide },
  { original := ⟨82871, by norm_num⟩, p := 1060867, hp := Block82688.hp1060867, r := 347810, t := 59318, hrt := by decide, hc1 := Block82688.hc11060867, hpExp := Block82688.hpExp1060867, ht := by decide },
  { original := ⟨82872, by norm_num⟩, p := 1060883, hp := Block82688.hp1060883, r := 204930, t := 239395, hrt := by decide, hc1 := Block82688.hc11060883, hpExp := Block82688.hpExp1060883, ht := by decide },
  { original := ⟨82873, by norm_num⟩, p := 1060937, hp := Block82688.hp1060937, r := 521859, t := 83659, hrt := by decide, hc1 := Block82688.hc11060937, hpExp := Block82688.hpExp1060937, ht := by decide },
  { original := ⟨82874, by norm_num⟩, p := 1060949, hp := Block82688.hp1060949, r := 59541, t := 479526, hrt := by decide, hc1 := Block82688.hc11060949, hpExp := Block82688.hpExp1060949, ht := by decide },
  { original := ⟨82875, by norm_num⟩, p := 1060949, hp := Block82688.hp1060949, r := 703686, t := 809354, hrt := by decide, hc1 := Block82688.hc11060949, hpExp := Block82688.hpExp1060949, ht := by decide },
  { original := ⟨82876, by norm_num⟩, p := 1060949, hp := Block82688.hp1060949, r := 715457, t := 833018, hrt := by decide, hc1 := Block82688.hc11060949, hpExp := Block82688.hpExp1060949, ht := by decide },
  { original := ⟨82877, by norm_num⟩, p := 1060963, hp := Block82688.hp1060963, r := 340721, t := 397474, hrt := by decide, hc1 := Block82688.hc11060963, hpExp := Block82688.hpExp1060963, ht := by decide },
  { original := ⟨82878, by norm_num⟩, p := 1060963, hp := Block82688.hp1060963, r := 544355, t := 651656, hrt := by decide, hc1 := Block82688.hc11060963, hpExp := Block82688.hpExp1060963, ht := by decide },
  { original := ⟨82879, by norm_num⟩, p := 1060963, hp := Block82688.hp1060963, r := 613480, t := 11833, hrt := by decide, hc1 := Block82688.hc11060963, hpExp := Block82688.hpExp1060963, ht := by decide },
  { original := ⟨82880, by norm_num⟩, p := 1060981, hp := Block82688.hp1060981, r := 596277, t := 247960, hrt := by decide, hc1 := Block82688.hc11060981, hpExp := Block82688.hpExp1060981, ht := by decide },
  { original := ⟨82881, by norm_num⟩, p := 1060981, hp := Block82688.hp1060981, r := 794615, t := 388163, hrt := by decide, hc1 := Block82688.hc11060981, hpExp := Block82688.hpExp1060981, ht := by decide },
  { original := ⟨82882, by norm_num⟩, p := 1060981, hp := Block82688.hp1060981, r := 984942, t := 424858, hrt := by decide, hc1 := Block82688.hc11060981, hpExp := Block82688.hpExp1060981, ht := by decide },
  { original := ⟨82883, by norm_num⟩, p := 1060991, hp := Block82688.hp1060991, r := 104614, t := 249599, hrt := by decide, hc1 := Block82688.hc11060991, hpExp := Block82688.hpExp1060991, ht := by decide },
  { original := ⟨82884, by norm_num⟩, p := 1060993, hp := Block82688.hp1060993, r := 381375, t := 152789, hrt := by decide, hc1 := Block82688.hc11060993, hpExp := Block82688.hpExp1060993, ht := by decide },
  { original := ⟨82885, by norm_num⟩, p := 1061033, hp := Block82688.hp1061033, r := 583154, t := 410348, hrt := by decide, hc1 := Block82688.hc11061033, hpExp := Block82688.hpExp1061033, ht := by decide },
  { original := ⟨82886, by norm_num⟩, p := 1061057, hp := Block82688.hp1061057, r := 432488, t := 535021, hrt := by decide, hc1 := Block82688.hc11061057, hpExp := Block82688.hpExp1061057, ht := by decide },
  { original := ⟨82887, by norm_num⟩, p := 1061069, hp := Block82688.hp1061069, r := 229368, t := 970054, hrt := by decide, hc1 := Block82688.hc11061069, hpExp := Block82688.hpExp1061069, ht := by decide },
  { original := ⟨82888, by norm_num⟩, p := 1061087, hp := Block82688.hp1061087, r := 715949, t := 933697, hrt := by decide, hc1 := Block82688.hc11061087, hpExp := Block82688.hpExp1061087, ht := by decide },
  { original := ⟨82889, by norm_num⟩, p := 1061101, hp := Block82688.hp1061101, r := 497456, t := 951530, hrt := by decide, hc1 := Block82688.hc11061101, hpExp := Block82688.hpExp1061101, ht := by decide },
  { original := ⟨82890, by norm_num⟩, p := 1061107, hp := Block82688.hp1061107, r := 665784, t := 507105, hrt := by decide, hc1 := Block82688.hc11061107, hpExp := Block82688.hpExp1061107, ht := by decide },
  { original := ⟨82891, by norm_num⟩, p := 1061117, hp := Block82688.hp1061117, r := 895954, t := 450352, hrt := by decide, hc1 := Block82688.hc11061117, hpExp := Block82688.hpExp1061117, ht := by decide },
  { original := ⟨82892, by norm_num⟩, p := 1061129, hp := Block82688.hp1061129, r := 851558, t := 323150, hrt := by decide, hc1 := Block82688.hc11061129, hpExp := Block82688.hpExp1061129, ht := by decide },
  { original := ⟨82893, by norm_num⟩, p := 1061141, hp := Block82688.hp1061141, r := 601131, t := 178099, hrt := by decide, hc1 := Block82688.hc11061141, hpExp := Block82688.hpExp1061141, ht := by decide },
  { original := ⟨82894, by norm_num⟩, p := 1061143, hp := Block82688.hp1061143, r := 912865, t := 237600, hrt := by decide, hc1 := Block82688.hc11061143, hpExp := Block82688.hpExp1061143, ht := by decide },
  { original := ⟨82895, by norm_num⟩, p := 1061149, hp := Block82688.hp1061149, r := 264904, t := 49324, hrt := by decide, hc1 := Block82688.hc11061149, hpExp := Block82688.hpExp1061149, ht := by decide },
  { original := ⟨82896, by norm_num⟩, p := 1061149, hp := Block82688.hp1061149, r := 516575, t := 859990, hrt := by decide, hc1 := Block82688.hc11061149, hpExp := Block82688.hpExp1061149, ht := by decide },
  { original := ⟨82897, by norm_num⟩, p := 1061149, hp := Block82688.hp1061149, r := 1055815, t := 151835, hrt := by decide, hc1 := Block82688.hc11061149, hpExp := Block82688.hpExp1061149, ht := by decide },
  { original := ⟨82898, by norm_num⟩, p := 1061171, hp := Block82688.hp1061171, r := 882424, t := 851156, hrt := by decide, hc1 := Block82688.hc11061171, hpExp := Block82688.hpExp1061171, ht := by decide },
  { original := ⟨82899, by norm_num⟩, p := 1061189, hp := Block82688.hp1061189, r := 434452, t := 937332, hrt := by decide, hc1 := Block82688.hc11061189, hpExp := Block82688.hpExp1061189, ht := by decide },
  { original := ⟨82900, by norm_num⟩, p := 1061189, hp := Block82688.hp1061189, r := 849260, t := 484025, hrt := by decide, hc1 := Block82688.hc11061189, hpExp := Block82688.hpExp1061189, ht := by decide },
  { original := ⟨82901, by norm_num⟩, p := 1061189, hp := Block82688.hp1061189, r := 866039, t := 701021, hrt := by decide, hc1 := Block82688.hc11061189, hpExp := Block82688.hpExp1061189, ht := by decide },
  { original := ⟨82902, by norm_num⟩, p := 1061227, hp := Block82688.hp1061227, r := 32486, t := 358970, hrt := by decide, hc1 := Block82688.hc11061227, hpExp := Block82688.hpExp1061227, ht := by decide },
  { original := ⟨82903, by norm_num⟩, p := 1061251, hp := Block82688.hp1061251, r := 318875, t := 274769, hrt := by decide, hc1 := Block82688.hc11061251, hpExp := Block82688.hpExp1061251, ht := by decide },
  { original := ⟨82904, by norm_num⟩, p := 1061261, hp := Block82688.hp1061261, r := 55128, t := 932112, hrt := by decide, hc1 := Block82688.hc11061261, hpExp := Block82688.hpExp1061261, ht := by decide },
  { original := ⟨82905, by norm_num⟩, p := 1061287, hp := Block82688.hp1061287, r := 412101, t := 332139, hrt := by decide, hc1 := Block82688.hc11061287, hpExp := Block82688.hpExp1061287, ht := by decide },
  { original := ⟨82906, by norm_num⟩, p := 1061287, hp := Block82688.hp1061287, r := 553962, t := 176225, hrt := by decide, hc1 := Block82688.hc11061287, hpExp := Block82688.hpExp1061287, ht := by decide },
  { original := ⟨82907, by norm_num⟩, p := 1061287, hp := Block82688.hp1061287, r := 666379, t := 552923, hrt := by decide, hc1 := Block82688.hc11061287, hpExp := Block82688.hpExp1061287, ht := by decide },
  { original := ⟨82908, by norm_num⟩, p := 1061297, hp := Block82688.hp1061297, r := 199502, t := 235427, hrt := by decide, hc1 := Block82688.hc11061297, hpExp := Block82688.hpExp1061297, ht := by decide },
  { original := ⟨82909, by norm_num⟩, p := 1061317, hp := Block82688.hp1061317, r := 251196, t := 563423, hrt := by decide, hc1 := Block82688.hc11061317, hpExp := Block82688.hpExp1061317, ht := by decide },
  { original := ⟨82910, by norm_num⟩, p := 1061317, hp := Block82688.hp1061317, r := 348390, t := 409642, hrt := by decide, hc1 := Block82688.hc11061317, hpExp := Block82688.hpExp1061317, ht := by decide },
  { original := ⟨82911, by norm_num⟩, p := 1061317, hp := Block82688.hp1061317, r := 853989, t := 88252, hrt := by decide, hc1 := Block82688.hc11061317, hpExp := Block82688.hpExp1061317, ht := by decide },
  { original := ⟨82912, by norm_num⟩, p := 1061323, hp := Block82688.hp1061323, r := 416655, t := 961464, hrt := by decide, hc1 := Block82688.hc11061323, hpExp := Block82688.hpExp1061323, ht := by decide },
  { original := ⟨82913, by norm_num⟩, p := 1061363, hp := Block82688.hp1061363, r := 847922, t := 641742, hrt := by decide, hc1 := Block82688.hc11061363, hpExp := Block82688.hpExp1061363, ht := by decide },
  { original := ⟨82914, by norm_num⟩, p := 1061377, hp := Block82688.hp1061377, r := 93862, t := 1037261, hrt := by decide, hc1 := Block82688.hc11061377, hpExp := Block82688.hpExp1061377, ht := by decide },
  { original := ⟨82915, by norm_num⟩, p := 1061377, hp := Block82688.hp1061377, r := 177577, t := 972614, hrt := by decide, hc1 := Block82688.hc11061377, hpExp := Block82688.hpExp1061377, ht := by decide },
  { original := ⟨82916, by norm_num⟩, p := 1061377, hp := Block82688.hp1061377, r := 424171, t := 112879, hrt := by decide, hc1 := Block82688.hc11061377, hpExp := Block82688.hpExp1061377, ht := by decide },
  { original := ⟨82917, by norm_num⟩, p := 1061393, hp := Block82688.hp1061393, r := 196475, t := 592162, hrt := by decide, hc1 := Block82688.hc11061393, hpExp := Block82688.hpExp1061393, ht := by decide },
  { original := ⟨82918, by norm_num⟩, p := 1061393, hp := Block82688.hp1061393, r := 539605, t := 1060578, hrt := by decide, hc1 := Block82688.hc11061393, hpExp := Block82688.hpExp1061393, ht := by decide },
  { original := ⟨82919, by norm_num⟩, p := 1061393, hp := Block82688.hp1061393, r := 1001733, t := 470046, hrt := by decide, hc1 := Block82688.hc11061393, hpExp := Block82688.hpExp1061393, ht := by decide },
  { original := ⟨82920, by norm_num⟩, p := 1061407, hp := Block82688.hp1061407, r := 13565, t := 670998, hrt := by decide, hc1 := Block82688.hc11061407, hpExp := Block82688.hpExp1061407, ht := by decide },
  { original := ⟨82921, by norm_num⟩, p := 1061407, hp := Block82688.hp1061407, r := 350851, t := 985896, hrt := by decide, hc1 := Block82688.hc11061407, hpExp := Block82688.hpExp1061407, ht := by decide },
  { original := ⟨82922, by norm_num⟩, p := 1061407, hp := Block82688.hp1061407, r := 373589, t := 465920, hrt := by decide, hc1 := Block82688.hc11061407, hpExp := Block82688.hpExp1061407, ht := by decide },
  { original := ⟨82923, by norm_num⟩, p := 1061441, hp := Block82688.hp1061441, r := 788845, t := 804114, hrt := by decide, hc1 := Block82688.hc11061441, hpExp := Block82688.hpExp1061441, ht := by decide },
  { original := ⟨82924, by norm_num⟩, p := 1061453, hp := Block82688.hp1061453, r := 187850, t := 556110, hrt := by decide, hc1 := Block82688.hc11061453, hpExp := Block82688.hpExp1061453, ht := by decide },
  { original := ⟨82925, by norm_num⟩, p := 1061483, hp := Block82688.hp1061483, r := 591893, t := 868055, hrt := by decide, hc1 := Block82688.hc11061483, hpExp := Block82688.hpExp1061483, ht := by decide },
  { original := ⟨82926, by norm_num⟩, p := 1061527, hp := Block82688.hp1061527, r := 334893, t := 896714, hrt := by decide, hc1 := Block82688.hc11061527, hpExp := Block82688.hpExp1061527, ht := by decide },
  { original := ⟨82927, by norm_num⟩, p := 1061569, hp := Block82688.hp1061569, r := 873388, t := 312721, hrt := by decide, hc1 := Block82688.hc11061569, hpExp := Block82688.hpExp1061569, ht := by decide },
  { original := ⟨82928, by norm_num⟩, p := 1061573, hp := Block82688.hp1061573, r := 589314, t := 963035, hrt := by decide, hc1 := Block82688.hc11061573, hpExp := Block82688.hpExp1061573, ht := by decide },
  { original := ⟨82929, by norm_num⟩, p := 1061591, hp := Block82688.hp1061591, r := 302018, t := 696073, hrt := by decide, hc1 := Block82688.hc11061591, hpExp := Block82688.hpExp1061591, ht := by decide },
  { original := ⟨82930, by norm_num⟩, p := 1061597, hp := Block82688.hp1061597, r := 1013993, t := 1047674, hrt := by decide, hc1 := Block82688.hc11061597, hpExp := Block82688.hpExp1061597, ht := by decide },
  { original := ⟨82931, by norm_num⟩, p := 1061609, hp := Block82688.hp1061609, r := 764033, t := 827996, hrt := by decide, hc1 := Block82688.hc11061609, hpExp := Block82688.hpExp1061609, ht := by decide },
  { original := ⟨82932, by norm_num⟩, p := 1061617, hp := Block82688.hp1061617, r := 404616, t := 106790, hrt := by decide, hc1 := Block82688.hc11061617, hpExp := Block82688.hpExp1061617, ht := by decide },
  { original := ⟨82933, by norm_num⟩, p := 1061623, hp := Block82688.hp1061623, r := 37612, t := 664913, hrt := by decide, hc1 := Block82688.hc11061623, hpExp := Block82688.hpExp1061623, ht := by decide },
  { original := ⟨82934, by norm_num⟩, p := 1061623, hp := Block82688.hp1061623, r := 627964, t := 691463, hrt := by decide, hc1 := Block82688.hc11061623, hpExp := Block82688.hpExp1061623, ht := by decide },
  { original := ⟨82935, by norm_num⟩, p := 1061623, hp := Block82688.hp1061623, r := 924445, t := 766870, hrt := by decide, hc1 := Block82688.hc11061623, hpExp := Block82688.hpExp1061623, ht := by decide },
  { original := ⟨82936, by norm_num⟩, p := 1061629, hp := Block82688.hp1061629, r := 778903, t := 389842, hrt := by decide, hc1 := Block82688.hc11061629, hpExp := Block82688.hpExp1061629, ht := by decide },
  { original := ⟨82937, by norm_num⟩, p := 1061629, hp := Block82688.hp1061629, r := 919956, t := 983511, hrt := by decide, hc1 := Block82688.hc11061629, hpExp := Block82688.hpExp1061629, ht := by decide },
  { original := ⟨82938, by norm_num⟩, p := 1061629, hp := Block82688.hp1061629, r := 992407, t := 749905, hrt := by decide, hc1 := Block82688.hc11061629, hpExp := Block82688.hpExp1061629, ht := by decide },
  { original := ⟨82939, by norm_num⟩, p := 1061677, hp := Block82688.hp1061677, r := 327418, t := 639775, hrt := by decide, hc1 := Block82688.hc11061677, hpExp := Block82688.hpExp1061677, ht := by decide },
  { original := ⟨82940, by norm_num⟩, p := 1061689, hp := Block82688.hp1061689, r := 728894, t := 741092, hrt := by decide, hc1 := Block82688.hc11061689, hpExp := Block82688.hpExp1061689, ht := by decide },
  { original := ⟨82941, by norm_num⟩, p := 1061699, hp := Block82688.hp1061699, r := 808931, t := 46426, hrt := by decide, hc1 := Block82688.hc11061699, hpExp := Block82688.hpExp1061699, ht := by decide },
  { original := ⟨82942, by norm_num⟩, p := 1061707, hp := Block82688.hp1061707, r := 1027016, t := 257434, hrt := by decide, hc1 := Block82688.hc11061707, hpExp := Block82688.hpExp1061707, ht := by decide },
  { original := ⟨82943, by norm_num⟩, p := 1061737, hp := Block82688.hp1061737, r := 995911, t := 824101, hrt := by decide, hc1 := Block82688.hc11061737, hpExp := Block82688.hpExp1061737, ht := by decide },
  { original := ⟨82944, by norm_num⟩, p := 1061759, hp := Block82688.hp1061759, r := 44292, t := 506246, hrt := by decide, hc1 := Block82688.hc11061759, hpExp := Block82688.hpExp1061759, ht := by decide },
  { original := ⟨82945, by norm_num⟩, p := 1061759, hp := Block82688.hp1061759, r := 213922, t := 845754, hrt := by decide, hc1 := Block82688.hc11061759, hpExp := Block82688.hpExp1061759, ht := by decide },
  { original := ⟨82946, by norm_num⟩, p := 1061759, hp := Block82688.hp1061759, r := 1053814, t := 771518, hrt := by decide, hc1 := Block82688.hc11061759, hpExp := Block82688.hpExp1061759, ht := by decide },
  { original := ⟨82947, by norm_num⟩, p := 1061779, hp := Block82688.hp1061779, r := 409108, t := 1052142, hrt := by decide, hc1 := Block82688.hc11061779, hpExp := Block82688.hpExp1061779, ht := by decide },
  { original := ⟨82948, by norm_num⟩, p := 1061783, hp := Block82688.hp1061783, r := 846317, t := 598321, hrt := by decide, hc1 := Block82688.hc11061783, hpExp := Block82688.hpExp1061783, ht := by decide },
  { original := ⟨82949, by norm_num⟩, p := 1061831, hp := Block82688.hp1061831, r := 938292, t := 250955, hrt := by decide, hc1 := Block82688.hc11061831, hpExp := Block82688.hpExp1061831, ht := by decide },
  { original := ⟨82950, by norm_num⟩, p := 1061867, hp := Block82688.hp1061867, r := 362026, t := 575519, hrt := by decide, hc1 := Block82688.hc11061867, hpExp := Block82688.hpExp1061867, ht := by decide },
  { original := ⟨82951, by norm_num⟩, p := 1061869, hp := Block82688.hp1061869, r := 460812, t := 550713, hrt := by decide, hc1 := Block82688.hc11061869, hpExp := Block82688.hpExp1061869, ht := by decide },
  { original := ⟨82952, by norm_num⟩, p := 1061903, hp := Block82688.hp1061903, r := 718901, t := 53780, hrt := by decide, hc1 := Block82688.hc11061903, hpExp := Block82688.hpExp1061903, ht := by decide },
  { original := ⟨82953, by norm_num⟩, p := 1061909, hp := Block82688.hp1061909, r := 654339, t := 257423, hrt := by decide, hc1 := Block82688.hc11061909, hpExp := Block82688.hpExp1061909, ht := by decide },
  { original := ⟨82954, by norm_num⟩, p := 1061911, hp := Block82688.hp1061911, r := 35737, t := 9784, hrt := by decide, hc1 := Block82688.hc11061911, hpExp := Block82688.hpExp1061911, ht := by decide },
  { original := ⟨82955, by norm_num⟩, p := 1061911, hp := Block82688.hp1061911, r := 131121, t := 482272, hrt := by decide, hc1 := Block82688.hc11061911, hpExp := Block82688.hpExp1061911, ht := by decide },
  { original := ⟨82956, by norm_num⟩, p := 1061911, hp := Block82688.hp1061911, r := 433208, t := 569855, hrt := by decide, hc1 := Block82688.hc11061911, hpExp := Block82688.hpExp1061911, ht := by decide },
  { original := ⟨82957, by norm_num⟩, p := 1061959, hp := Block82688.hp1061959, r := 360914, t := 532822, hrt := by decide, hc1 := Block82688.hc11061959, hpExp := Block82688.hpExp1061959, ht := by decide },
  { original := ⟨82958, by norm_num⟩, p := 1061959, hp := Block82688.hp1061959, r := 407889, t := 85056, hrt := by decide, hc1 := Block82688.hc11061959, hpExp := Block82688.hpExp1061959, ht := by decide },
  { original := ⟨82959, by norm_num⟩, p := 1061959, hp := Block82688.hp1061959, r := 484029, t := 444081, hrt := by decide, hc1 := Block82688.hc11061959, hpExp := Block82688.hpExp1061959, ht := by decide },
  { original := ⟨82960, by norm_num⟩, p := 1061993, hp := Block82688.hp1061993, r := 820864, t := 451908, hrt := by decide, hc1 := Block82688.hc11061993, hpExp := Block82688.hpExp1061993, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime82688 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert82688 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert82688_original : CertSeq 82688 cert82688 := by intro i; fin_cases i <;> rfl

theorem cert82688_rawRoot (i : Fin 256) : rawEval (cert82688 i).p (cert82688 i).r = 0 := by
  exact cert_rawRoot (cert82688 i)

@[simp] theorem prime82688_absNorm (i : Fin 256) :
    (prime82688 i).asIdeal.absNorm = (cert82688 i).p := by
  simp [prime82688]

@[simp] theorem prime82688_inertiaDeg (i : Fin 256) :
    (prime82688 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime82688]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert82688_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert82688_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime82688_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime82688_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
