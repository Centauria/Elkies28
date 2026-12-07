import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block39680
theorem hp476737 : Nat.Prime 476737 := by norm_num
theorem hc1476737 : (K28Cubic.c1 : ZMod 476737) ≠ 0 := by decide
theorem hpExp476737 : ¬ 476737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476753 : Nat.Prime 476753 := by norm_num
theorem hc1476753 : (K28Cubic.c1 : ZMod 476753) ≠ 0 := by decide
theorem hpExp476753 : ¬ 476753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476759 : Nat.Prime 476759 := by norm_num
theorem hc1476759 : (K28Cubic.c1 : ZMod 476759) ≠ 0 := by decide
theorem hpExp476759 : ¬ 476759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476803 : Nat.Prime 476803 := by norm_num
theorem hc1476803 : (K28Cubic.c1 : ZMod 476803) ≠ 0 := by decide
theorem hpExp476803 : ¬ 476803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476831 : Nat.Prime 476831 := by norm_num
theorem hc1476831 : (K28Cubic.c1 : ZMod 476831) ≠ 0 := by decide
theorem hpExp476831 : ¬ 476831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476849 : Nat.Prime 476849 := by norm_num
theorem hc1476849 : (K28Cubic.c1 : ZMod 476849) ≠ 0 := by decide
theorem hpExp476849 : ¬ 476849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476863 : Nat.Prime 476863 := by norm_num
theorem hc1476863 : (K28Cubic.c1 : ZMod 476863) ≠ 0 := by decide
theorem hpExp476863 : ¬ 476863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476911 : Nat.Prime 476911 := by norm_num
theorem hc1476911 : (K28Cubic.c1 : ZMod 476911) ≠ 0 := by decide
theorem hpExp476911 : ¬ 476911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476921 : Nat.Prime 476921 := by norm_num
theorem hc1476921 : (K28Cubic.c1 : ZMod 476921) ≠ 0 := by decide
theorem hpExp476921 : ¬ 476921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476929 : Nat.Prime 476929 := by norm_num
theorem hc1476929 : (K28Cubic.c1 : ZMod 476929) ≠ 0 := by decide
theorem hpExp476929 : ¬ 476929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476977 : Nat.Prime 476977 := by norm_num
theorem hc1476977 : (K28Cubic.c1 : ZMod 476977) ≠ 0 := by decide
theorem hpExp476977 : ¬ 476977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp476981 : Nat.Prime 476981 := by norm_num
theorem hc1476981 : (K28Cubic.c1 : ZMod 476981) ≠ 0 := by decide
theorem hpExp476981 : ¬ 476981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 476981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477013 : Nat.Prime 477013 := by norm_num
theorem hc1477013 : (K28Cubic.c1 : ZMod 477013) ≠ 0 := by decide
theorem hpExp477013 : ¬ 477013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477031 : Nat.Prime 477031 := by norm_num
theorem hc1477031 : (K28Cubic.c1 : ZMod 477031) ≠ 0 := by decide
theorem hpExp477031 : ¬ 477031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477047 : Nat.Prime 477047 := by norm_num
theorem hc1477047 : (K28Cubic.c1 : ZMod 477047) ≠ 0 := by decide
theorem hpExp477047 : ¬ 477047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477149 : Nat.Prime 477149 := by norm_num
theorem hc1477149 : (K28Cubic.c1 : ZMod 477149) ≠ 0 := by decide
theorem hpExp477149 : ¬ 477149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477163 : Nat.Prime 477163 := by norm_num
theorem hc1477163 : (K28Cubic.c1 : ZMod 477163) ≠ 0 := by decide
theorem hpExp477163 : ¬ 477163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477209 : Nat.Prime 477209 := by norm_num
theorem hc1477209 : (K28Cubic.c1 : ZMod 477209) ≠ 0 := by decide
theorem hpExp477209 : ¬ 477209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477229 : Nat.Prime 477229 := by norm_num
theorem hc1477229 : (K28Cubic.c1 : ZMod 477229) ≠ 0 := by decide
theorem hpExp477229 : ¬ 477229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477259 : Nat.Prime 477259 := by norm_num
theorem hc1477259 : (K28Cubic.c1 : ZMod 477259) ≠ 0 := by decide
theorem hpExp477259 : ¬ 477259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477277 : Nat.Prime 477277 := by norm_num
theorem hc1477277 : (K28Cubic.c1 : ZMod 477277) ≠ 0 := by decide
theorem hpExp477277 : ¬ 477277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477293 : Nat.Prime 477293 := by norm_num
theorem hc1477293 : (K28Cubic.c1 : ZMod 477293) ≠ 0 := by decide
theorem hpExp477293 : ¬ 477293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477313 : Nat.Prime 477313 := by norm_num
theorem hc1477313 : (K28Cubic.c1 : ZMod 477313) ≠ 0 := by decide
theorem hpExp477313 : ¬ 477313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477329 : Nat.Prime 477329 := by norm_num
theorem hc1477329 : (K28Cubic.c1 : ZMod 477329) ≠ 0 := by decide
theorem hpExp477329 : ¬ 477329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477341 : Nat.Prime 477341 := by norm_num
theorem hc1477341 : (K28Cubic.c1 : ZMod 477341) ≠ 0 := by decide
theorem hpExp477341 : ¬ 477341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477359 : Nat.Prime 477359 := by norm_num
theorem hc1477359 : (K28Cubic.c1 : ZMod 477359) ≠ 0 := by decide
theorem hpExp477359 : ¬ 477359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477409 : Nat.Prime 477409 := by norm_num
theorem hc1477409 : (K28Cubic.c1 : ZMod 477409) ≠ 0 := by decide
theorem hpExp477409 : ¬ 477409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477439 : Nat.Prime 477439 := by norm_num
theorem hc1477439 : (K28Cubic.c1 : ZMod 477439) ≠ 0 := by decide
theorem hpExp477439 : ¬ 477439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477469 : Nat.Prime 477469 := by norm_num
theorem hc1477469 : (K28Cubic.c1 : ZMod 477469) ≠ 0 := by decide
theorem hpExp477469 : ¬ 477469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477497 : Nat.Prime 477497 := by norm_num
theorem hc1477497 : (K28Cubic.c1 : ZMod 477497) ≠ 0 := by decide
theorem hpExp477497 : ¬ 477497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477511 : Nat.Prime 477511 := by norm_num
theorem hc1477511 : (K28Cubic.c1 : ZMod 477511) ≠ 0 := by decide
theorem hpExp477511 : ¬ 477511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477517 : Nat.Prime 477517 := by norm_num
theorem hc1477517 : (K28Cubic.c1 : ZMod 477517) ≠ 0 := by decide
theorem hpExp477517 : ¬ 477517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477523 : Nat.Prime 477523 := by norm_num
theorem hc1477523 : (K28Cubic.c1 : ZMod 477523) ≠ 0 := by decide
theorem hpExp477523 : ¬ 477523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477539 : Nat.Prime 477539 := by norm_num
theorem hc1477539 : (K28Cubic.c1 : ZMod 477539) ≠ 0 := by decide
theorem hpExp477539 : ¬ 477539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477551 : Nat.Prime 477551 := by norm_num
theorem hc1477551 : (K28Cubic.c1 : ZMod 477551) ≠ 0 := by decide
theorem hpExp477551 : ¬ 477551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477553 : Nat.Prime 477553 := by norm_num
theorem hc1477553 : (K28Cubic.c1 : ZMod 477553) ≠ 0 := by decide
theorem hpExp477553 : ¬ 477553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477571 : Nat.Prime 477571 := by norm_num
theorem hc1477571 : (K28Cubic.c1 : ZMod 477571) ≠ 0 := by decide
theorem hpExp477571 : ¬ 477571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477593 : Nat.Prime 477593 := by norm_num
theorem hc1477593 : (K28Cubic.c1 : ZMod 477593) ≠ 0 := by decide
theorem hpExp477593 : ¬ 477593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477623 : Nat.Prime 477623 := by norm_num
theorem hc1477623 : (K28Cubic.c1 : ZMod 477623) ≠ 0 := by decide
theorem hpExp477623 : ¬ 477623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477637 : Nat.Prime 477637 := by norm_num
theorem hc1477637 : (K28Cubic.c1 : ZMod 477637) ≠ 0 := by decide
theorem hpExp477637 : ¬ 477637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477677 : Nat.Prime 477677 := by norm_num
theorem hc1477677 : (K28Cubic.c1 : ZMod 477677) ≠ 0 := by decide
theorem hpExp477677 : ¬ 477677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477721 : Nat.Prime 477721 := by norm_num
theorem hc1477721 : (K28Cubic.c1 : ZMod 477721) ≠ 0 := by decide
theorem hpExp477721 : ¬ 477721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477727 : Nat.Prime 477727 := by norm_num
theorem hc1477727 : (K28Cubic.c1 : ZMod 477727) ≠ 0 := by decide
theorem hpExp477727 : ¬ 477727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477731 : Nat.Prime 477731 := by norm_num
theorem hc1477731 : (K28Cubic.c1 : ZMod 477731) ≠ 0 := by decide
theorem hpExp477731 : ¬ 477731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477769 : Nat.Prime 477769 := by norm_num
theorem hc1477769 : (K28Cubic.c1 : ZMod 477769) ≠ 0 := by decide
theorem hpExp477769 : ¬ 477769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477809 : Nat.Prime 477809 := by norm_num
theorem hc1477809 : (K28Cubic.c1 : ZMod 477809) ≠ 0 := by decide
theorem hpExp477809 : ¬ 477809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477821 : Nat.Prime 477821 := by norm_num
theorem hc1477821 : (K28Cubic.c1 : ZMod 477821) ≠ 0 := by decide
theorem hpExp477821 : ¬ 477821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477823 : Nat.Prime 477823 := by norm_num
theorem hc1477823 : (K28Cubic.c1 : ZMod 477823) ≠ 0 := by decide
theorem hpExp477823 : ¬ 477823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477839 : Nat.Prime 477839 := by norm_num
theorem hc1477839 : (K28Cubic.c1 : ZMod 477839) ≠ 0 := by decide
theorem hpExp477839 : ¬ 477839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477857 : Nat.Prime 477857 := by norm_num
theorem hc1477857 : (K28Cubic.c1 : ZMod 477857) ≠ 0 := by decide
theorem hpExp477857 : ¬ 477857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477899 : Nat.Prime 477899 := by norm_num
theorem hc1477899 : (K28Cubic.c1 : ZMod 477899) ≠ 0 := by decide
theorem hpExp477899 : ¬ 477899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477913 : Nat.Prime 477913 := by norm_num
theorem hc1477913 : (K28Cubic.c1 : ZMod 477913) ≠ 0 := by decide
theorem hpExp477913 : ¬ 477913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477941 : Nat.Prime 477941 := by norm_num
theorem hc1477941 : (K28Cubic.c1 : ZMod 477941) ≠ 0 := by decide
theorem hpExp477941 : ¬ 477941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477973 : Nat.Prime 477973 := by norm_num
theorem hc1477973 : (K28Cubic.c1 : ZMod 477973) ≠ 0 := by decide
theorem hpExp477973 : ¬ 477973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp477977 : Nat.Prime 477977 := by norm_num
theorem hc1477977 : (K28Cubic.c1 : ZMod 477977) ≠ 0 := by decide
theorem hpExp477977 : ¬ 477977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 477977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478063 : Nat.Prime 478063 := by norm_num
theorem hc1478063 : (K28Cubic.c1 : ZMod 478063) ≠ 0 := by decide
theorem hpExp478063 : ¬ 478063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478067 : Nat.Prime 478067 := by norm_num
theorem hc1478067 : (K28Cubic.c1 : ZMod 478067) ≠ 0 := by decide
theorem hpExp478067 : ¬ 478067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478087 : Nat.Prime 478087 := by norm_num
theorem hc1478087 : (K28Cubic.c1 : ZMod 478087) ≠ 0 := by decide
theorem hpExp478087 : ¬ 478087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478099 : Nat.Prime 478099 := by norm_num
theorem hc1478099 : (K28Cubic.c1 : ZMod 478099) ≠ 0 := by decide
theorem hpExp478099 : ¬ 478099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478111 : Nat.Prime 478111 := by norm_num
theorem hc1478111 : (K28Cubic.c1 : ZMod 478111) ≠ 0 := by decide
theorem hpExp478111 : ¬ 478111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478139 : Nat.Prime 478139 := by norm_num
theorem hc1478139 : (K28Cubic.c1 : ZMod 478139) ≠ 0 := by decide
theorem hpExp478139 : ¬ 478139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478157 : Nat.Prime 478157 := by norm_num
theorem hc1478157 : (K28Cubic.c1 : ZMod 478157) ≠ 0 := by decide
theorem hpExp478157 : ¬ 478157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478169 : Nat.Prime 478169 := by norm_num
theorem hc1478169 : (K28Cubic.c1 : ZMod 478169) ≠ 0 := by decide
theorem hpExp478169 : ¬ 478169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478171 : Nat.Prime 478171 := by norm_num
theorem hc1478171 : (K28Cubic.c1 : ZMod 478171) ≠ 0 := by decide
theorem hpExp478171 : ¬ 478171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478189 : Nat.Prime 478189 := by norm_num
theorem hc1478189 : (K28Cubic.c1 : ZMod 478189) ≠ 0 := by decide
theorem hpExp478189 : ¬ 478189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478207 : Nat.Prime 478207 := by norm_num
theorem hc1478207 : (K28Cubic.c1 : ZMod 478207) ≠ 0 := by decide
theorem hpExp478207 : ¬ 478207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478213 : Nat.Prime 478213 := by norm_num
theorem hc1478213 : (K28Cubic.c1 : ZMod 478213) ≠ 0 := by decide
theorem hpExp478213 : ¬ 478213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478241 : Nat.Prime 478241 := by norm_num
theorem hc1478241 : (K28Cubic.c1 : ZMod 478241) ≠ 0 := by decide
theorem hpExp478241 : ¬ 478241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478243 : Nat.Prime 478243 := by norm_num
theorem hc1478243 : (K28Cubic.c1 : ZMod 478243) ≠ 0 := by decide
theorem hpExp478243 : ¬ 478243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478271 : Nat.Prime 478271 := by norm_num
theorem hc1478271 : (K28Cubic.c1 : ZMod 478271) ≠ 0 := by decide
theorem hpExp478271 : ¬ 478271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478321 : Nat.Prime 478321 := by norm_num
theorem hc1478321 : (K28Cubic.c1 : ZMod 478321) ≠ 0 := by decide
theorem hpExp478321 : ¬ 478321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478351 : Nat.Prime 478351 := by norm_num
theorem hc1478351 : (K28Cubic.c1 : ZMod 478351) ≠ 0 := by decide
theorem hpExp478351 : ¬ 478351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478391 : Nat.Prime 478391 := by norm_num
theorem hc1478391 : (K28Cubic.c1 : ZMod 478391) ≠ 0 := by decide
theorem hpExp478391 : ¬ 478391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478399 : Nat.Prime 478399 := by norm_num
theorem hc1478399 : (K28Cubic.c1 : ZMod 478399) ≠ 0 := by decide
theorem hpExp478399 : ¬ 478399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478403 : Nat.Prime 478403 := by norm_num
theorem hc1478403 : (K28Cubic.c1 : ZMod 478403) ≠ 0 := by decide
theorem hpExp478403 : ¬ 478403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478427 : Nat.Prime 478427 := by norm_num
theorem hc1478427 : (K28Cubic.c1 : ZMod 478427) ≠ 0 := by decide
theorem hpExp478427 : ¬ 478427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478441 : Nat.Prime 478441 := by norm_num
theorem hc1478441 : (K28Cubic.c1 : ZMod 478441) ≠ 0 := by decide
theorem hpExp478441 : ¬ 478441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478451 : Nat.Prime 478451 := by norm_num
theorem hc1478451 : (K28Cubic.c1 : ZMod 478451) ≠ 0 := by decide
theorem hpExp478451 : ¬ 478451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478459 : Nat.Prime 478459 := by norm_num
theorem hc1478459 : (K28Cubic.c1 : ZMod 478459) ≠ 0 := by decide
theorem hpExp478459 : ¬ 478459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478481 : Nat.Prime 478481 := by norm_num
theorem hc1478481 : (K28Cubic.c1 : ZMod 478481) ≠ 0 := by decide
theorem hpExp478481 : ¬ 478481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478571 : Nat.Prime 478571 := by norm_num
theorem hc1478571 : (K28Cubic.c1 : ZMod 478571) ≠ 0 := by decide
theorem hpExp478571 : ¬ 478571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478573 : Nat.Prime 478573 := by norm_num
theorem hc1478573 : (K28Cubic.c1 : ZMod 478573) ≠ 0 := by decide
theorem hpExp478573 : ¬ 478573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478603 : Nat.Prime 478603 := by norm_num
theorem hc1478603 : (K28Cubic.c1 : ZMod 478603) ≠ 0 := by decide
theorem hpExp478603 : ¬ 478603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478627 : Nat.Prime 478627 := by norm_num
theorem hc1478627 : (K28Cubic.c1 : ZMod 478627) ≠ 0 := by decide
theorem hpExp478627 : ¬ 478627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478651 : Nat.Prime 478651 := by norm_num
theorem hc1478651 : (K28Cubic.c1 : ZMod 478651) ≠ 0 := by decide
theorem hpExp478651 : ¬ 478651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478697 : Nat.Prime 478697 := by norm_num
theorem hc1478697 : (K28Cubic.c1 : ZMod 478697) ≠ 0 := by decide
theorem hpExp478697 : ¬ 478697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478711 : Nat.Prime 478711 := by norm_num
theorem hc1478711 : (K28Cubic.c1 : ZMod 478711) ≠ 0 := by decide
theorem hpExp478711 : ¬ 478711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478727 : Nat.Prime 478727 := by norm_num
theorem hc1478727 : (K28Cubic.c1 : ZMod 478727) ≠ 0 := by decide
theorem hpExp478727 : ¬ 478727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478729 : Nat.Prime 478729 := by norm_num
theorem hc1478729 : (K28Cubic.c1 : ZMod 478729) ≠ 0 := by decide
theorem hpExp478729 : ¬ 478729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478741 : Nat.Prime 478741 := by norm_num
theorem hc1478741 : (K28Cubic.c1 : ZMod 478741) ≠ 0 := by decide
theorem hpExp478741 : ¬ 478741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478747 : Nat.Prime 478747 := by norm_num
theorem hc1478747 : (K28Cubic.c1 : ZMod 478747) ≠ 0 := by decide
theorem hpExp478747 : ¬ 478747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478831 : Nat.Prime 478831 := by norm_num
theorem hc1478831 : (K28Cubic.c1 : ZMod 478831) ≠ 0 := by decide
theorem hpExp478831 : ¬ 478831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478843 : Nat.Prime 478843 := by norm_num
theorem hc1478843 : (K28Cubic.c1 : ZMod 478843) ≠ 0 := by decide
theorem hpExp478843 : ¬ 478843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478853 : Nat.Prime 478853 := by norm_num
theorem hc1478853 : (K28Cubic.c1 : ZMod 478853) ≠ 0 := by decide
theorem hpExp478853 : ¬ 478853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478861 : Nat.Prime 478861 := by norm_num
theorem hc1478861 : (K28Cubic.c1 : ZMod 478861) ≠ 0 := by decide
theorem hpExp478861 : ¬ 478861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478871 : Nat.Prime 478871 := by norm_num
theorem hc1478871 : (K28Cubic.c1 : ZMod 478871) ≠ 0 := by decide
theorem hpExp478871 : ¬ 478871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478879 : Nat.Prime 478879 := by norm_num
theorem hc1478879 : (K28Cubic.c1 : ZMod 478879) ≠ 0 := by decide
theorem hpExp478879 : ¬ 478879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478897 : Nat.Prime 478897 := by norm_num
theorem hc1478897 : (K28Cubic.c1 : ZMod 478897) ≠ 0 := by decide
theorem hpExp478897 : ¬ 478897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478901 : Nat.Prime 478901 := by norm_num
theorem hc1478901 : (K28Cubic.c1 : ZMod 478901) ≠ 0 := by decide
theorem hpExp478901 : ¬ 478901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478913 : Nat.Prime 478913 := by norm_num
theorem hc1478913 : (K28Cubic.c1 : ZMod 478913) ≠ 0 := by decide
theorem hpExp478913 : ¬ 478913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478927 : Nat.Prime 478927 := by norm_num
theorem hc1478927 : (K28Cubic.c1 : ZMod 478927) ≠ 0 := by decide
theorem hpExp478927 : ¬ 478927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478931 : Nat.Prime 478931 := by norm_num
theorem hc1478931 : (K28Cubic.c1 : ZMod 478931) ≠ 0 := by decide
theorem hpExp478931 : ¬ 478931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478937 : Nat.Prime 478937 := by norm_num
theorem hc1478937 : (K28Cubic.c1 : ZMod 478937) ≠ 0 := by decide
theorem hpExp478937 : ¬ 478937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478943 : Nat.Prime 478943 := by norm_num
theorem hc1478943 : (K28Cubic.c1 : ZMod 478943) ≠ 0 := by decide
theorem hpExp478943 : ¬ 478943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478963 : Nat.Prime 478963 := by norm_num
theorem hc1478963 : (K28Cubic.c1 : ZMod 478963) ≠ 0 := by decide
theorem hpExp478963 : ¬ 478963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478967 : Nat.Prime 478967 := by norm_num
theorem hc1478967 : (K28Cubic.c1 : ZMod 478967) ≠ 0 := by decide
theorem hpExp478967 : ¬ 478967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478991 : Nat.Prime 478991 := by norm_num
theorem hc1478991 : (K28Cubic.c1 : ZMod 478991) ≠ 0 := by decide
theorem hpExp478991 : ¬ 478991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp478999 : Nat.Prime 478999 := by norm_num
theorem hc1478999 : (K28Cubic.c1 : ZMod 478999) ≠ 0 := by decide
theorem hpExp478999 : ¬ 478999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 478999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479023 : Nat.Prime 479023 := by norm_num
theorem hc1479023 : (K28Cubic.c1 : ZMod 479023) ≠ 0 := by decide
theorem hpExp479023 : ¬ 479023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479027 : Nat.Prime 479027 := by norm_num
theorem hc1479027 : (K28Cubic.c1 : ZMod 479027) ≠ 0 := by decide
theorem hpExp479027 : ¬ 479027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479041 : Nat.Prime 479041 := by norm_num
theorem hc1479041 : (K28Cubic.c1 : ZMod 479041) ≠ 0 := by decide
theorem hpExp479041 : ¬ 479041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479081 : Nat.Prime 479081 := by norm_num
theorem hc1479081 : (K28Cubic.c1 : ZMod 479081) ≠ 0 := by decide
theorem hpExp479081 : ¬ 479081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479131 : Nat.Prime 479131 := by norm_num
theorem hc1479131 : (K28Cubic.c1 : ZMod 479131) ≠ 0 := by decide
theorem hpExp479131 : ¬ 479131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479137 : Nat.Prime 479137 := by norm_num
theorem hc1479137 : (K28Cubic.c1 : ZMod 479137) ≠ 0 := by decide
theorem hpExp479137 : ¬ 479137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479189 : Nat.Prime 479189 := by norm_num
theorem hc1479189 : (K28Cubic.c1 : ZMod 479189) ≠ 0 := by decide
theorem hpExp479189 : ¬ 479189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479191 : Nat.Prime 479191 := by norm_num
theorem hc1479191 : (K28Cubic.c1 : ZMod 479191) ≠ 0 := by decide
theorem hpExp479191 : ¬ 479191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479201 : Nat.Prime 479201 := by norm_num
theorem hc1479201 : (K28Cubic.c1 : ZMod 479201) ≠ 0 := by decide
theorem hpExp479201 : ¬ 479201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479209 : Nat.Prime 479209 := by norm_num
theorem hc1479209 : (K28Cubic.c1 : ZMod 479209) ≠ 0 := by decide
theorem hpExp479209 : ¬ 479209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479221 : Nat.Prime 479221 := by norm_num
theorem hc1479221 : (K28Cubic.c1 : ZMod 479221) ≠ 0 := by decide
theorem hpExp479221 : ¬ 479221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479267 : Nat.Prime 479267 := by norm_num
theorem hc1479267 : (K28Cubic.c1 : ZMod 479267) ≠ 0 := by decide
theorem hpExp479267 : ¬ 479267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479287 : Nat.Prime 479287 := by norm_num
theorem hc1479287 : (K28Cubic.c1 : ZMod 479287) ≠ 0 := by decide
theorem hpExp479287 : ¬ 479287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479299 : Nat.Prime 479299 := by norm_num
theorem hc1479299 : (K28Cubic.c1 : ZMod 479299) ≠ 0 := by decide
theorem hpExp479299 : ¬ 479299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479309 : Nat.Prime 479309 := by norm_num
theorem hc1479309 : (K28Cubic.c1 : ZMod 479309) ≠ 0 := by decide
theorem hpExp479309 : ¬ 479309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479317 : Nat.Prime 479317 := by norm_num
theorem hc1479317 : (K28Cubic.c1 : ZMod 479317) ≠ 0 := by decide
theorem hpExp479317 : ¬ 479317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479371 : Nat.Prime 479371 := by norm_num
theorem hc1479371 : (K28Cubic.c1 : ZMod 479371) ≠ 0 := by decide
theorem hpExp479371 : ¬ 479371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479377 : Nat.Prime 479377 := by norm_num
theorem hc1479377 : (K28Cubic.c1 : ZMod 479377) ≠ 0 := by decide
theorem hpExp479377 : ¬ 479377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479387 : Nat.Prime 479387 := by norm_num
theorem hc1479387 : (K28Cubic.c1 : ZMod 479387) ≠ 0 := by decide
theorem hpExp479387 : ¬ 479387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479419 : Nat.Prime 479419 := by norm_num
theorem hc1479419 : (K28Cubic.c1 : ZMod 479419) ≠ 0 := by decide
theorem hpExp479419 : ¬ 479419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479431 : Nat.Prime 479431 := by norm_num
theorem hc1479431 : (K28Cubic.c1 : ZMod 479431) ≠ 0 := by decide
theorem hpExp479431 : ¬ 479431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479441 : Nat.Prime 479441 := by norm_num
theorem hc1479441 : (K28Cubic.c1 : ZMod 479441) ≠ 0 := by decide
theorem hpExp479441 : ¬ 479441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479461 : Nat.Prime 479461 := by norm_num
theorem hc1479461 : (K28Cubic.c1 : ZMod 479461) ≠ 0 := by decide
theorem hpExp479461 : ¬ 479461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479473 : Nat.Prime 479473 := by norm_num
theorem hc1479473 : (K28Cubic.c1 : ZMod 479473) ≠ 0 := by decide
theorem hpExp479473 : ¬ 479473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479489 : Nat.Prime 479489 := by norm_num
theorem hc1479489 : (K28Cubic.c1 : ZMod 479489) ≠ 0 := by decide
theorem hpExp479489 : ¬ 479489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479497 : Nat.Prime 479497 := by norm_num
theorem hc1479497 : (K28Cubic.c1 : ZMod 479497) ≠ 0 := by decide
theorem hpExp479497 : ¬ 479497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479509 : Nat.Prime 479509 := by norm_num
theorem hc1479509 : (K28Cubic.c1 : ZMod 479509) ≠ 0 := by decide
theorem hpExp479509 : ¬ 479509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479513 : Nat.Prime 479513 := by norm_num
theorem hc1479513 : (K28Cubic.c1 : ZMod 479513) ≠ 0 := by decide
theorem hpExp479513 : ¬ 479513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479543 : Nat.Prime 479543 := by norm_num
theorem hc1479543 : (K28Cubic.c1 : ZMod 479543) ≠ 0 := by decide
theorem hpExp479543 : ¬ 479543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479561 : Nat.Prime 479561 := by norm_num
theorem hc1479561 : (K28Cubic.c1 : ZMod 479561) ≠ 0 := by decide
theorem hpExp479561 : ¬ 479561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479569 : Nat.Prime 479569 := by norm_num
theorem hc1479569 : (K28Cubic.c1 : ZMod 479569) ≠ 0 := by decide
theorem hpExp479569 : ¬ 479569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479581 : Nat.Prime 479581 := by norm_num
theorem hc1479581 : (K28Cubic.c1 : ZMod 479581) ≠ 0 := by decide
theorem hpExp479581 : ¬ 479581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479599 : Nat.Prime 479599 := by norm_num
theorem hc1479599 : (K28Cubic.c1 : ZMod 479599) ≠ 0 := by decide
theorem hpExp479599 : ¬ 479599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479629 : Nat.Prime 479629 := by norm_num
theorem hc1479629 : (K28Cubic.c1 : ZMod 479629) ≠ 0 := by decide
theorem hpExp479629 : ¬ 479629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479639 : Nat.Prime 479639 := by norm_num
theorem hc1479639 : (K28Cubic.c1 : ZMod 479639) ≠ 0 := by decide
theorem hpExp479639 : ¬ 479639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479701 : Nat.Prime 479701 := by norm_num
theorem hc1479701 : (K28Cubic.c1 : ZMod 479701) ≠ 0 := by decide
theorem hpExp479701 : ¬ 479701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479749 : Nat.Prime 479749 := by norm_num
theorem hc1479749 : (K28Cubic.c1 : ZMod 479749) ≠ 0 := by decide
theorem hpExp479749 : ¬ 479749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479761 : Nat.Prime 479761 := by norm_num
theorem hc1479761 : (K28Cubic.c1 : ZMod 479761) ≠ 0 := by decide
theorem hpExp479761 : ¬ 479761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479771 : Nat.Prime 479771 := by norm_num
theorem hc1479771 : (K28Cubic.c1 : ZMod 479771) ≠ 0 := by decide
theorem hpExp479771 : ¬ 479771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479783 : Nat.Prime 479783 := by norm_num
theorem hc1479783 : (K28Cubic.c1 : ZMod 479783) ≠ 0 := by decide
theorem hpExp479783 : ¬ 479783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479797 : Nat.Prime 479797 := by norm_num
theorem hc1479797 : (K28Cubic.c1 : ZMod 479797) ≠ 0 := by decide
theorem hpExp479797 : ¬ 479797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479813 : Nat.Prime 479813 := by norm_num
theorem hc1479813 : (K28Cubic.c1 : ZMod 479813) ≠ 0 := by decide
theorem hpExp479813 : ¬ 479813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479821 : Nat.Prime 479821 := by norm_num
theorem hc1479821 : (K28Cubic.c1 : ZMod 479821) ≠ 0 := by decide
theorem hpExp479821 : ¬ 479821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479833 : Nat.Prime 479833 := by norm_num
theorem hc1479833 : (K28Cubic.c1 : ZMod 479833) ≠ 0 := by decide
theorem hpExp479833 : ¬ 479833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479879 : Nat.Prime 479879 := by norm_num
theorem hc1479879 : (K28Cubic.c1 : ZMod 479879) ≠ 0 := by decide
theorem hpExp479879 : ¬ 479879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479881 : Nat.Prime 479881 := by norm_num
theorem hc1479881 : (K28Cubic.c1 : ZMod 479881) ≠ 0 := by decide
theorem hpExp479881 : ¬ 479881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479891 : Nat.Prime 479891 := by norm_num
theorem hc1479891 : (K28Cubic.c1 : ZMod 479891) ≠ 0 := by decide
theorem hpExp479891 : ¬ 479891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479903 : Nat.Prime 479903 := by norm_num
theorem hc1479903 : (K28Cubic.c1 : ZMod 479903) ≠ 0 := by decide
theorem hpExp479903 : ¬ 479903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479909 : Nat.Prime 479909 := by norm_num
theorem hc1479909 : (K28Cubic.c1 : ZMod 479909) ≠ 0 := by decide
theorem hpExp479909 : ¬ 479909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479951 : Nat.Prime 479951 := by norm_num
theorem hc1479951 : (K28Cubic.c1 : ZMod 479951) ≠ 0 := by decide
theorem hpExp479951 : ¬ 479951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp479953 : Nat.Prime 479953 := by norm_num
theorem hc1479953 : (K28Cubic.c1 : ZMod 479953) ≠ 0 := by decide
theorem hpExp479953 : ¬ 479953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 479953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480013 : Nat.Prime 480013 := by norm_num
theorem hc1480013 : (K28Cubic.c1 : ZMod 480013) ≠ 0 := by decide
theorem hpExp480013 : ¬ 480013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480017 : Nat.Prime 480017 := by norm_num
theorem hc1480017 : (K28Cubic.c1 : ZMod 480017) ≠ 0 := by decide
theorem hpExp480017 : ¬ 480017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480043 : Nat.Prime 480043 := by norm_num
theorem hc1480043 : (K28Cubic.c1 : ZMod 480043) ≠ 0 := by decide
theorem hpExp480043 : ¬ 480043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480047 : Nat.Prime 480047 := by norm_num
theorem hc1480047 : (K28Cubic.c1 : ZMod 480047) ≠ 0 := by decide
theorem hpExp480047 : ¬ 480047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480059 : Nat.Prime 480059 := by norm_num
theorem hc1480059 : (K28Cubic.c1 : ZMod 480059) ≠ 0 := by decide
theorem hpExp480059 : ¬ 480059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480101 : Nat.Prime 480101 := by norm_num
theorem hc1480101 : (K28Cubic.c1 : ZMod 480101) ≠ 0 := by decide
theorem hpExp480101 : ¬ 480101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480113 : Nat.Prime 480113 := by norm_num
theorem hc1480113 : (K28Cubic.c1 : ZMod 480113) ≠ 0 := by decide
theorem hpExp480113 : ¬ 480113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480133 : Nat.Prime 480133 := by norm_num
theorem hc1480133 : (K28Cubic.c1 : ZMod 480133) ≠ 0 := by decide
theorem hpExp480133 : ¬ 480133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480157 : Nat.Prime 480157 := by norm_num
theorem hc1480157 : (K28Cubic.c1 : ZMod 480157) ≠ 0 := by decide
theorem hpExp480157 : ¬ 480157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480167 : Nat.Prime 480167 := by norm_num
theorem hc1480167 : (K28Cubic.c1 : ZMod 480167) ≠ 0 := by decide
theorem hpExp480167 : ¬ 480167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp480169 : Nat.Prime 480169 := by norm_num
theorem hc1480169 : (K28Cubic.c1 : ZMod 480169) ≠ 0 := by decide
theorem hpExp480169 : ¬ 480169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 480169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block39680

/-- Raw-root certificates 39680 through 39935; original columns are stored explicitly. -/
def cert39680 : Fin 256 → RootCert := ![
  { original := ⟨39697, by norm_num⟩, p := 476737, hp := Block39680.hp476737, r := 163284, t := 74205, hrt := by decide, hc1 := Block39680.hc1476737, hpExp := Block39680.hpExp476737, ht := by decide },
  { original := ⟨39698, by norm_num⟩, p := 476737, hp := Block39680.hp476737, r := 212481, t := 388602, hrt := by decide, hc1 := Block39680.hc1476737, hpExp := Block39680.hpExp476737, ht := by decide },
  { original := ⟨39699, by norm_num⟩, p := 476737, hp := Block39680.hp476737, r := 388893, t := 13930, hrt := by decide, hc1 := Block39680.hc1476737, hpExp := Block39680.hpExp476737, ht := by decide },
  { original := ⟨39700, by norm_num⟩, p := 476753, hp := Block39680.hp476753, r := 175415, t := 274480, hrt := by decide, hc1 := Block39680.hc1476753, hpExp := Block39680.hpExp476753, ht := by decide },
  { original := ⟨39701, by norm_num⟩, p := 476753, hp := Block39680.hp476753, r := 242157, t := 190854, hrt := by decide, hc1 := Block39680.hc1476753, hpExp := Block39680.hpExp476753, ht := by decide },
  { original := ⟨39702, by norm_num⟩, p := 476753, hp := Block39680.hp476753, r := 255689, t := 11419, hrt := by decide, hc1 := Block39680.hc1476753, hpExp := Block39680.hpExp476753, ht := by decide },
  { original := ⟨39703, by norm_num⟩, p := 476759, hp := Block39680.hp476759, r := 39916, t := 409598, hrt := by decide, hc1 := Block39680.hc1476759, hpExp := Block39680.hpExp476759, ht := by decide },
  { original := ⟨39704, by norm_num⟩, p := 476803, hp := Block39680.hp476803, r := 441101, t := 143625, hrt := by decide, hc1 := Block39680.hc1476803, hpExp := Block39680.hpExp476803, ht := by decide },
  { original := ⟨39705, by norm_num⟩, p := 476831, hp := Block39680.hp476831, r := 278895, t := 169347, hrt := by decide, hc1 := Block39680.hc1476831, hpExp := Block39680.hpExp476831, ht := by decide },
  { original := ⟨39706, by norm_num⟩, p := 476849, hp := Block39680.hp476849, r := 42856, t := 441133, hrt := by decide, hc1 := Block39680.hc1476849, hpExp := Block39680.hpExp476849, ht := by decide },
  { original := ⟨39707, by norm_num⟩, p := 476863, hp := Block39680.hp476863, r := 423957, t := 11250, hrt := by decide, hc1 := Block39680.hc1476863, hpExp := Block39680.hpExp476863, ht := by decide },
  { original := ⟨39708, by norm_num⟩, p := 476911, hp := Block39680.hp476911, r := 74217, t := 405927, hrt := by decide, hc1 := Block39680.hc1476911, hpExp := Block39680.hpExp476911, ht := by decide },
  { original := ⟨39709, by norm_num⟩, p := 476911, hp := Block39680.hp476911, r := 227228, t := 452389, hrt := by decide, hc1 := Block39680.hc1476911, hpExp := Block39680.hpExp476911, ht := by decide },
  { original := ⟨39710, by norm_num⟩, p := 476911, hp := Block39680.hp476911, r := 291561, t := 95506, hrt := by decide, hc1 := Block39680.hc1476911, hpExp := Block39680.hpExp476911, ht := by decide },
  { original := ⟨39711, by norm_num⟩, p := 476921, hp := Block39680.hp476921, r := 308914, t := 256821, hrt := by decide, hc1 := Block39680.hc1476921, hpExp := Block39680.hpExp476921, ht := by decide },
  { original := ⟨39712, by norm_num⟩, p := 476929, hp := Block39680.hp476929, r := 372316, t := 362952, hrt := by decide, hc1 := Block39680.hc1476929, hpExp := Block39680.hpExp476929, ht := by decide },
  { original := ⟨39713, by norm_num⟩, p := 476977, hp := Block39680.hp476977, r := 181184, t := 16055, hrt := by decide, hc1 := Block39680.hc1476977, hpExp := Block39680.hpExp476977, ht := by decide },
  { original := ⟨39714, by norm_num⟩, p := 476981, hp := Block39680.hp476981, r := 279305, t := 269471, hrt := by decide, hc1 := Block39680.hc1476981, hpExp := Block39680.hpExp476981, ht := by decide },
  { original := ⟨39715, by norm_num⟩, p := 477013, hp := Block39680.hp477013, r := 109877, t := 144029, hrt := by decide, hc1 := Block39680.hc1477013, hpExp := Block39680.hpExp477013, ht := by decide },
  { original := ⟨39716, by norm_num⟩, p := 477031, hp := Block39680.hp477031, r := 422491, t := 331116, hrt := by decide, hc1 := Block39680.hc1477031, hpExp := Block39680.hpExp477031, ht := by decide },
  { original := ⟨39717, by norm_num⟩, p := 477047, hp := Block39680.hp477047, r := 265719, t := 131770, hrt := by decide, hc1 := Block39680.hc1477047, hpExp := Block39680.hpExp477047, ht := by decide },
  { original := ⟨39718, by norm_num⟩, p := 477149, hp := Block39680.hp477149, r := 2968, t := 431316, hrt := by decide, hc1 := Block39680.hc1477149, hpExp := Block39680.hpExp477149, ht := by decide },
  { original := ⟨39719, by norm_num⟩, p := 477149, hp := Block39680.hp477149, r := 102250, t := 166623, hrt := by decide, hc1 := Block39680.hc1477149, hpExp := Block39680.hpExp477149, ht := by decide },
  { original := ⟨39720, by norm_num⟩, p := 477149, hp := Block39680.hp477149, r := 370351, t := 356359, hrt := by decide, hc1 := Block39680.hc1477149, hpExp := Block39680.hpExp477149, ht := by decide },
  { original := ⟨39721, by norm_num⟩, p := 477163, hp := Block39680.hp477163, r := 137581, t := 57000, hrt := by decide, hc1 := Block39680.hc1477163, hpExp := Block39680.hpExp477163, ht := by decide },
  { original := ⟨39722, by norm_num⟩, p := 477209, hp := Block39680.hp477209, r := 220484, t := 437510, hrt := by decide, hc1 := Block39680.hc1477209, hpExp := Block39680.hpExp477209, ht := by decide },
  { original := ⟨39723, by norm_num⟩, p := 477229, hp := Block39680.hp477229, r := 237699, t := 83107, hrt := by decide, hc1 := Block39680.hc1477229, hpExp := Block39680.hpExp477229, ht := by decide },
  { original := ⟨39724, by norm_num⟩, p := 477259, hp := Block39680.hp477259, r := 201061, t := 5835, hrt := by decide, hc1 := Block39680.hc1477259, hpExp := Block39680.hpExp477259, ht := by decide },
  { original := ⟨39725, by norm_num⟩, p := 477277, hp := Block39680.hp477277, r := 235830, t := 10349, hrt := by decide, hc1 := Block39680.hc1477277, hpExp := Block39680.hpExp477277, ht := by decide },
  { original := ⟨39726, by norm_num⟩, p := 477293, hp := Block39680.hp477293, r := 250999, t := 112789, hrt := by decide, hc1 := Block39680.hc1477293, hpExp := Block39680.hpExp477293, ht := by decide },
  { original := ⟨39727, by norm_num⟩, p := 477313, hp := Block39680.hp477313, r := 460359, t := 400436, hrt := by decide, hc1 := Block39680.hc1477313, hpExp := Block39680.hpExp477313, ht := by decide },
  { original := ⟨39728, by norm_num⟩, p := 477329, hp := Block39680.hp477329, r := 239459, t := 93259, hrt := by decide, hc1 := Block39680.hc1477329, hpExp := Block39680.hpExp477329, ht := by decide },
  { original := ⟨39729, by norm_num⟩, p := 477329, hp := Block39680.hp477329, r := 296781, t := 339451, hrt := by decide, hc1 := Block39680.hc1477329, hpExp := Block39680.hpExp477329, ht := by decide },
  { original := ⟨39730, by norm_num⟩, p := 477329, hp := Block39680.hp477329, r := 338943, t := 44619, hrt := by decide, hc1 := Block39680.hc1477329, hpExp := Block39680.hpExp477329, ht := by decide },
  { original := ⟨39731, by norm_num⟩, p := 477341, hp := Block39680.hp477341, r := 364282, t := 349678, hrt := by decide, hc1 := Block39680.hc1477341, hpExp := Block39680.hpExp477341, ht := by decide },
  { original := ⟨39732, by norm_num⟩, p := 477359, hp := Block39680.hp477359, r := 16233, t := 69156, hrt := by decide, hc1 := Block39680.hc1477359, hpExp := Block39680.hpExp477359, ht := by decide },
  { original := ⟨39733, by norm_num⟩, p := 477359, hp := Block39680.hp477359, r := 350152, t := 180260, hrt := by decide, hc1 := Block39680.hc1477359, hpExp := Block39680.hpExp477359, ht := by decide },
  { original := ⟨39734, by norm_num⟩, p := 477359, hp := Block39680.hp477359, r := 416249, t := 227943, hrt := by decide, hc1 := Block39680.hc1477359, hpExp := Block39680.hpExp477359, ht := by decide },
  { original := ⟨39735, by norm_num⟩, p := 477409, hp := Block39680.hp477409, r := 56059, t := 19838, hrt := by decide, hc1 := Block39680.hc1477409, hpExp := Block39680.hpExp477409, ht := by decide },
  { original := ⟨39736, by norm_num⟩, p := 477409, hp := Block39680.hp477409, r := 263687, t := 290081, hrt := by decide, hc1 := Block39680.hc1477409, hpExp := Block39680.hpExp477409, ht := by decide },
  { original := ⟨39737, by norm_num⟩, p := 477409, hp := Block39680.hp477409, r := 346601, t := 167490, hrt := by decide, hc1 := Block39680.hc1477409, hpExp := Block39680.hpExp477409, ht := by decide },
  { original := ⟨39738, by norm_num⟩, p := 477439, hp := Block39680.hp477439, r := 144670, t := 286937, hrt := by decide, hc1 := Block39680.hc1477439, hpExp := Block39680.hpExp477439, ht := by decide },
  { original := ⟨39739, by norm_num⟩, p := 477469, hp := Block39680.hp477469, r := 421377, t := 462916, hrt := by decide, hc1 := Block39680.hc1477469, hpExp := Block39680.hpExp477469, ht := by decide },
  { original := ⟨39740, by norm_num⟩, p := 477497, hp := Block39680.hp477497, r := 322059, t := 425724, hrt := by decide, hc1 := Block39680.hc1477497, hpExp := Block39680.hpExp477497, ht := by decide },
  { original := ⟨39741, by norm_num⟩, p := 477511, hp := Block39680.hp477511, r := 80681, t := 141928, hrt := by decide, hc1 := Block39680.hc1477511, hpExp := Block39680.hpExp477511, ht := by decide },
  { original := ⟨39742, by norm_num⟩, p := 477511, hp := Block39680.hp477511, r := 320015, t := 263510, hrt := by decide, hc1 := Block39680.hc1477511, hpExp := Block39680.hpExp477511, ht := by decide },
  { original := ⟨39743, by norm_num⟩, p := 477511, hp := Block39680.hp477511, r := 366499, t := 72073, hrt := by decide, hc1 := Block39680.hc1477511, hpExp := Block39680.hpExp477511, ht := by decide },
  { original := ⟨39744, by norm_num⟩, p := 477517, hp := Block39680.hp477517, r := 113680, t := 227770, hrt := by decide, hc1 := Block39680.hc1477517, hpExp := Block39680.hpExp477517, ht := by decide },
  { original := ⟨39745, by norm_num⟩, p := 477517, hp := Block39680.hp477517, r := 273985, t := 422793, hrt := by decide, hc1 := Block39680.hc1477517, hpExp := Block39680.hpExp477517, ht := by decide },
  { original := ⟨39746, by norm_num⟩, p := 477517, hp := Block39680.hp477517, r := 380764, t := 304471, hrt := by decide, hc1 := Block39680.hc1477517, hpExp := Block39680.hpExp477517, ht := by decide },
  { original := ⟨39747, by norm_num⟩, p := 477523, hp := Block39680.hp477523, r := 82500, t := 364777, hrt := by decide, hc1 := Block39680.hc1477523, hpExp := Block39680.hpExp477523, ht := by decide },
  { original := ⟨39748, by norm_num⟩, p := 477523, hp := Block39680.hp477523, r := 269104, t := 424913, hrt := by decide, hc1 := Block39680.hc1477523, hpExp := Block39680.hpExp477523, ht := by decide },
  { original := ⟨39749, by norm_num⟩, p := 477523, hp := Block39680.hp477523, r := 419276, t := 165356, hrt := by decide, hc1 := Block39680.hc1477523, hpExp := Block39680.hpExp477523, ht := by decide },
  { original := ⟨39750, by norm_num⟩, p := 477539, hp := Block39680.hp477539, r := 8502, t := 281168, hrt := by decide, hc1 := Block39680.hc1477539, hpExp := Block39680.hpExp477539, ht := by decide },
  { original := ⟨39751, by norm_num⟩, p := 477551, hp := Block39680.hp477551, r := 193638, t := 222502, hrt := by decide, hc1 := Block39680.hc1477551, hpExp := Block39680.hpExp477551, ht := by decide },
  { original := ⟨39752, by norm_num⟩, p := 477551, hp := Block39680.hp477551, r := 283859, t := 216122, hrt := by decide, hc1 := Block39680.hc1477551, hpExp := Block39680.hpExp477551, ht := by decide },
  { original := ⟨39753, by norm_num⟩, p := 477551, hp := Block39680.hp477551, r := 361064, t := 38927, hrt := by decide, hc1 := Block39680.hc1477551, hpExp := Block39680.hpExp477551, ht := by decide },
  { original := ⟨39754, by norm_num⟩, p := 477553, hp := Block39680.hp477553, r := 212132, t := 255903, hrt := by decide, hc1 := Block39680.hc1477553, hpExp := Block39680.hpExp477553, ht := by decide },
  { original := ⟨39755, by norm_num⟩, p := 477553, hp := Block39680.hp477553, r := 260460, t := 441043, hrt := by decide, hc1 := Block39680.hc1477553, hpExp := Block39680.hpExp477553, ht := by decide },
  { original := ⟨39756, by norm_num⟩, p := 477553, hp := Block39680.hp477553, r := 274493, t := 258160, hrt := by decide, hc1 := Block39680.hc1477553, hpExp := Block39680.hpExp477553, ht := by decide },
  { original := ⟨39757, by norm_num⟩, p := 477571, hp := Block39680.hp477571, r := 436628, t := 133207, hrt := by decide, hc1 := Block39680.hc1477571, hpExp := Block39680.hpExp477571, ht := by decide },
  { original := ⟨39758, by norm_num⟩, p := 477593, hp := Block39680.hp477593, r := 74075, t := 254908, hrt := by decide, hc1 := Block39680.hc1477593, hpExp := Block39680.hpExp477593, ht := by decide },
  { original := ⟨39759, by norm_num⟩, p := 477623, hp := Block39680.hp477623, r := 125916, t := 81107, hrt := by decide, hc1 := Block39680.hc1477623, hpExp := Block39680.hpExp477623, ht := by decide },
  { original := ⟨39760, by norm_num⟩, p := 477637, hp := Block39680.hp477637, r := 267134, t := 318221, hrt := by decide, hc1 := Block39680.hc1477637, hpExp := Block39680.hpExp477637, ht := by decide },
  { original := ⟨39761, by norm_num⟩, p := 477677, hp := Block39680.hp477677, r := 54801, t := 161481, hrt := by decide, hc1 := Block39680.hc1477677, hpExp := Block39680.hpExp477677, ht := by decide },
  { original := ⟨39762, by norm_num⟩, p := 477721, hp := Block39680.hp477721, r := 371472, t := 116268, hrt := by decide, hc1 := Block39680.hc1477721, hpExp := Block39680.hpExp477721, ht := by decide },
  { original := ⟨39763, by norm_num⟩, p := 477727, hp := Block39680.hp477727, r := 109831, t := 80884, hrt := by decide, hc1 := Block39680.hc1477727, hpExp := Block39680.hpExp477727, ht := by decide },
  { original := ⟨39764, by norm_num⟩, p := 477727, hp := Block39680.hp477727, r := 281037, t := 348099, hrt := by decide, hc1 := Block39680.hc1477727, hpExp := Block39680.hpExp477727, ht := by decide },
  { original := ⟨39765, by norm_num⟩, p := 477727, hp := Block39680.hp477727, r := 324254, t := 48744, hrt := by decide, hc1 := Block39680.hc1477727, hpExp := Block39680.hpExp477727, ht := by decide },
  { original := ⟨39766, by norm_num⟩, p := 477731, hp := Block39680.hp477731, r := 158216, t := 348494, hrt := by decide, hc1 := Block39680.hc1477731, hpExp := Block39680.hpExp477731, ht := by decide },
  { original := ⟨39767, by norm_num⟩, p := 477731, hp := Block39680.hp477731, r := 301117, t := 313977, hrt := by decide, hc1 := Block39680.hc1477731, hpExp := Block39680.hpExp477731, ht := by decide },
  { original := ⟨39768, by norm_num⟩, p := 477731, hp := Block39680.hp477731, r := 421521, t := 292991, hrt := by decide, hc1 := Block39680.hc1477731, hpExp := Block39680.hpExp477731, ht := by decide },
  { original := ⟨39769, by norm_num⟩, p := 477769, hp := Block39680.hp477769, r := 342758, t := 4109, hrt := by decide, hc1 := Block39680.hc1477769, hpExp := Block39680.hpExp477769, ht := by decide },
  { original := ⟨39770, by norm_num⟩, p := 477769, hp := Block39680.hp477769, r := 370966, t := 395782, hrt := by decide, hc1 := Block39680.hc1477769, hpExp := Block39680.hpExp477769, ht := by decide },
  { original := ⟨39771, by norm_num⟩, p := 477769, hp := Block39680.hp477769, r := 393082, t := 77878, hrt := by decide, hc1 := Block39680.hc1477769, hpExp := Block39680.hpExp477769, ht := by decide },
  { original := ⟨39772, by norm_num⟩, p := 477809, hp := Block39680.hp477809, r := 165720, t := 122406, hrt := by decide, hc1 := Block39680.hc1477809, hpExp := Block39680.hpExp477809, ht := by decide },
  { original := ⟨39773, by norm_num⟩, p := 477821, hp := Block39680.hp477821, r := 129466, t := 361105, hrt := by decide, hc1 := Block39680.hc1477821, hpExp := Block39680.hpExp477821, ht := by decide },
  { original := ⟨39774, by norm_num⟩, p := 477823, hp := Block39680.hp477823, r := 402213, t := 156749, hrt := by decide, hc1 := Block39680.hc1477823, hpExp := Block39680.hpExp477823, ht := by decide },
  { original := ⟨39775, by norm_num⟩, p := 477839, hp := Block39680.hp477839, r := 342175, t := 60605, hrt := by decide, hc1 := Block39680.hc1477839, hpExp := Block39680.hpExp477839, ht := by decide },
  { original := ⟨39776, by norm_num⟩, p := 477857, hp := Block39680.hp477857, r := 147162, t := 76023, hrt := by decide, hc1 := Block39680.hc1477857, hpExp := Block39680.hpExp477857, ht := by decide },
  { original := ⟨39777, by norm_num⟩, p := 477899, hp := Block39680.hp477899, r := 402647, t := 87470, hrt := by decide, hc1 := Block39680.hc1477899, hpExp := Block39680.hpExp477899, ht := by decide },
  { original := ⟨39778, by norm_num⟩, p := 477913, hp := Block39680.hp477913, r := 9978, t := 385494, hrt := by decide, hc1 := Block39680.hc1477913, hpExp := Block39680.hpExp477913, ht := by decide },
  { original := ⟨39779, by norm_num⟩, p := 477941, hp := Block39680.hp477941, r := 327573, t := 241915, hrt := by decide, hc1 := Block39680.hc1477941, hpExp := Block39680.hpExp477941, ht := by decide },
  { original := ⟨39780, by norm_num⟩, p := 477941, hp := Block39680.hp477941, r := 357054, t := 90565, hrt := by decide, hc1 := Block39680.hc1477941, hpExp := Block39680.hpExp477941, ht := by decide },
  { original := ⟨39781, by norm_num⟩, p := 477941, hp := Block39680.hp477941, r := 459210, t := 145461, hrt := by decide, hc1 := Block39680.hc1477941, hpExp := Block39680.hpExp477941, ht := by decide },
  { original := ⟨39782, by norm_num⟩, p := 477973, hp := Block39680.hp477973, r := 199129, t := 378989, hrt := by decide, hc1 := Block39680.hc1477973, hpExp := Block39680.hpExp477973, ht := by decide },
  { original := ⟨39783, by norm_num⟩, p := 477973, hp := Block39680.hp477973, r := 387719, t := 385126, hrt := by decide, hc1 := Block39680.hc1477973, hpExp := Block39680.hpExp477973, ht := by decide },
  { original := ⟨39784, by norm_num⟩, p := 477973, hp := Block39680.hp477973, r := 413353, t := 191831, hrt := by decide, hc1 := Block39680.hc1477973, hpExp := Block39680.hpExp477973, ht := by decide },
  { original := ⟨39785, by norm_num⟩, p := 477977, hp := Block39680.hp477977, r := 1071, t := 7459, hrt := by decide, hc1 := Block39680.hc1477977, hpExp := Block39680.hpExp477977, ht := by decide },
  { original := ⟨39786, by norm_num⟩, p := 477977, hp := Block39680.hp477977, r := 69476, t := 384773, hrt := by decide, hc1 := Block39680.hc1477977, hpExp := Block39680.hpExp477977, ht := by decide },
  { original := ⟨39787, by norm_num⟩, p := 477977, hp := Block39680.hp477977, r := 354867, t := 85745, hrt := by decide, hc1 := Block39680.hc1477977, hpExp := Block39680.hpExp477977, ht := by decide },
  { original := ⟨39788, by norm_num⟩, p := 478063, hp := Block39680.hp478063, r := 57573, t := 169629, hrt := by decide, hc1 := Block39680.hc1478063, hpExp := Block39680.hpExp478063, ht := by decide },
  { original := ⟨39789, by norm_num⟩, p := 478067, hp := Block39680.hp478067, r := 369222, t := 104587, hrt := by decide, hc1 := Block39680.hc1478067, hpExp := Block39680.hpExp478067, ht := by decide },
  { original := ⟨39790, by norm_num⟩, p := 478087, hp := Block39680.hp478087, r := 272996, t := 163917, hrt := by decide, hc1 := Block39680.hc1478087, hpExp := Block39680.hpExp478087, ht := by decide },
  { original := ⟨39791, by norm_num⟩, p := 478099, hp := Block39680.hp478099, r := 183219, t := 320891, hrt := by decide, hc1 := Block39680.hc1478099, hpExp := Block39680.hpExp478099, ht := by decide },
  { original := ⟨39792, by norm_num⟩, p := 478099, hp := Block39680.hp478099, r := 391894, t := 324567, hrt := by decide, hc1 := Block39680.hc1478099, hpExp := Block39680.hpExp478099, ht := by decide },
  { original := ⟨39793, by norm_num⟩, p := 478099, hp := Block39680.hp478099, r := 428825, t := 310740, hrt := by decide, hc1 := Block39680.hc1478099, hpExp := Block39680.hpExp478099, ht := by decide },
  { original := ⟨39794, by norm_num⟩, p := 478111, hp := Block39680.hp478111, r := 421600, t := 153658, hrt := by decide, hc1 := Block39680.hc1478111, hpExp := Block39680.hpExp478111, ht := by decide },
  { original := ⟨39795, by norm_num⟩, p := 478139, hp := Block39680.hp478139, r := 16045, t := 272873, hrt := by decide, hc1 := Block39680.hc1478139, hpExp := Block39680.hpExp478139, ht := by decide },
  { original := ⟨39796, by norm_num⟩, p := 478139, hp := Block39680.hp478139, r := 127605, t := 396186, hrt := by decide, hc1 := Block39680.hc1478139, hpExp := Block39680.hpExp478139, ht := by decide },
  { original := ⟨39797, by norm_num⟩, p := 478139, hp := Block39680.hp478139, r := 331026, t := 287219, hrt := by decide, hc1 := Block39680.hc1478139, hpExp := Block39680.hpExp478139, ht := by decide },
  { original := ⟨39798, by norm_num⟩, p := 478157, hp := Block39680.hp478157, r := 47494, t := 451057, hrt := by decide, hc1 := Block39680.hc1478157, hpExp := Block39680.hpExp478157, ht := by decide },
  { original := ⟨39799, by norm_num⟩, p := 478169, hp := Block39680.hp478169, r := 266021, t := 427232, hrt := by decide, hc1 := Block39680.hc1478169, hpExp := Block39680.hpExp478169, ht := by decide },
  { original := ⟨39800, by norm_num⟩, p := 478171, hp := Block39680.hp478171, r := 405826, t := 59965, hrt := by decide, hc1 := Block39680.hc1478171, hpExp := Block39680.hpExp478171, ht := by decide },
  { original := ⟨39801, by norm_num⟩, p := 478189, hp := Block39680.hp478189, r := 140318, t := 441261, hrt := by decide, hc1 := Block39680.hc1478189, hpExp := Block39680.hpExp478189, ht := by decide },
  { original := ⟨39802, by norm_num⟩, p := 478207, hp := Block39680.hp478207, r := 92133, t := 211822, hrt := by decide, hc1 := Block39680.hc1478207, hpExp := Block39680.hpExp478207, ht := by decide },
  { original := ⟨39803, by norm_num⟩, p := 478213, hp := Block39680.hp478213, r := 314295, t := 460683, hrt := by decide, hc1 := Block39680.hc1478213, hpExp := Block39680.hpExp478213, ht := by decide },
  { original := ⟨39804, by norm_num⟩, p := 478241, hp := Block39680.hp478241, r := 32875, t := 345991, hrt := by decide, hc1 := Block39680.hc1478241, hpExp := Block39680.hpExp478241, ht := by decide },
  { original := ⟨39805, by norm_num⟩, p := 478241, hp := Block39680.hp478241, r := 42105, t := 35414, hrt := by decide, hc1 := Block39680.hc1478241, hpExp := Block39680.hpExp478241, ht := by decide },
  { original := ⟨39806, by norm_num⟩, p := 478241, hp := Block39680.hp478241, r := 320581, t := 96836, hrt := by decide, hc1 := Block39680.hc1478241, hpExp := Block39680.hpExp478241, ht := by decide },
  { original := ⟨39807, by norm_num⟩, p := 478243, hp := Block39680.hp478243, r := 81175, t := 343980, hrt := by decide, hc1 := Block39680.hc1478243, hpExp := Block39680.hpExp478243, ht := by decide },
  { original := ⟨39808, by norm_num⟩, p := 478271, hp := Block39680.hp478271, r := 49304, t := 408743, hrt := by decide, hc1 := Block39680.hc1478271, hpExp := Block39680.hpExp478271, ht := by decide },
  { original := ⟨39809, by norm_num⟩, p := 478271, hp := Block39680.hp478271, r := 174682, t := 381195, hrt := by decide, hc1 := Block39680.hc1478271, hpExp := Block39680.hpExp478271, ht := by decide },
  { original := ⟨39810, by norm_num⟩, p := 478271, hp := Block39680.hp478271, r := 204764, t := 166604, hrt := by decide, hc1 := Block39680.hc1478271, hpExp := Block39680.hpExp478271, ht := by decide },
  { original := ⟨39811, by norm_num⟩, p := 478321, hp := Block39680.hp478321, r := 407097, t := 416797, hrt := by decide, hc1 := Block39680.hc1478321, hpExp := Block39680.hpExp478321, ht := by decide },
  { original := ⟨39812, by norm_num⟩, p := 478351, hp := Block39680.hp478351, r := 228257, t := 352603, hrt := by decide, hc1 := Block39680.hc1478351, hpExp := Block39680.hpExp478351, ht := by decide },
  { original := ⟨39813, by norm_num⟩, p := 478391, hp := Block39680.hp478391, r := 397428, t := 16795, hrt := by decide, hc1 := Block39680.hc1478391, hpExp := Block39680.hpExp478391, ht := by decide },
  { original := ⟨39814, by norm_num⟩, p := 478399, hp := Block39680.hp478399, r := 307925, t := 321381, hrt := by decide, hc1 := Block39680.hc1478399, hpExp := Block39680.hpExp478399, ht := by decide },
  { original := ⟨39815, by norm_num⟩, p := 478403, hp := Block39680.hp478403, r := 102016, t := 119995, hrt := by decide, hc1 := Block39680.hc1478403, hpExp := Block39680.hpExp478403, ht := by decide },
  { original := ⟨39816, by norm_num⟩, p := 478427, hp := Block39680.hp478427, r := 53760, t := 404728, hrt := by decide, hc1 := Block39680.hc1478427, hpExp := Block39680.hpExp478427, ht := by decide },
  { original := ⟨39817, by norm_num⟩, p := 478441, hp := Block39680.hp478441, r := 213748, t := 275154, hrt := by decide, hc1 := Block39680.hc1478441, hpExp := Block39680.hpExp478441, ht := by decide },
  { original := ⟨39818, by norm_num⟩, p := 478451, hp := Block39680.hp478451, r := 98830, t := 225348, hrt := by decide, hc1 := Block39680.hc1478451, hpExp := Block39680.hpExp478451, ht := by decide },
  { original := ⟨39819, by norm_num⟩, p := 478459, hp := Block39680.hp478459, r := 240845, t := 205284, hrt := by decide, hc1 := Block39680.hc1478459, hpExp := Block39680.hpExp478459, ht := by decide },
  { original := ⟨39820, by norm_num⟩, p := 478459, hp := Block39680.hp478459, r := 402665, t := 298839, hrt := by decide, hc1 := Block39680.hc1478459, hpExp := Block39680.hpExp478459, ht := by decide },
  { original := ⟨39821, by norm_num⟩, p := 478459, hp := Block39680.hp478459, r := 428464, t := 452795, hrt := by decide, hc1 := Block39680.hc1478459, hpExp := Block39680.hpExp478459, ht := by decide },
  { original := ⟨39822, by norm_num⟩, p := 478481, hp := Block39680.hp478481, r := 20262, t := 157678, hrt := by decide, hc1 := Block39680.hc1478481, hpExp := Block39680.hpExp478481, ht := by decide },
  { original := ⟨39823, by norm_num⟩, p := 478571, hp := Block39680.hp478571, r := 234019, t := 79425, hrt := by decide, hc1 := Block39680.hc1478571, hpExp := Block39680.hpExp478571, ht := by decide },
  { original := ⟨39824, by norm_num⟩, p := 478573, hp := Block39680.hp478573, r := 248763, t := 206755, hrt := by decide, hc1 := Block39680.hc1478573, hpExp := Block39680.hpExp478573, ht := by decide },
  { original := ⟨39825, by norm_num⟩, p := 478603, hp := Block39680.hp478603, r := 259168, t := 392770, hrt := by decide, hc1 := Block39680.hc1478603, hpExp := Block39680.hpExp478603, ht := by decide },
  { original := ⟨39826, by norm_num⟩, p := 478627, hp := Block39680.hp478627, r := 9981, t := 127049, hrt := by decide, hc1 := Block39680.hc1478627, hpExp := Block39680.hpExp478627, ht := by decide },
  { original := ⟨39827, by norm_num⟩, p := 478651, hp := Block39680.hp478651, r := 2175, t := 17168, hrt := by decide, hc1 := Block39680.hc1478651, hpExp := Block39680.hpExp478651, ht := by decide },
  { original := ⟨39828, by norm_num⟩, p := 478697, hp := Block39680.hp478697, r := 19097, t := 143940, hrt := by decide, hc1 := Block39680.hc1478697, hpExp := Block39680.hpExp478697, ht := by decide },
  { original := ⟨39829, by norm_num⟩, p := 478697, hp := Block39680.hp478697, r := 129279, t := 457244, hrt := by decide, hc1 := Block39680.hc1478697, hpExp := Block39680.hpExp478697, ht := by decide },
  { original := ⟨39830, by norm_num⟩, p := 478697, hp := Block39680.hp478697, r := 377833, t := 356210, hrt := by decide, hc1 := Block39680.hc1478697, hpExp := Block39680.hpExp478697, ht := by decide },
  { original := ⟨39831, by norm_num⟩, p := 478711, hp := Block39680.hp478711, r := 247085, t := 102146, hrt := by decide, hc1 := Block39680.hc1478711, hpExp := Block39680.hpExp478711, ht := by decide },
  { original := ⟨39832, by norm_num⟩, p := 478727, hp := Block39680.hp478727, r := 37004, t := 457354, hrt := by decide, hc1 := Block39680.hc1478727, hpExp := Block39680.hpExp478727, ht := by decide },
  { original := ⟨39833, by norm_num⟩, p := 478727, hp := Block39680.hp478727, r := 72267, t := 281869, hrt := by decide, hc1 := Block39680.hc1478727, hpExp := Block39680.hpExp478727, ht := by decide },
  { original := ⟨39834, by norm_num⟩, p := 478727, hp := Block39680.hp478727, r := 72555, t := 218231, hrt := by decide, hc1 := Block39680.hc1478727, hpExp := Block39680.hpExp478727, ht := by decide },
  { original := ⟨39835, by norm_num⟩, p := 478729, hp := Block39680.hp478729, r := 150359, t := 445104, hrt := by decide, hc1 := Block39680.hc1478729, hpExp := Block39680.hpExp478729, ht := by decide },
  { original := ⟨39836, by norm_num⟩, p := 478741, hp := Block39680.hp478741, r := 21390, t := 73147, hrt := by decide, hc1 := Block39680.hc1478741, hpExp := Block39680.hpExp478741, ht := by decide },
  { original := ⟨39837, by norm_num⟩, p := 478741, hp := Block39680.hp478741, r := 137544, t := 190315, hrt := by decide, hc1 := Block39680.hc1478741, hpExp := Block39680.hpExp478741, ht := by decide },
  { original := ⟨39838, by norm_num⟩, p := 478741, hp := Block39680.hp478741, r := 231426, t := 215279, hrt := by decide, hc1 := Block39680.hc1478741, hpExp := Block39680.hpExp478741, ht := by decide },
  { original := ⟨39839, by norm_num⟩, p := 478747, hp := Block39680.hp478747, r := 191115, t := 51803, hrt := by decide, hc1 := Block39680.hc1478747, hpExp := Block39680.hpExp478747, ht := by decide },
  { original := ⟨39840, by norm_num⟩, p := 478831, hp := Block39680.hp478831, r := 394009, t := 308726, hrt := by decide, hc1 := Block39680.hc1478831, hpExp := Block39680.hpExp478831, ht := by decide },
  { original := ⟨39841, by norm_num⟩, p := 478843, hp := Block39680.hp478843, r := 211643, t := 43155, hrt := by decide, hc1 := Block39680.hc1478843, hpExp := Block39680.hpExp478843, ht := by decide },
  { original := ⟨39842, by norm_num⟩, p := 478853, hp := Block39680.hp478853, r := 4507, t := 281715, hrt := by decide, hc1 := Block39680.hc1478853, hpExp := Block39680.hpExp478853, ht := by decide },
  { original := ⟨39843, by norm_num⟩, p := 478861, hp := Block39680.hp478861, r := 224373, t := 275290, hrt := by decide, hc1 := Block39680.hc1478861, hpExp := Block39680.hpExp478861, ht := by decide },
  { original := ⟨39844, by norm_num⟩, p := 478861, hp := Block39680.hp478861, r := 428227, t := 49107, hrt := by decide, hc1 := Block39680.hc1478861, hpExp := Block39680.hpExp478861, ht := by decide },
  { original := ⟨39845, by norm_num⟩, p := 478861, hp := Block39680.hp478861, r := 463854, t := 154464, hrt := by decide, hc1 := Block39680.hc1478861, hpExp := Block39680.hpExp478861, ht := by decide },
  { original := ⟨39846, by norm_num⟩, p := 478871, hp := Block39680.hp478871, r := 348208, t := 163710, hrt := by decide, hc1 := Block39680.hc1478871, hpExp := Block39680.hpExp478871, ht := by decide },
  { original := ⟨39847, by norm_num⟩, p := 478879, hp := Block39680.hp478879, r := 28579, t := 127064, hrt := by decide, hc1 := Block39680.hc1478879, hpExp := Block39680.hpExp478879, ht := by decide },
  { original := ⟨39848, by norm_num⟩, p := 478897, hp := Block39680.hp478897, r := 295903, t := 57908, hrt := by decide, hc1 := Block39680.hc1478897, hpExp := Block39680.hpExp478897, ht := by decide },
  { original := ⟨39849, by norm_num⟩, p := 478901, hp := Block39680.hp478901, r := 249213, t := 316139, hrt := by decide, hc1 := Block39680.hc1478901, hpExp := Block39680.hpExp478901, ht := by decide },
  { original := ⟨39850, by norm_num⟩, p := 478901, hp := Block39680.hp478901, r := 268908, t := 218126, hrt := by decide, hc1 := Block39680.hc1478901, hpExp := Block39680.hpExp478901, ht := by decide },
  { original := ⟨39851, by norm_num⟩, p := 478901, hp := Block39680.hp478901, r := 307813, t := 423537, hrt := by decide, hc1 := Block39680.hc1478901, hpExp := Block39680.hpExp478901, ht := by decide },
  { original := ⟨39852, by norm_num⟩, p := 478913, hp := Block39680.hp478913, r := 404978, t := 98293, hrt := by decide, hc1 := Block39680.hc1478913, hpExp := Block39680.hpExp478913, ht := by decide },
  { original := ⟨39853, by norm_num⟩, p := 478927, hp := Block39680.hp478927, r := 243863, t := 418298, hrt := by decide, hc1 := Block39680.hc1478927, hpExp := Block39680.hpExp478927, ht := by decide },
  { original := ⟨39854, by norm_num⟩, p := 478931, hp := Block39680.hp478931, r := 324636, t := 3367, hrt := by decide, hc1 := Block39680.hc1478931, hpExp := Block39680.hpExp478931, ht := by decide },
  { original := ⟨39855, by norm_num⟩, p := 478937, hp := Block39680.hp478937, r := 118962, t := 311889, hrt := by decide, hc1 := Block39680.hc1478937, hpExp := Block39680.hpExp478937, ht := by decide },
  { original := ⟨39856, by norm_num⟩, p := 478943, hp := Block39680.hp478943, r := 65052, t := 110740, hrt := by decide, hc1 := Block39680.hc1478943, hpExp := Block39680.hpExp478943, ht := by decide },
  { original := ⟨39857, by norm_num⟩, p := 478943, hp := Block39680.hp478943, r := 299883, t := 472309, hrt := by decide, hc1 := Block39680.hc1478943, hpExp := Block39680.hpExp478943, ht := by decide },
  { original := ⟨39858, by norm_num⟩, p := 478943, hp := Block39680.hp478943, r := 467320, t := 374837, hrt := by decide, hc1 := Block39680.hc1478943, hpExp := Block39680.hpExp478943, ht := by decide },
  { original := ⟨39859, by norm_num⟩, p := 478963, hp := Block39680.hp478963, r := 246441, t := 184037, hrt := by decide, hc1 := Block39680.hc1478963, hpExp := Block39680.hpExp478963, ht := by decide },
  { original := ⟨39860, by norm_num⟩, p := 478967, hp := Block39680.hp478967, r := 383661, t := 266635, hrt := by decide, hc1 := Block39680.hc1478967, hpExp := Block39680.hpExp478967, ht := by decide },
  { original := ⟨39861, by norm_num⟩, p := 478991, hp := Block39680.hp478991, r := 125775, t := 54485, hrt := by decide, hc1 := Block39680.hc1478991, hpExp := Block39680.hpExp478991, ht := by decide },
  { original := ⟨39862, by norm_num⟩, p := 478999, hp := Block39680.hp478999, r := 187106, t := 156431, hrt := by decide, hc1 := Block39680.hc1478999, hpExp := Block39680.hpExp478999, ht := by decide },
  { original := ⟨39863, by norm_num⟩, p := 478999, hp := Block39680.hp478999, r := 318148, t := 202949, hrt := by decide, hc1 := Block39680.hc1478999, hpExp := Block39680.hpExp478999, ht := by decide },
  { original := ⟨39864, by norm_num⟩, p := 478999, hp := Block39680.hp478999, r := 410585, t := 119619, hrt := by decide, hc1 := Block39680.hc1478999, hpExp := Block39680.hpExp478999, ht := by decide },
  { original := ⟨39865, by norm_num⟩, p := 479023, hp := Block39680.hp479023, r := 318349, t := 124923, hrt := by decide, hc1 := Block39680.hc1479023, hpExp := Block39680.hpExp479023, ht := by decide },
  { original := ⟨39866, by norm_num⟩, p := 479027, hp := Block39680.hp479027, r := 69564, t := 302574, hrt := by decide, hc1 := Block39680.hc1479027, hpExp := Block39680.hpExp479027, ht := by decide },
  { original := ⟨39867, by norm_num⟩, p := 479041, hp := Block39680.hp479041, r := 38310, t := 230659, hrt := by decide, hc1 := Block39680.hc1479041, hpExp := Block39680.hpExp479041, ht := by decide },
  { original := ⟨39868, by norm_num⟩, p := 479081, hp := Block39680.hp479081, r := 329512, t := 339317, hrt := by decide, hc1 := Block39680.hc1479081, hpExp := Block39680.hpExp479081, ht := by decide },
  { original := ⟨39869, by norm_num⟩, p := 479131, hp := Block39680.hp479131, r := 11242, t := 369538, hrt := by decide, hc1 := Block39680.hc1479131, hpExp := Block39680.hpExp479131, ht := by decide },
  { original := ⟨39870, by norm_num⟩, p := 479137, hp := Block39680.hp479137, r := 428470, t := 1478, hrt := by decide, hc1 := Block39680.hc1479137, hpExp := Block39680.hpExp479137, ht := by decide },
  { original := ⟨39871, by norm_num⟩, p := 479189, hp := Block39680.hp479189, r := 106443, t := 33086, hrt := by decide, hc1 := Block39680.hc1479189, hpExp := Block39680.hpExp479189, ht := by decide },
  { original := ⟨39872, by norm_num⟩, p := 479191, hp := Block39680.hp479191, r := 141139, t := 160124, hrt := by decide, hc1 := Block39680.hc1479191, hpExp := Block39680.hpExp479191, ht := by decide },
  { original := ⟨39873, by norm_num⟩, p := 479191, hp := Block39680.hp479191, r := 435219, t := 308853, hrt := by decide, hc1 := Block39680.hc1479191, hpExp := Block39680.hpExp479191, ht := by decide },
  { original := ⟨39874, by norm_num⟩, p := 479191, hp := Block39680.hp479191, r := 439069, t := 10214, hrt := by decide, hc1 := Block39680.hc1479191, hpExp := Block39680.hpExp479191, ht := by decide },
  { original := ⟨39875, by norm_num⟩, p := 479201, hp := Block39680.hp479201, r := 478608, t := 476039, hrt := by decide, hc1 := Block39680.hc1479201, hpExp := Block39680.hpExp479201, ht := by decide },
  { original := ⟨39876, by norm_num⟩, p := 479209, hp := Block39680.hp479209, r := 149102, t := 114467, hrt := by decide, hc1 := Block39680.hc1479209, hpExp := Block39680.hpExp479209, ht := by decide },
  { original := ⟨39877, by norm_num⟩, p := 479221, hp := Block39680.hp479221, r := 475371, t := 69710, hrt := by decide, hc1 := Block39680.hc1479221, hpExp := Block39680.hpExp479221, ht := by decide },
  { original := ⟨39878, by norm_num⟩, p := 479267, hp := Block39680.hp479267, r := 9659, t := 382780, hrt := by decide, hc1 := Block39680.hc1479267, hpExp := Block39680.hpExp479267, ht := by decide },
  { original := ⟨39879, by norm_num⟩, p := 479287, hp := Block39680.hp479287, r := 265595, t := 363384, hrt := by decide, hc1 := Block39680.hc1479287, hpExp := Block39680.hpExp479287, ht := by decide },
  { original := ⟨39880, by norm_num⟩, p := 479299, hp := Block39680.hp479299, r := 42460, t := 111342, hrt := by decide, hc1 := Block39680.hc1479299, hpExp := Block39680.hpExp479299, ht := by decide },
  { original := ⟨39881, by norm_num⟩, p := 479299, hp := Block39680.hp479299, r := 352674, t := 363161, hrt := by decide, hc1 := Block39680.hc1479299, hpExp := Block39680.hpExp479299, ht := by decide },
  { original := ⟨39882, by norm_num⟩, p := 479299, hp := Block39680.hp479299, r := 436306, t := 4796, hrt := by decide, hc1 := Block39680.hc1479299, hpExp := Block39680.hpExp479299, ht := by decide },
  { original := ⟨39883, by norm_num⟩, p := 479309, hp := Block39680.hp479309, r := 47579, t := 230972, hrt := by decide, hc1 := Block39680.hc1479309, hpExp := Block39680.hpExp479309, ht := by decide },
  { original := ⟨39884, by norm_num⟩, p := 479309, hp := Block39680.hp479309, r := 167472, t := 33907, hrt := by decide, hc1 := Block39680.hc1479309, hpExp := Block39680.hpExp479309, ht := by decide },
  { original := ⟨39885, by norm_num⟩, p := 479309, hp := Block39680.hp479309, r := 354792, t := 214430, hrt := by decide, hc1 := Block39680.hc1479309, hpExp := Block39680.hpExp479309, ht := by decide },
  { original := ⟨39886, by norm_num⟩, p := 479317, hp := Block39680.hp479317, r := 92743, t := 94970, hrt := by decide, hc1 := Block39680.hc1479317, hpExp := Block39680.hpExp479317, ht := by decide },
  { original := ⟨39887, by norm_num⟩, p := 479317, hp := Block39680.hp479317, r := 256734, t := 304828, hrt := by decide, hc1 := Block39680.hc1479317, hpExp := Block39680.hpExp479317, ht := by decide },
  { original := ⟨39888, by norm_num⟩, p := 479317, hp := Block39680.hp479317, r := 444984, t := 79519, hrt := by decide, hc1 := Block39680.hc1479317, hpExp := Block39680.hpExp479317, ht := by decide },
  { original := ⟨39889, by norm_num⟩, p := 479371, hp := Block39680.hp479371, r := 244018, t := 50861, hrt := by decide, hc1 := Block39680.hc1479371, hpExp := Block39680.hpExp479371, ht := by decide },
  { original := ⟨39890, by norm_num⟩, p := 479371, hp := Block39680.hp479371, r := 407455, t := 263573, hrt := by decide, hc1 := Block39680.hc1479371, hpExp := Block39680.hpExp479371, ht := by decide },
  { original := ⟨39891, by norm_num⟩, p := 479371, hp := Block39680.hp479371, r := 473078, t := 164937, hrt := by decide, hc1 := Block39680.hc1479371, hpExp := Block39680.hpExp479371, ht := by decide },
  { original := ⟨39892, by norm_num⟩, p := 479377, hp := Block39680.hp479377, r := 1127, t := 441357, hrt := by decide, hc1 := Block39680.hc1479377, hpExp := Block39680.hpExp479377, ht := by decide },
  { original := ⟨39893, by norm_num⟩, p := 479387, hp := Block39680.hp479387, r := 30672, t := 200156, hrt := by decide, hc1 := Block39680.hc1479387, hpExp := Block39680.hpExp479387, ht := by decide },
  { original := ⟨39894, by norm_num⟩, p := 479387, hp := Block39680.hp479387, r := 164876, t := 367811, hrt := by decide, hc1 := Block39680.hc1479387, hpExp := Block39680.hpExp479387, ht := by decide },
  { original := ⟨39895, by norm_num⟩, p := 479387, hp := Block39680.hp479387, r := 383305, t := 390807, hrt := by decide, hc1 := Block39680.hc1479387, hpExp := Block39680.hpExp479387, ht := by decide },
  { original := ⟨39896, by norm_num⟩, p := 479419, hp := Block39680.hp479419, r := 378589, t := 142493, hrt := by decide, hc1 := Block39680.hc1479419, hpExp := Block39680.hpExp479419, ht := by decide },
  { original := ⟨39897, by norm_num⟩, p := 479431, hp := Block39680.hp479431, r := 320309, t := 16447, hrt := by decide, hc1 := Block39680.hc1479431, hpExp := Block39680.hpExp479431, ht := by decide },
  { original := ⟨39898, by norm_num⟩, p := 479441, hp := Block39680.hp479441, r := 21556, t := 84084, hrt := by decide, hc1 := Block39680.hc1479441, hpExp := Block39680.hpExp479441, ht := by decide },
  { original := ⟨39899, by norm_num⟩, p := 479461, hp := Block39680.hp479461, r := 51557, t := 333836, hrt := by decide, hc1 := Block39680.hc1479461, hpExp := Block39680.hpExp479461, ht := by decide },
  { original := ⟨39900, by norm_num⟩, p := 479461, hp := Block39680.hp479461, r := 117677, t := 153574, hrt := by decide, hc1 := Block39680.hc1479461, hpExp := Block39680.hpExp479461, ht := by decide },
  { original := ⟨39901, by norm_num⟩, p := 479461, hp := Block39680.hp479461, r := 157507, t := 471512, hrt := by decide, hc1 := Block39680.hc1479461, hpExp := Block39680.hpExp479461, ht := by decide },
  { original := ⟨39902, by norm_num⟩, p := 479473, hp := Block39680.hp479473, r := 295429, t := 92540, hrt := by decide, hc1 := Block39680.hc1479473, hpExp := Block39680.hpExp479473, ht := by decide },
  { original := ⟨39903, by norm_num⟩, p := 479473, hp := Block39680.hp479473, r := 436590, t := 175262, hrt := by decide, hc1 := Block39680.hc1479473, hpExp := Block39680.hpExp479473, ht := by decide },
  { original := ⟨39904, by norm_num⟩, p := 479473, hp := Block39680.hp479473, r := 463601, t := 211671, hrt := by decide, hc1 := Block39680.hc1479473, hpExp := Block39680.hpExp479473, ht := by decide },
  { original := ⟨39905, by norm_num⟩, p := 479489, hp := Block39680.hp479489, r := 160504, t := 196670, hrt := by decide, hc1 := Block39680.hc1479489, hpExp := Block39680.hpExp479489, ht := by decide },
  { original := ⟨39906, by norm_num⟩, p := 479497, hp := Block39680.hp479497, r := 51734, t := 391005, hrt := by decide, hc1 := Block39680.hc1479497, hpExp := Block39680.hpExp479497, ht := by decide },
  { original := ⟨39907, by norm_num⟩, p := 479509, hp := Block39680.hp479509, r := 441275, t := 119481, hrt := by decide, hc1 := Block39680.hc1479509, hpExp := Block39680.hpExp479509, ht := by decide },
  { original := ⟨39908, by norm_num⟩, p := 479513, hp := Block39680.hp479513, r := 462614, t := 375382, hrt := by decide, hc1 := Block39680.hc1479513, hpExp := Block39680.hpExp479513, ht := by decide },
  { original := ⟨39909, by norm_num⟩, p := 479543, hp := Block39680.hp479543, r := 54320, t := 335478, hrt := by decide, hc1 := Block39680.hc1479543, hpExp := Block39680.hpExp479543, ht := by decide },
  { original := ⟨39910, by norm_num⟩, p := 479543, hp := Block39680.hp479543, r := 119289, t := 24309, hrt := by decide, hc1 := Block39680.hc1479543, hpExp := Block39680.hpExp479543, ht := by decide },
  { original := ⟨39911, by norm_num⟩, p := 479543, hp := Block39680.hp479543, r := 308710, t := 119756, hrt := by decide, hc1 := Block39680.hc1479543, hpExp := Block39680.hpExp479543, ht := by decide },
  { original := ⟨39912, by norm_num⟩, p := 479561, hp := Block39680.hp479561, r := 335569, t := 202740, hrt := by decide, hc1 := Block39680.hc1479561, hpExp := Block39680.hpExp479561, ht := by decide },
  { original := ⟨39913, by norm_num⟩, p := 479569, hp := Block39680.hp479569, r := 470396, t := 432133, hrt := by decide, hc1 := Block39680.hc1479569, hpExp := Block39680.hpExp479569, ht := by decide },
  { original := ⟨39914, by norm_num⟩, p := 479581, hp := Block39680.hp479581, r := 91789, t := 276273, hrt := by decide, hc1 := Block39680.hc1479581, hpExp := Block39680.hpExp479581, ht := by decide },
  { original := ⟨39915, by norm_num⟩, p := 479599, hp := Block39680.hp479599, r := 119241, t := 65084, hrt := by decide, hc1 := Block39680.hc1479599, hpExp := Block39680.hpExp479599, ht := by decide },
  { original := ⟨39916, by norm_num⟩, p := 479599, hp := Block39680.hp479599, r := 255913, t := 433209, hrt := by decide, hc1 := Block39680.hc1479599, hpExp := Block39680.hpExp479599, ht := by decide },
  { original := ⟨39917, by norm_num⟩, p := 479599, hp := Block39680.hp479599, r := 406785, t := 460905, hrt := by decide, hc1 := Block39680.hc1479599, hpExp := Block39680.hpExp479599, ht := by decide },
  { original := ⟨39918, by norm_num⟩, p := 479629, hp := Block39680.hp479629, r := 203710, t := 145852, hrt := by decide, hc1 := Block39680.hc1479629, hpExp := Block39680.hpExp479629, ht := by decide },
  { original := ⟨39919, by norm_num⟩, p := 479639, hp := Block39680.hp479639, r := 159616, t := 117245, hrt := by decide, hc1 := Block39680.hc1479639, hpExp := Block39680.hpExp479639, ht := by decide },
  { original := ⟨39920, by norm_num⟩, p := 479701, hp := Block39680.hp479701, r := 208614, t := 454049, hrt := by decide, hc1 := Block39680.hc1479701, hpExp := Block39680.hpExp479701, ht := by decide },
  { original := ⟨39921, by norm_num⟩, p := 479701, hp := Block39680.hp479701, r := 439637, t := 422062, hrt := by decide, hc1 := Block39680.hc1479701, hpExp := Block39680.hpExp479701, ht := by decide },
  { original := ⟨39922, by norm_num⟩, p := 479701, hp := Block39680.hp479701, r := 476970, t := 83291, hrt := by decide, hc1 := Block39680.hc1479701, hpExp := Block39680.hpExp479701, ht := by decide },
  { original := ⟨39923, by norm_num⟩, p := 479749, hp := Block39680.hp479749, r := 139010, t := 456319, hrt := by decide, hc1 := Block39680.hc1479749, hpExp := Block39680.hpExp479749, ht := by decide },
  { original := ⟨39924, by norm_num⟩, p := 479761, hp := Block39680.hp479761, r := 360433, t := 170198, hrt := by decide, hc1 := Block39680.hc1479761, hpExp := Block39680.hpExp479761, ht := by decide },
  { original := ⟨39925, by norm_num⟩, p := 479771, hp := Block39680.hp479771, r := 95019, t := 50187, hrt := by decide, hc1 := Block39680.hc1479771, hpExp := Block39680.hpExp479771, ht := by decide },
  { original := ⟨39926, by norm_num⟩, p := 479783, hp := Block39680.hp479783, r := 312939, t := 299118, hrt := by decide, hc1 := Block39680.hc1479783, hpExp := Block39680.hpExp479783, ht := by decide },
  { original := ⟨39927, by norm_num⟩, p := 479797, hp := Block39680.hp479797, r := 263834, t := 348824, hrt := by decide, hc1 := Block39680.hc1479797, hpExp := Block39680.hpExp479797, ht := by decide },
  { original := ⟨39928, by norm_num⟩, p := 479813, hp := Block39680.hp479813, r := 468254, t := 98921, hrt := by decide, hc1 := Block39680.hc1479813, hpExp := Block39680.hpExp479813, ht := by decide },
  { original := ⟨39929, by norm_num⟩, p := 479821, hp := Block39680.hp479821, r := 447257, t := 74070, hrt := by decide, hc1 := Block39680.hc1479821, hpExp := Block39680.hpExp479821, ht := by decide },
  { original := ⟨39930, by norm_num⟩, p := 479833, hp := Block39680.hp479833, r := 42842, t := 308585, hrt := by decide, hc1 := Block39680.hc1479833, hpExp := Block39680.hpExp479833, ht := by decide },
  { original := ⟨39931, by norm_num⟩, p := 479833, hp := Block39680.hp479833, r := 121604, t := 183843, hrt := by decide, hc1 := Block39680.hc1479833, hpExp := Block39680.hpExp479833, ht := by decide },
  { original := ⟨39932, by norm_num⟩, p := 479833, hp := Block39680.hp479833, r := 251974, t := 467238, hrt := by decide, hc1 := Block39680.hc1479833, hpExp := Block39680.hpExp479833, ht := by decide },
  { original := ⟨39933, by norm_num⟩, p := 479879, hp := Block39680.hp479879, r := 177661, t := 250940, hrt := by decide, hc1 := Block39680.hc1479879, hpExp := Block39680.hpExp479879, ht := by decide },
  { original := ⟨39934, by norm_num⟩, p := 479881, hp := Block39680.hp479881, r := 443144, t := 321628, hrt := by decide, hc1 := Block39680.hc1479881, hpExp := Block39680.hpExp479881, ht := by decide },
  { original := ⟨39935, by norm_num⟩, p := 479891, hp := Block39680.hp479891, r := 186662, t := 397854, hrt := by decide, hc1 := Block39680.hc1479891, hpExp := Block39680.hpExp479891, ht := by decide },
  { original := ⟨39936, by norm_num⟩, p := 479903, hp := Block39680.hp479903, r := 351222, t := 41521, hrt := by decide, hc1 := Block39680.hc1479903, hpExp := Block39680.hpExp479903, ht := by decide },
  { original := ⟨39937, by norm_num⟩, p := 479909, hp := Block39680.hp479909, r := 251901, t := 146166, hrt := by decide, hc1 := Block39680.hc1479909, hpExp := Block39680.hpExp479909, ht := by decide },
  { original := ⟨39938, by norm_num⟩, p := 479951, hp := Block39680.hp479951, r := 376111, t := 472118, hrt := by decide, hc1 := Block39680.hc1479951, hpExp := Block39680.hpExp479951, ht := by decide },
  { original := ⟨39939, by norm_num⟩, p := 479953, hp := Block39680.hp479953, r := 154903, t := 203704, hrt := by decide, hc1 := Block39680.hc1479953, hpExp := Block39680.hpExp479953, ht := by decide },
  { original := ⟨39940, by norm_num⟩, p := 480013, hp := Block39680.hp480013, r := 416416, t := 124606, hrt := by decide, hc1 := Block39680.hc1480013, hpExp := Block39680.hpExp480013, ht := by decide },
  { original := ⟨39941, by norm_num⟩, p := 480017, hp := Block39680.hp480017, r := 320032, t := 268021, hrt := by decide, hc1 := Block39680.hc1480017, hpExp := Block39680.hpExp480017, ht := by decide },
  { original := ⟨39942, by norm_num⟩, p := 480043, hp := Block39680.hp480043, r := 375603, t := 138878, hrt := by decide, hc1 := Block39680.hc1480043, hpExp := Block39680.hpExp480043, ht := by decide },
  { original := ⟨39943, by norm_num⟩, p := 480047, hp := Block39680.hp480047, r := 359749, t := 60903, hrt := by decide, hc1 := Block39680.hc1480047, hpExp := Block39680.hpExp480047, ht := by decide },
  { original := ⟨39944, by norm_num⟩, p := 480059, hp := Block39680.hp480059, r := 432716, t := 409942, hrt := by decide, hc1 := Block39680.hc1480059, hpExp := Block39680.hpExp480059, ht := by decide },
  { original := ⟨39945, by norm_num⟩, p := 480101, hp := Block39680.hp480101, r := 456587, t := 100837, hrt := by decide, hc1 := Block39680.hc1480101, hpExp := Block39680.hpExp480101, ht := by decide },
  { original := ⟨39946, by norm_num⟩, p := 480113, hp := Block39680.hp480113, r := 185373, t := 142424, hrt := by decide, hc1 := Block39680.hc1480113, hpExp := Block39680.hpExp480113, ht := by decide },
  { original := ⟨39947, by norm_num⟩, p := 480133, hp := Block39680.hp480133, r := 189031, t := 268337, hrt := by decide, hc1 := Block39680.hc1480133, hpExp := Block39680.hpExp480133, ht := by decide },
  { original := ⟨39948, by norm_num⟩, p := 480157, hp := Block39680.hp480157, r := 436443, t := 405771, hrt := by decide, hc1 := Block39680.hc1480157, hpExp := Block39680.hpExp480157, ht := by decide },
  { original := ⟨39949, by norm_num⟩, p := 480167, hp := Block39680.hp480167, r := 39977, t := 346647, hrt := by decide, hc1 := Block39680.hc1480167, hpExp := Block39680.hpExp480167, ht := by decide },
  { original := ⟨39950, by norm_num⟩, p := 480169, hp := Block39680.hp480169, r := 49133, t := 166193, hrt := by decide, hc1 := Block39680.hc1480169, hpExp := Block39680.hpExp480169, ht := by decide },
  { original := ⟨39951, by norm_num⟩, p := 480169, hp := Block39680.hp480169, r := 325994, t := 125692, hrt := by decide, hc1 := Block39680.hc1480169, hpExp := Block39680.hpExp480169, ht := by decide },
  { original := ⟨39952, by norm_num⟩, p := 480169, hp := Block39680.hp480169, r := 466058, t := 188284, hrt := by decide, hc1 := Block39680.hc1480169, hpExp := Block39680.hpExp480169, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime39680 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert39680 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert39680_original : CertSeq 39680 cert39680 := by intro i; fin_cases i <;> rfl

theorem cert39680_rawRoot (i : Fin 256) : rawEval (cert39680 i).p (cert39680 i).r = 0 := by
  exact cert_rawRoot (cert39680 i)

@[simp] theorem prime39680_absNorm (i : Fin 256) :
    (prime39680 i).asIdeal.absNorm = (cert39680 i).p := by
  simp [prime39680]

@[simp] theorem prime39680_inertiaDeg (i : Fin 256) :
    (prime39680 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime39680]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert39680_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert39680_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime39680_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime39680_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
