import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block30976
theorem hp363551 : Nat.Prime 363551 := by norm_num
theorem hc1363551 : (K28Cubic.c1 : ZMod 363551) ≠ 0 := by decide
theorem hpExp363551 : ¬ 363551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363557 : Nat.Prime 363557 := by norm_num
theorem hc1363557 : (K28Cubic.c1 : ZMod 363557) ≠ 0 := by decide
theorem hpExp363557 : ¬ 363557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363563 : Nat.Prime 363563 := by norm_num
theorem hc1363563 : (K28Cubic.c1 : ZMod 363563) ≠ 0 := by decide
theorem hpExp363563 : ¬ 363563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363569 : Nat.Prime 363569 := by norm_num
theorem hc1363569 : (K28Cubic.c1 : ZMod 363569) ≠ 0 := by decide
theorem hpExp363569 : ¬ 363569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363577 : Nat.Prime 363577 := by norm_num
theorem hc1363577 : (K28Cubic.c1 : ZMod 363577) ≠ 0 := by decide
theorem hpExp363577 : ¬ 363577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363581 : Nat.Prime 363581 := by norm_num
theorem hc1363581 : (K28Cubic.c1 : ZMod 363581) ≠ 0 := by decide
theorem hpExp363581 : ¬ 363581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363589 : Nat.Prime 363589 := by norm_num
theorem hc1363589 : (K28Cubic.c1 : ZMod 363589) ≠ 0 := by decide
theorem hpExp363589 : ¬ 363589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363611 : Nat.Prime 363611 := by norm_num
theorem hc1363611 : (K28Cubic.c1 : ZMod 363611) ≠ 0 := by decide
theorem hpExp363611 : ¬ 363611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363677 : Nat.Prime 363677 := by norm_num
theorem hc1363677 : (K28Cubic.c1 : ZMod 363677) ≠ 0 := by decide
theorem hpExp363677 : ¬ 363677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363683 : Nat.Prime 363683 := by norm_num
theorem hc1363683 : (K28Cubic.c1 : ZMod 363683) ≠ 0 := by decide
theorem hpExp363683 : ¬ 363683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363719 : Nat.Prime 363719 := by norm_num
theorem hc1363719 : (K28Cubic.c1 : ZMod 363719) ≠ 0 := by decide
theorem hpExp363719 : ¬ 363719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363731 : Nat.Prime 363731 := by norm_num
theorem hc1363731 : (K28Cubic.c1 : ZMod 363731) ≠ 0 := by decide
theorem hpExp363731 : ¬ 363731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363751 : Nat.Prime 363751 := by norm_num
theorem hc1363751 : (K28Cubic.c1 : ZMod 363751) ≠ 0 := by decide
theorem hpExp363751 : ¬ 363751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363761 : Nat.Prime 363761 := by norm_num
theorem hc1363761 : (K28Cubic.c1 : ZMod 363761) ≠ 0 := by decide
theorem hpExp363761 : ¬ 363761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363833 : Nat.Prime 363833 := by norm_num
theorem hc1363833 : (K28Cubic.c1 : ZMod 363833) ≠ 0 := by decide
theorem hpExp363833 : ¬ 363833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363871 : Nat.Prime 363871 := by norm_num
theorem hc1363871 : (K28Cubic.c1 : ZMod 363871) ≠ 0 := by decide
theorem hpExp363871 : ¬ 363871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363887 : Nat.Prime 363887 := by norm_num
theorem hc1363887 : (K28Cubic.c1 : ZMod 363887) ≠ 0 := by decide
theorem hpExp363887 : ¬ 363887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363889 : Nat.Prime 363889 := by norm_num
theorem hc1363889 : (K28Cubic.c1 : ZMod 363889) ≠ 0 := by decide
theorem hpExp363889 : ¬ 363889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363901 : Nat.Prime 363901 := by norm_num
theorem hc1363901 : (K28Cubic.c1 : ZMod 363901) ≠ 0 := by decide
theorem hpExp363901 : ¬ 363901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363917 : Nat.Prime 363917 := by norm_num
theorem hc1363917 : (K28Cubic.c1 : ZMod 363917) ≠ 0 := by decide
theorem hpExp363917 : ¬ 363917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363947 : Nat.Prime 363947 := by norm_num
theorem hc1363947 : (K28Cubic.c1 : ZMod 363947) ≠ 0 := by decide
theorem hpExp363947 : ¬ 363947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363949 : Nat.Prime 363949 := by norm_num
theorem hc1363949 : (K28Cubic.c1 : ZMod 363949) ≠ 0 := by decide
theorem hpExp363949 : ¬ 363949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363977 : Nat.Prime 363977 := by norm_num
theorem hc1363977 : (K28Cubic.c1 : ZMod 363977) ≠ 0 := by decide
theorem hpExp363977 : ¬ 363977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp363989 : Nat.Prime 363989 := by norm_num
theorem hc1363989 : (K28Cubic.c1 : ZMod 363989) ≠ 0 := by decide
theorem hpExp363989 : ¬ 363989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 363989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364027 : Nat.Prime 364027 := by norm_num
theorem hc1364027 : (K28Cubic.c1 : ZMod 364027) ≠ 0 := by decide
theorem hpExp364027 : ¬ 364027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364031 : Nat.Prime 364031 := by norm_num
theorem hc1364031 : (K28Cubic.c1 : ZMod 364031) ≠ 0 := by decide
theorem hpExp364031 : ¬ 364031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364069 : Nat.Prime 364069 := by norm_num
theorem hc1364069 : (K28Cubic.c1 : ZMod 364069) ≠ 0 := by decide
theorem hpExp364069 : ¬ 364069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364073 : Nat.Prime 364073 := by norm_num
theorem hc1364073 : (K28Cubic.c1 : ZMod 364073) ≠ 0 := by decide
theorem hpExp364073 : ¬ 364073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364103 : Nat.Prime 364103 := by norm_num
theorem hc1364103 : (K28Cubic.c1 : ZMod 364103) ≠ 0 := by decide
theorem hpExp364103 : ¬ 364103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364127 : Nat.Prime 364127 := by norm_num
theorem hc1364127 : (K28Cubic.c1 : ZMod 364127) ≠ 0 := by decide
theorem hpExp364127 : ¬ 364127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364171 : Nat.Prime 364171 := by norm_num
theorem hc1364171 : (K28Cubic.c1 : ZMod 364171) ≠ 0 := by decide
theorem hpExp364171 : ¬ 364171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364183 : Nat.Prime 364183 := by norm_num
theorem hc1364183 : (K28Cubic.c1 : ZMod 364183) ≠ 0 := by decide
theorem hpExp364183 : ¬ 364183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364187 : Nat.Prime 364187 := by norm_num
theorem hc1364187 : (K28Cubic.c1 : ZMod 364187) ≠ 0 := by decide
theorem hpExp364187 : ¬ 364187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364213 : Nat.Prime 364213 := by norm_num
theorem hc1364213 : (K28Cubic.c1 : ZMod 364213) ≠ 0 := by decide
theorem hpExp364213 : ¬ 364213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364223 : Nat.Prime 364223 := by norm_num
theorem hc1364223 : (K28Cubic.c1 : ZMod 364223) ≠ 0 := by decide
theorem hpExp364223 : ¬ 364223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364241 : Nat.Prime 364241 := by norm_num
theorem hc1364241 : (K28Cubic.c1 : ZMod 364241) ≠ 0 := by decide
theorem hpExp364241 : ¬ 364241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364267 : Nat.Prime 364267 := by norm_num
theorem hc1364267 : (K28Cubic.c1 : ZMod 364267) ≠ 0 := by decide
theorem hpExp364267 : ¬ 364267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364271 : Nat.Prime 364271 := by norm_num
theorem hc1364271 : (K28Cubic.c1 : ZMod 364271) ≠ 0 := by decide
theorem hpExp364271 : ¬ 364271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364313 : Nat.Prime 364313 := by norm_num
theorem hc1364313 : (K28Cubic.c1 : ZMod 364313) ≠ 0 := by decide
theorem hpExp364313 : ¬ 364313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364321 : Nat.Prime 364321 := by norm_num
theorem hc1364321 : (K28Cubic.c1 : ZMod 364321) ≠ 0 := by decide
theorem hpExp364321 : ¬ 364321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364333 : Nat.Prime 364333 := by norm_num
theorem hc1364333 : (K28Cubic.c1 : ZMod 364333) ≠ 0 := by decide
theorem hpExp364333 : ¬ 364333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364349 : Nat.Prime 364349 := by norm_num
theorem hc1364349 : (K28Cubic.c1 : ZMod 364349) ≠ 0 := by decide
theorem hpExp364349 : ¬ 364349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364373 : Nat.Prime 364373 := by norm_num
theorem hc1364373 : (K28Cubic.c1 : ZMod 364373) ≠ 0 := by decide
theorem hpExp364373 : ¬ 364373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364379 : Nat.Prime 364379 := by norm_num
theorem hc1364379 : (K28Cubic.c1 : ZMod 364379) ≠ 0 := by decide
theorem hpExp364379 : ¬ 364379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364411 : Nat.Prime 364411 := by norm_num
theorem hc1364411 : (K28Cubic.c1 : ZMod 364411) ≠ 0 := by decide
theorem hpExp364411 : ¬ 364411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364417 : Nat.Prime 364417 := by norm_num
theorem hc1364417 : (K28Cubic.c1 : ZMod 364417) ≠ 0 := by decide
theorem hpExp364417 : ¬ 364417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364423 : Nat.Prime 364423 := by norm_num
theorem hc1364423 : (K28Cubic.c1 : ZMod 364423) ≠ 0 := by decide
theorem hpExp364423 : ¬ 364423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364433 : Nat.Prime 364433 := by norm_num
theorem hc1364433 : (K28Cubic.c1 : ZMod 364433) ≠ 0 := by decide
theorem hpExp364433 : ¬ 364433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364447 : Nat.Prime 364447 := by norm_num
theorem hc1364447 : (K28Cubic.c1 : ZMod 364447) ≠ 0 := by decide
theorem hpExp364447 : ¬ 364447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364459 : Nat.Prime 364459 := by norm_num
theorem hc1364459 : (K28Cubic.c1 : ZMod 364459) ≠ 0 := by decide
theorem hpExp364459 : ¬ 364459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364471 : Nat.Prime 364471 := by norm_num
theorem hc1364471 : (K28Cubic.c1 : ZMod 364471) ≠ 0 := by decide
theorem hpExp364471 : ¬ 364471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364499 : Nat.Prime 364499 := by norm_num
theorem hc1364499 : (K28Cubic.c1 : ZMod 364499) ≠ 0 := by decide
theorem hpExp364499 : ¬ 364499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364537 : Nat.Prime 364537 := by norm_num
theorem hc1364537 : (K28Cubic.c1 : ZMod 364537) ≠ 0 := by decide
theorem hpExp364537 : ¬ 364537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364541 : Nat.Prime 364541 := by norm_num
theorem hc1364541 : (K28Cubic.c1 : ZMod 364541) ≠ 0 := by decide
theorem hpExp364541 : ¬ 364541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364543 : Nat.Prime 364543 := by norm_num
theorem hc1364543 : (K28Cubic.c1 : ZMod 364543) ≠ 0 := by decide
theorem hpExp364543 : ¬ 364543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364571 : Nat.Prime 364571 := by norm_num
theorem hc1364571 : (K28Cubic.c1 : ZMod 364571) ≠ 0 := by decide
theorem hpExp364571 : ¬ 364571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364601 : Nat.Prime 364601 := by norm_num
theorem hc1364601 : (K28Cubic.c1 : ZMod 364601) ≠ 0 := by decide
theorem hpExp364601 : ¬ 364601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364607 : Nat.Prime 364607 := by norm_num
theorem hc1364607 : (K28Cubic.c1 : ZMod 364607) ≠ 0 := by decide
theorem hpExp364607 : ¬ 364607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364627 : Nat.Prime 364627 := by norm_num
theorem hc1364627 : (K28Cubic.c1 : ZMod 364627) ≠ 0 := by decide
theorem hpExp364627 : ¬ 364627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364643 : Nat.Prime 364643 := by norm_num
theorem hc1364643 : (K28Cubic.c1 : ZMod 364643) ≠ 0 := by decide
theorem hpExp364643 : ¬ 364643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364657 : Nat.Prime 364657 := by norm_num
theorem hc1364657 : (K28Cubic.c1 : ZMod 364657) ≠ 0 := by decide
theorem hpExp364657 : ¬ 364657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364669 : Nat.Prime 364669 := by norm_num
theorem hc1364669 : (K28Cubic.c1 : ZMod 364669) ≠ 0 := by decide
theorem hpExp364669 : ¬ 364669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364687 : Nat.Prime 364687 := by norm_num
theorem hc1364687 : (K28Cubic.c1 : ZMod 364687) ≠ 0 := by decide
theorem hpExp364687 : ¬ 364687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364699 : Nat.Prime 364699 := by norm_num
theorem hc1364699 : (K28Cubic.c1 : ZMod 364699) ≠ 0 := by decide
theorem hpExp364699 : ¬ 364699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364739 : Nat.Prime 364739 := by norm_num
theorem hc1364739 : (K28Cubic.c1 : ZMod 364739) ≠ 0 := by decide
theorem hpExp364739 : ¬ 364739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364747 : Nat.Prime 364747 := by norm_num
theorem hc1364747 : (K28Cubic.c1 : ZMod 364747) ≠ 0 := by decide
theorem hpExp364747 : ¬ 364747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364753 : Nat.Prime 364753 := by norm_num
theorem hc1364753 : (K28Cubic.c1 : ZMod 364753) ≠ 0 := by decide
theorem hpExp364753 : ¬ 364753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364759 : Nat.Prime 364759 := by norm_num
theorem hc1364759 : (K28Cubic.c1 : ZMod 364759) ≠ 0 := by decide
theorem hpExp364759 : ¬ 364759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364829 : Nat.Prime 364829 := by norm_num
theorem hc1364829 : (K28Cubic.c1 : ZMod 364829) ≠ 0 := by decide
theorem hpExp364829 : ¬ 364829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364873 : Nat.Prime 364873 := by norm_num
theorem hc1364873 : (K28Cubic.c1 : ZMod 364873) ≠ 0 := by decide
theorem hpExp364873 : ¬ 364873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364879 : Nat.Prime 364879 := by norm_num
theorem hc1364879 : (K28Cubic.c1 : ZMod 364879) ≠ 0 := by decide
theorem hpExp364879 : ¬ 364879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364883 : Nat.Prime 364883 := by norm_num
theorem hc1364883 : (K28Cubic.c1 : ZMod 364883) ≠ 0 := by decide
theorem hpExp364883 : ¬ 364883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364891 : Nat.Prime 364891 := by norm_num
theorem hc1364891 : (K28Cubic.c1 : ZMod 364891) ≠ 0 := by decide
theorem hpExp364891 : ¬ 364891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364909 : Nat.Prime 364909 := by norm_num
theorem hc1364909 : (K28Cubic.c1 : ZMod 364909) ≠ 0 := by decide
theorem hpExp364909 : ¬ 364909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364919 : Nat.Prime 364919 := by norm_num
theorem hc1364919 : (K28Cubic.c1 : ZMod 364919) ≠ 0 := by decide
theorem hpExp364919 : ¬ 364919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364961 : Nat.Prime 364961 := by norm_num
theorem hc1364961 : (K28Cubic.c1 : ZMod 364961) ≠ 0 := by decide
theorem hpExp364961 : ¬ 364961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp364993 : Nat.Prime 364993 := by norm_num
theorem hc1364993 : (K28Cubic.c1 : ZMod 364993) ≠ 0 := by decide
theorem hpExp364993 : ¬ 364993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 364993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365003 : Nat.Prime 365003 := by norm_num
theorem hc1365003 : (K28Cubic.c1 : ZMod 365003) ≠ 0 := by decide
theorem hpExp365003 : ¬ 365003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365017 : Nat.Prime 365017 := by norm_num
theorem hc1365017 : (K28Cubic.c1 : ZMod 365017) ≠ 0 := by decide
theorem hpExp365017 : ¬ 365017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365021 : Nat.Prime 365021 := by norm_num
theorem hc1365021 : (K28Cubic.c1 : ZMod 365021) ≠ 0 := by decide
theorem hpExp365021 : ¬ 365021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365039 : Nat.Prime 365039 := by norm_num
theorem hc1365039 : (K28Cubic.c1 : ZMod 365039) ≠ 0 := by decide
theorem hpExp365039 : ¬ 365039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365063 : Nat.Prime 365063 := by norm_num
theorem hc1365063 : (K28Cubic.c1 : ZMod 365063) ≠ 0 := by decide
theorem hpExp365063 : ¬ 365063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365069 : Nat.Prime 365069 := by norm_num
theorem hc1365069 : (K28Cubic.c1 : ZMod 365069) ≠ 0 := by decide
theorem hpExp365069 : ¬ 365069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365089 : Nat.Prime 365089 := by norm_num
theorem hc1365089 : (K28Cubic.c1 : ZMod 365089) ≠ 0 := by decide
theorem hpExp365089 : ¬ 365089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365107 : Nat.Prime 365107 := by norm_num
theorem hc1365107 : (K28Cubic.c1 : ZMod 365107) ≠ 0 := by decide
theorem hpExp365107 : ¬ 365107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365129 : Nat.Prime 365129 := by norm_num
theorem hc1365129 : (K28Cubic.c1 : ZMod 365129) ≠ 0 := by decide
theorem hpExp365129 : ¬ 365129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365147 : Nat.Prime 365147 := by norm_num
theorem hc1365147 : (K28Cubic.c1 : ZMod 365147) ≠ 0 := by decide
theorem hpExp365147 : ¬ 365147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365159 : Nat.Prime 365159 := by norm_num
theorem hc1365159 : (K28Cubic.c1 : ZMod 365159) ≠ 0 := by decide
theorem hpExp365159 : ¬ 365159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365173 : Nat.Prime 365173 := by norm_num
theorem hc1365173 : (K28Cubic.c1 : ZMod 365173) ≠ 0 := by decide
theorem hpExp365173 : ¬ 365173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365201 : Nat.Prime 365201 := by norm_num
theorem hc1365201 : (K28Cubic.c1 : ZMod 365201) ≠ 0 := by decide
theorem hpExp365201 : ¬ 365201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365231 : Nat.Prime 365231 := by norm_num
theorem hc1365231 : (K28Cubic.c1 : ZMod 365231) ≠ 0 := by decide
theorem hpExp365231 : ¬ 365231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365249 : Nat.Prime 365249 := by norm_num
theorem hc1365249 : (K28Cubic.c1 : ZMod 365249) ≠ 0 := by decide
theorem hpExp365249 : ¬ 365249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365251 : Nat.Prime 365251 := by norm_num
theorem hc1365251 : (K28Cubic.c1 : ZMod 365251) ≠ 0 := by decide
theorem hpExp365251 : ¬ 365251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365257 : Nat.Prime 365257 := by norm_num
theorem hc1365257 : (K28Cubic.c1 : ZMod 365257) ≠ 0 := by decide
theorem hpExp365257 : ¬ 365257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365291 : Nat.Prime 365291 := by norm_num
theorem hc1365291 : (K28Cubic.c1 : ZMod 365291) ≠ 0 := by decide
theorem hpExp365291 : ¬ 365291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365293 : Nat.Prime 365293 := by norm_num
theorem hc1365293 : (K28Cubic.c1 : ZMod 365293) ≠ 0 := by decide
theorem hpExp365293 : ¬ 365293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365297 : Nat.Prime 365297 := by norm_num
theorem hc1365297 : (K28Cubic.c1 : ZMod 365297) ≠ 0 := by decide
theorem hpExp365297 : ¬ 365297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365333 : Nat.Prime 365333 := by norm_num
theorem hc1365333 : (K28Cubic.c1 : ZMod 365333) ≠ 0 := by decide
theorem hpExp365333 : ¬ 365333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365357 : Nat.Prime 365357 := by norm_num
theorem hc1365357 : (K28Cubic.c1 : ZMod 365357) ≠ 0 := by decide
theorem hpExp365357 : ¬ 365357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365369 : Nat.Prime 365369 := by norm_num
theorem hc1365369 : (K28Cubic.c1 : ZMod 365369) ≠ 0 := by decide
theorem hpExp365369 : ¬ 365369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365413 : Nat.Prime 365413 := by norm_num
theorem hc1365413 : (K28Cubic.c1 : ZMod 365413) ≠ 0 := by decide
theorem hpExp365413 : ¬ 365413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365461 : Nat.Prime 365461 := by norm_num
theorem hc1365461 : (K28Cubic.c1 : ZMod 365461) ≠ 0 := by decide
theorem hpExp365461 : ¬ 365461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365467 : Nat.Prime 365467 := by norm_num
theorem hc1365467 : (K28Cubic.c1 : ZMod 365467) ≠ 0 := by decide
theorem hpExp365467 : ¬ 365467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365473 : Nat.Prime 365473 := by norm_num
theorem hc1365473 : (K28Cubic.c1 : ZMod 365473) ≠ 0 := by decide
theorem hpExp365473 : ¬ 365473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365479 : Nat.Prime 365479 := by norm_num
theorem hc1365479 : (K28Cubic.c1 : ZMod 365479) ≠ 0 := by decide
theorem hpExp365479 : ¬ 365479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365507 : Nat.Prime 365507 := by norm_num
theorem hc1365507 : (K28Cubic.c1 : ZMod 365507) ≠ 0 := by decide
theorem hpExp365507 : ¬ 365507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365513 : Nat.Prime 365513 := by norm_num
theorem hc1365513 : (K28Cubic.c1 : ZMod 365513) ≠ 0 := by decide
theorem hpExp365513 : ¬ 365513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365527 : Nat.Prime 365527 := by norm_num
theorem hc1365527 : (K28Cubic.c1 : ZMod 365527) ≠ 0 := by decide
theorem hpExp365527 : ¬ 365527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365531 : Nat.Prime 365531 := by norm_num
theorem hc1365531 : (K28Cubic.c1 : ZMod 365531) ≠ 0 := by decide
theorem hpExp365531 : ¬ 365531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365557 : Nat.Prime 365557 := by norm_num
theorem hc1365557 : (K28Cubic.c1 : ZMod 365557) ≠ 0 := by decide
theorem hpExp365557 : ¬ 365557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365569 : Nat.Prime 365569 := by norm_num
theorem hc1365569 : (K28Cubic.c1 : ZMod 365569) ≠ 0 := by decide
theorem hpExp365569 : ¬ 365569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365591 : Nat.Prime 365591 := by norm_num
theorem hc1365591 : (K28Cubic.c1 : ZMod 365591) ≠ 0 := by decide
theorem hpExp365591 : ¬ 365591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365639 : Nat.Prime 365639 := by norm_num
theorem hc1365639 : (K28Cubic.c1 : ZMod 365639) ≠ 0 := by decide
theorem hpExp365639 : ¬ 365639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365641 : Nat.Prime 365641 := by norm_num
theorem hc1365641 : (K28Cubic.c1 : ZMod 365641) ≠ 0 := by decide
theorem hpExp365641 : ¬ 365641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365683 : Nat.Prime 365683 := by norm_num
theorem hc1365683 : (K28Cubic.c1 : ZMod 365683) ≠ 0 := by decide
theorem hpExp365683 : ¬ 365683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365689 : Nat.Prime 365689 := by norm_num
theorem hc1365689 : (K28Cubic.c1 : ZMod 365689) ≠ 0 := by decide
theorem hpExp365689 : ¬ 365689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365699 : Nat.Prime 365699 := by norm_num
theorem hc1365699 : (K28Cubic.c1 : ZMod 365699) ≠ 0 := by decide
theorem hpExp365699 : ¬ 365699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365747 : Nat.Prime 365747 := by norm_num
theorem hc1365747 : (K28Cubic.c1 : ZMod 365747) ≠ 0 := by decide
theorem hpExp365747 : ¬ 365747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365749 : Nat.Prime 365749 := by norm_num
theorem hc1365749 : (K28Cubic.c1 : ZMod 365749) ≠ 0 := by decide
theorem hpExp365749 : ¬ 365749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365759 : Nat.Prime 365759 := by norm_num
theorem hc1365759 : (K28Cubic.c1 : ZMod 365759) ≠ 0 := by decide
theorem hpExp365759 : ¬ 365759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365779 : Nat.Prime 365779 := by norm_num
theorem hc1365779 : (K28Cubic.c1 : ZMod 365779) ≠ 0 := by decide
theorem hpExp365779 : ¬ 365779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365791 : Nat.Prime 365791 := by norm_num
theorem hc1365791 : (K28Cubic.c1 : ZMod 365791) ≠ 0 := by decide
theorem hpExp365791 : ¬ 365791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365809 : Nat.Prime 365809 := by norm_num
theorem hc1365809 : (K28Cubic.c1 : ZMod 365809) ≠ 0 := by decide
theorem hpExp365809 : ¬ 365809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365837 : Nat.Prime 365837 := by norm_num
theorem hc1365837 : (K28Cubic.c1 : ZMod 365837) ≠ 0 := by decide
theorem hpExp365837 : ¬ 365837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365839 : Nat.Prime 365839 := by norm_num
theorem hc1365839 : (K28Cubic.c1 : ZMod 365839) ≠ 0 := by decide
theorem hpExp365839 : ¬ 365839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365933 : Nat.Prime 365933 := by norm_num
theorem hc1365933 : (K28Cubic.c1 : ZMod 365933) ≠ 0 := by decide
theorem hpExp365933 : ¬ 365933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365941 : Nat.Prime 365941 := by norm_num
theorem hc1365941 : (K28Cubic.c1 : ZMod 365941) ≠ 0 := by decide
theorem hpExp365941 : ¬ 365941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365969 : Nat.Prime 365969 := by norm_num
theorem hc1365969 : (K28Cubic.c1 : ZMod 365969) ≠ 0 := by decide
theorem hpExp365969 : ¬ 365969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp365983 : Nat.Prime 365983 := by norm_num
theorem hc1365983 : (K28Cubic.c1 : ZMod 365983) ≠ 0 := by decide
theorem hpExp365983 : ¬ 365983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 365983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366013 : Nat.Prime 366013 := by norm_num
theorem hc1366013 : (K28Cubic.c1 : ZMod 366013) ≠ 0 := by decide
theorem hpExp366013 : ¬ 366013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366019 : Nat.Prime 366019 := by norm_num
theorem hc1366019 : (K28Cubic.c1 : ZMod 366019) ≠ 0 := by decide
theorem hpExp366019 : ¬ 366019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366031 : Nat.Prime 366031 := by norm_num
theorem hc1366031 : (K28Cubic.c1 : ZMod 366031) ≠ 0 := by decide
theorem hpExp366031 : ¬ 366031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366077 : Nat.Prime 366077 := by norm_num
theorem hc1366077 : (K28Cubic.c1 : ZMod 366077) ≠ 0 := by decide
theorem hpExp366077 : ¬ 366077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366097 : Nat.Prime 366097 := by norm_num
theorem hc1366097 : (K28Cubic.c1 : ZMod 366097) ≠ 0 := by decide
theorem hpExp366097 : ¬ 366097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366127 : Nat.Prime 366127 := by norm_num
theorem hc1366127 : (K28Cubic.c1 : ZMod 366127) ≠ 0 := by decide
theorem hpExp366127 : ¬ 366127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366161 : Nat.Prime 366161 := by norm_num
theorem hc1366161 : (K28Cubic.c1 : ZMod 366161) ≠ 0 := by decide
theorem hpExp366161 : ¬ 366161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366173 : Nat.Prime 366173 := by norm_num
theorem hc1366173 : (K28Cubic.c1 : ZMod 366173) ≠ 0 := by decide
theorem hpExp366173 : ¬ 366173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366193 : Nat.Prime 366193 := by norm_num
theorem hc1366193 : (K28Cubic.c1 : ZMod 366193) ≠ 0 := by decide
theorem hpExp366193 : ¬ 366193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366199 : Nat.Prime 366199 := by norm_num
theorem hc1366199 : (K28Cubic.c1 : ZMod 366199) ≠ 0 := by decide
theorem hpExp366199 : ¬ 366199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366211 : Nat.Prime 366211 := by norm_num
theorem hc1366211 : (K28Cubic.c1 : ZMod 366211) ≠ 0 := by decide
theorem hpExp366211 : ¬ 366211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366217 : Nat.Prime 366217 := by norm_num
theorem hc1366217 : (K28Cubic.c1 : ZMod 366217) ≠ 0 := by decide
theorem hpExp366217 : ¬ 366217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366227 : Nat.Prime 366227 := by norm_num
theorem hc1366227 : (K28Cubic.c1 : ZMod 366227) ≠ 0 := by decide
theorem hpExp366227 : ¬ 366227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366239 : Nat.Prime 366239 := by norm_num
theorem hc1366239 : (K28Cubic.c1 : ZMod 366239) ≠ 0 := by decide
theorem hpExp366239 : ¬ 366239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366259 : Nat.Prime 366259 := by norm_num
theorem hc1366259 : (K28Cubic.c1 : ZMod 366259) ≠ 0 := by decide
theorem hpExp366259 : ¬ 366259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366269 : Nat.Prime 366269 := by norm_num
theorem hc1366269 : (K28Cubic.c1 : ZMod 366269) ≠ 0 := by decide
theorem hpExp366269 : ¬ 366269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366277 : Nat.Prime 366277 := by norm_num
theorem hc1366277 : (K28Cubic.c1 : ZMod 366277) ≠ 0 := by decide
theorem hpExp366277 : ¬ 366277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366287 : Nat.Prime 366287 := by norm_num
theorem hc1366287 : (K28Cubic.c1 : ZMod 366287) ≠ 0 := by decide
theorem hpExp366287 : ¬ 366287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366293 : Nat.Prime 366293 := by norm_num
theorem hc1366293 : (K28Cubic.c1 : ZMod 366293) ≠ 0 := by decide
theorem hpExp366293 : ¬ 366293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366307 : Nat.Prime 366307 := by norm_num
theorem hc1366307 : (K28Cubic.c1 : ZMod 366307) ≠ 0 := by decide
theorem hpExp366307 : ¬ 366307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366313 : Nat.Prime 366313 := by norm_num
theorem hc1366313 : (K28Cubic.c1 : ZMod 366313) ≠ 0 := by decide
theorem hpExp366313 : ¬ 366313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366329 : Nat.Prime 366329 := by norm_num
theorem hc1366329 : (K28Cubic.c1 : ZMod 366329) ≠ 0 := by decide
theorem hpExp366329 : ¬ 366329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366341 : Nat.Prime 366341 := by norm_num
theorem hc1366341 : (K28Cubic.c1 : ZMod 366341) ≠ 0 := by decide
theorem hpExp366341 : ¬ 366341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366347 : Nat.Prime 366347 := by norm_num
theorem hc1366347 : (K28Cubic.c1 : ZMod 366347) ≠ 0 := by decide
theorem hpExp366347 : ¬ 366347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366409 : Nat.Prime 366409 := by norm_num
theorem hc1366409 : (K28Cubic.c1 : ZMod 366409) ≠ 0 := by decide
theorem hpExp366409 : ¬ 366409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366419 : Nat.Prime 366419 := by norm_num
theorem hc1366419 : (K28Cubic.c1 : ZMod 366419) ≠ 0 := by decide
theorem hpExp366419 : ¬ 366419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366437 : Nat.Prime 366437 := by norm_num
theorem hc1366437 : (K28Cubic.c1 : ZMod 366437) ≠ 0 := by decide
theorem hpExp366437 : ¬ 366437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366439 : Nat.Prime 366439 := by norm_num
theorem hc1366439 : (K28Cubic.c1 : ZMod 366439) ≠ 0 := by decide
theorem hpExp366439 : ¬ 366439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366461 : Nat.Prime 366461 := by norm_num
theorem hc1366461 : (K28Cubic.c1 : ZMod 366461) ≠ 0 := by decide
theorem hpExp366461 : ¬ 366461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366479 : Nat.Prime 366479 := by norm_num
theorem hc1366479 : (K28Cubic.c1 : ZMod 366479) ≠ 0 := by decide
theorem hpExp366479 : ¬ 366479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366497 : Nat.Prime 366497 := by norm_num
theorem hc1366497 : (K28Cubic.c1 : ZMod 366497) ≠ 0 := by decide
theorem hpExp366497 : ¬ 366497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366511 : Nat.Prime 366511 := by norm_num
theorem hc1366511 : (K28Cubic.c1 : ZMod 366511) ≠ 0 := by decide
theorem hpExp366511 : ¬ 366511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366517 : Nat.Prime 366517 := by norm_num
theorem hc1366517 : (K28Cubic.c1 : ZMod 366517) ≠ 0 := by decide
theorem hpExp366517 : ¬ 366517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366521 : Nat.Prime 366521 := by norm_num
theorem hc1366521 : (K28Cubic.c1 : ZMod 366521) ≠ 0 := by decide
theorem hpExp366521 : ¬ 366521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366547 : Nat.Prime 366547 := by norm_num
theorem hc1366547 : (K28Cubic.c1 : ZMod 366547) ≠ 0 := by decide
theorem hpExp366547 : ¬ 366547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366593 : Nat.Prime 366593 := by norm_num
theorem hc1366593 : (K28Cubic.c1 : ZMod 366593) ≠ 0 := by decide
theorem hpExp366593 : ¬ 366593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366599 : Nat.Prime 366599 := by norm_num
theorem hc1366599 : (K28Cubic.c1 : ZMod 366599) ≠ 0 := by decide
theorem hpExp366599 : ¬ 366599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366607 : Nat.Prime 366607 := by norm_num
theorem hc1366607 : (K28Cubic.c1 : ZMod 366607) ≠ 0 := by decide
theorem hpExp366607 : ¬ 366607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366631 : Nat.Prime 366631 := by norm_num
theorem hc1366631 : (K28Cubic.c1 : ZMod 366631) ≠ 0 := by decide
theorem hpExp366631 : ¬ 366631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366677 : Nat.Prime 366677 := by norm_num
theorem hc1366677 : (K28Cubic.c1 : ZMod 366677) ≠ 0 := by decide
theorem hpExp366677 : ¬ 366677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366697 : Nat.Prime 366697 := by norm_num
theorem hc1366697 : (K28Cubic.c1 : ZMod 366697) ≠ 0 := by decide
theorem hpExp366697 : ¬ 366697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366701 : Nat.Prime 366701 := by norm_num
theorem hc1366701 : (K28Cubic.c1 : ZMod 366701) ≠ 0 := by decide
theorem hpExp366701 : ¬ 366701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366703 : Nat.Prime 366703 := by norm_num
theorem hc1366703 : (K28Cubic.c1 : ZMod 366703) ≠ 0 := by decide
theorem hpExp366703 : ¬ 366703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366713 : Nat.Prime 366713 := by norm_num
theorem hc1366713 : (K28Cubic.c1 : ZMod 366713) ≠ 0 := by decide
theorem hpExp366713 : ¬ 366713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366721 : Nat.Prime 366721 := by norm_num
theorem hc1366721 : (K28Cubic.c1 : ZMod 366721) ≠ 0 := by decide
theorem hpExp366721 : ¬ 366721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366727 : Nat.Prime 366727 := by norm_num
theorem hc1366727 : (K28Cubic.c1 : ZMod 366727) ≠ 0 := by decide
theorem hpExp366727 : ¬ 366727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp366733 : Nat.Prime 366733 := by norm_num
theorem hc1366733 : (K28Cubic.c1 : ZMod 366733) ≠ 0 := by decide
theorem hpExp366733 : ¬ 366733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 366733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block30976

/-- Raw-root certificates 30976 through 31231; original columns are stored explicitly. -/
def cert30976 : Fin 256 → RootCert := ![
  { original := ⟨30993, by norm_num⟩, p := 363551, hp := Block30976.hp363551, r := 274638, t := 137305, hrt := by decide, hc1 := Block30976.hc1363551, hpExp := Block30976.hpExp363551, ht := by decide },
  { original := ⟨30994, by norm_num⟩, p := 363557, hp := Block30976.hp363557, r := 232557, t := 41274, hrt := by decide, hc1 := Block30976.hc1363557, hpExp := Block30976.hpExp363557, ht := by decide },
  { original := ⟨30995, by norm_num⟩, p := 363563, hp := Block30976.hp363563, r := 144340, t := 59666, hrt := by decide, hc1 := Block30976.hc1363563, hpExp := Block30976.hpExp363563, ht := by decide },
  { original := ⟨30996, by norm_num⟩, p := 363563, hp := Block30976.hp363563, r := 308981, t := 301276, hrt := by decide, hc1 := Block30976.hc1363563, hpExp := Block30976.hpExp363563, ht := by decide },
  { original := ⟨30997, by norm_num⟩, p := 363563, hp := Block30976.hp363563, r := 337869, t := 2621, hrt := by decide, hc1 := Block30976.hc1363563, hpExp := Block30976.hpExp363563, ht := by decide },
  { original := ⟨30998, by norm_num⟩, p := 363569, hp := Block30976.hp363569, r := 315600, t := 354333, hrt := by decide, hc1 := Block30976.hc1363569, hpExp := Block30976.hpExp363569, ht := by decide },
  { original := ⟨30999, by norm_num⟩, p := 363577, hp := Block30976.hp363577, r := 279540, t := 184635, hrt := by decide, hc1 := Block30976.hc1363577, hpExp := Block30976.hpExp363577, ht := by decide },
  { original := ⟨31000, by norm_num⟩, p := 363581, hp := Block30976.hp363581, r := 288839, t := 77257, hrt := by decide, hc1 := Block30976.hc1363581, hpExp := Block30976.hpExp363581, ht := by decide },
  { original := ⟨31001, by norm_num⟩, p := 363589, hp := Block30976.hp363589, r := 70543, t := 133404, hrt := by decide, hc1 := Block30976.hc1363589, hpExp := Block30976.hpExp363589, ht := by decide },
  { original := ⟨31002, by norm_num⟩, p := 363611, hp := Block30976.hp363611, r := 318974, t := 298073, hrt := by decide, hc1 := Block30976.hc1363611, hpExp := Block30976.hpExp363611, ht := by decide },
  { original := ⟨31003, by norm_num⟩, p := 363677, hp := Block30976.hp363677, r := 169618, t := 126880, hrt := by decide, hc1 := Block30976.hc1363677, hpExp := Block30976.hpExp363677, ht := by decide },
  { original := ⟨31004, by norm_num⟩, p := 363683, hp := Block30976.hp363683, r := 153491, t := 267495, hrt := by decide, hc1 := Block30976.hc1363683, hpExp := Block30976.hpExp363683, ht := by decide },
  { original := ⟨31005, by norm_num⟩, p := 363719, hp := Block30976.hp363719, r := 218418, t := 127811, hrt := by decide, hc1 := Block30976.hc1363719, hpExp := Block30976.hpExp363719, ht := by decide },
  { original := ⟨31006, by norm_num⟩, p := 363731, hp := Block30976.hp363731, r := 140367, t := 311659, hrt := by decide, hc1 := Block30976.hc1363731, hpExp := Block30976.hpExp363731, ht := by decide },
  { original := ⟨31007, by norm_num⟩, p := 363731, hp := Block30976.hp363731, r := 187249, t := 212159, hrt := by decide, hc1 := Block30976.hc1363731, hpExp := Block30976.hpExp363731, ht := by decide },
  { original := ⟨31008, by norm_num⟩, p := 363731, hp := Block30976.hp363731, r := 347245, t := 203644, hrt := by decide, hc1 := Block30976.hc1363731, hpExp := Block30976.hpExp363731, ht := by decide },
  { original := ⟨31009, by norm_num⟩, p := 363751, hp := Block30976.hp363751, r := 354156, t := 346762, hrt := by decide, hc1 := Block30976.hc1363751, hpExp := Block30976.hpExp363751, ht := by decide },
  { original := ⟨31010, by norm_num⟩, p := 363761, hp := Block30976.hp363761, r := 219666, t := 93039, hrt := by decide, hc1 := Block30976.hc1363761, hpExp := Block30976.hpExp363761, ht := by decide },
  { original := ⟨31011, by norm_num⟩, p := 363833, hp := Block30976.hp363833, r := 345971, t := 198664, hrt := by decide, hc1 := Block30976.hc1363833, hpExp := Block30976.hpExp363833, ht := by decide },
  { original := ⟨31012, by norm_num⟩, p := 363871, hp := Block30976.hp363871, r := 159804, t := 213515, hrt := by decide, hc1 := Block30976.hc1363871, hpExp := Block30976.hpExp363871, ht := by decide },
  { original := ⟨31013, by norm_num⟩, p := 363887, hp := Block30976.hp363887, r := 24920, t := 99155, hrt := by decide, hc1 := Block30976.hc1363887, hpExp := Block30976.hpExp363887, ht := by decide },
  { original := ⟨31014, by norm_num⟩, p := 363889, hp := Block30976.hp363889, r := 286777, t := 85668, hrt := by decide, hc1 := Block30976.hc1363889, hpExp := Block30976.hpExp363889, ht := by decide },
  { original := ⟨31015, by norm_num⟩, p := 363901, hp := Block30976.hp363901, r := 1944, t := 230616, hrt := by decide, hc1 := Block30976.hc1363901, hpExp := Block30976.hpExp363901, ht := by decide },
  { original := ⟨31016, by norm_num⟩, p := 363917, hp := Block30976.hp363917, r := 306523, t := 295585, hrt := by decide, hc1 := Block30976.hc1363917, hpExp := Block30976.hpExp363917, ht := by decide },
  { original := ⟨31017, by norm_num⟩, p := 363947, hp := Block30976.hp363947, r := 42668, t := 14133, hrt := by decide, hc1 := Block30976.hc1363947, hpExp := Block30976.hpExp363947, ht := by decide },
  { original := ⟨31018, by norm_num⟩, p := 363949, hp := Block30976.hp363949, r := 82260, t := 116224, hrt := by decide, hc1 := Block30976.hc1363949, hpExp := Block30976.hpExp363949, ht := by decide },
  { original := ⟨31019, by norm_num⟩, p := 363977, hp := Block30976.hp363977, r := 6744, t := 259097, hrt := by decide, hc1 := Block30976.hc1363977, hpExp := Block30976.hpExp363977, ht := by decide },
  { original := ⟨31020, by norm_num⟩, p := 363989, hp := Block30976.hp363989, r := 236207, t := 197996, hrt := by decide, hc1 := Block30976.hc1363989, hpExp := Block30976.hpExp363989, ht := by decide },
  { original := ⟨31021, by norm_num⟩, p := 364027, hp := Block30976.hp364027, r := 326740, t := 255183, hrt := by decide, hc1 := Block30976.hc1364027, hpExp := Block30976.hpExp364027, ht := by decide },
  { original := ⟨31022, by norm_num⟩, p := 364031, hp := Block30976.hp364031, r := 208306, t := 97395, hrt := by decide, hc1 := Block30976.hc1364031, hpExp := Block30976.hpExp364031, ht := by decide },
  { original := ⟨31023, by norm_num⟩, p := 364069, hp := Block30976.hp364069, r := 362468, t := 16194, hrt := by decide, hc1 := Block30976.hc1364069, hpExp := Block30976.hpExp364069, ht := by decide },
  { original := ⟨31024, by norm_num⟩, p := 364073, hp := Block30976.hp364073, r := 195200, t := 59077, hrt := by decide, hc1 := Block30976.hc1364073, hpExp := Block30976.hpExp364073, ht := by decide },
  { original := ⟨31025, by norm_num⟩, p := 364073, hp := Block30976.hp364073, r := 209237, t := 29069, hrt := by decide, hc1 := Block30976.hc1364073, hpExp := Block30976.hpExp364073, ht := by decide },
  { original := ⟨31026, by norm_num⟩, p := 364073, hp := Block30976.hp364073, r := 264225, t := 275927, hrt := by decide, hc1 := Block30976.hc1364073, hpExp := Block30976.hpExp364073, ht := by decide },
  { original := ⟨31027, by norm_num⟩, p := 364103, hp := Block30976.hp364103, r := 46053, t := 209641, hrt := by decide, hc1 := Block30976.hc1364103, hpExp := Block30976.hpExp364103, ht := by decide },
  { original := ⟨31028, by norm_num⟩, p := 364127, hp := Block30976.hp364127, r := 107996, t := 211115, hrt := by decide, hc1 := Block30976.hc1364127, hpExp := Block30976.hpExp364127, ht := by decide },
  { original := ⟨31029, by norm_num⟩, p := 364171, hp := Block30976.hp364171, r := 100143, t := 152250, hrt := by decide, hc1 := Block30976.hc1364171, hpExp := Block30976.hpExp364171, ht := by decide },
  { original := ⟨31030, by norm_num⟩, p := 364171, hp := Block30976.hp364171, r := 120962, t := 145738, hrt := by decide, hc1 := Block30976.hc1364171, hpExp := Block30976.hpExp364171, ht := by decide },
  { original := ⟨31031, by norm_num⟩, p := 364171, hp := Block30976.hp364171, r := 358580, t := 66183, hrt := by decide, hc1 := Block30976.hc1364171, hpExp := Block30976.hpExp364171, ht := by decide },
  { original := ⟨31032, by norm_num⟩, p := 364183, hp := Block30976.hp364183, r := 123656, t := 229041, hrt := by decide, hc1 := Block30976.hc1364183, hpExp := Block30976.hpExp364183, ht := by decide },
  { original := ⟨31033, by norm_num⟩, p := 364183, hp := Block30976.hp364183, r := 178322, t := 149542, hrt := by decide, hc1 := Block30976.hc1364183, hpExp := Block30976.hpExp364183, ht := by decide },
  { original := ⟨31034, by norm_num⟩, p := 364183, hp := Block30976.hp364183, r := 285190, t := 349783, hrt := by decide, hc1 := Block30976.hc1364183, hpExp := Block30976.hpExp364183, ht := by decide },
  { original := ⟨31035, by norm_num⟩, p := 364187, hp := Block30976.hp364187, r := 59784, t := 141688, hrt := by decide, hc1 := Block30976.hc1364187, hpExp := Block30976.hpExp364187, ht := by decide },
  { original := ⟨31036, by norm_num⟩, p := 364187, hp := Block30976.hp364187, r := 77673, t := 104418, hrt := by decide, hc1 := Block30976.hc1364187, hpExp := Block30976.hpExp364187, ht := by decide },
  { original := ⟨31037, by norm_num⟩, p := 364187, hp := Block30976.hp364187, r := 95456, t := 118081, hrt := by decide, hc1 := Block30976.hc1364187, hpExp := Block30976.hpExp364187, ht := by decide },
  { original := ⟨31038, by norm_num⟩, p := 364213, hp := Block30976.hp364213, r := 235419, t := 221611, hrt := by decide, hc1 := Block30976.hc1364213, hpExp := Block30976.hpExp364213, ht := by decide },
  { original := ⟨31039, by norm_num⟩, p := 364223, hp := Block30976.hp364223, r := 13969, t := 288456, hrt := by decide, hc1 := Block30976.hc1364223, hpExp := Block30976.hpExp364223, ht := by decide },
  { original := ⟨31040, by norm_num⟩, p := 364223, hp := Block30976.hp364223, r := 99082, t := 297706, hrt := by decide, hc1 := Block30976.hc1364223, hpExp := Block30976.hpExp364223, ht := by decide },
  { original := ⟨31041, by norm_num⟩, p := 364223, hp := Block30976.hp364223, r := 111383, t := 142284, hrt := by decide, hc1 := Block30976.hc1364223, hpExp := Block30976.hpExp364223, ht := by decide },
  { original := ⟨31042, by norm_num⟩, p := 364241, hp := Block30976.hp364241, r := 47462, t := 114702, hrt := by decide, hc1 := Block30976.hc1364241, hpExp := Block30976.hpExp364241, ht := by decide },
  { original := ⟨31043, by norm_num⟩, p := 364267, hp := Block30976.hp364267, r := 84895, t := 71456, hrt := by decide, hc1 := Block30976.hc1364267, hpExp := Block30976.hpExp364267, ht := by decide },
  { original := ⟨31044, by norm_num⟩, p := 364267, hp := Block30976.hp364267, r := 120037, t := 86672, hrt := by decide, hc1 := Block30976.hc1364267, hpExp := Block30976.hpExp364267, ht := by decide },
  { original := ⟨31045, by norm_num⟩, p := 364267, hp := Block30976.hp364267, r := 176328, t := 206139, hrt := by decide, hc1 := Block30976.hc1364267, hpExp := Block30976.hpExp364267, ht := by decide },
  { original := ⟨31046, by norm_num⟩, p := 364271, hp := Block30976.hp364271, r := 127975, t := 255482, hrt := by decide, hc1 := Block30976.hc1364271, hpExp := Block30976.hpExp364271, ht := by decide },
  { original := ⟨31047, by norm_num⟩, p := 364313, hp := Block30976.hp364313, r := 205723, t := 331445, hrt := by decide, hc1 := Block30976.hc1364313, hpExp := Block30976.hpExp364313, ht := by decide },
  { original := ⟨31048, by norm_num⟩, p := 364321, hp := Block30976.hp364321, r := 82149, t := 328303, hrt := by decide, hc1 := Block30976.hc1364321, hpExp := Block30976.hpExp364321, ht := by decide },
  { original := ⟨31049, by norm_num⟩, p := 364333, hp := Block30976.hp364333, r := 95689, t := 299504, hrt := by decide, hc1 := Block30976.hc1364333, hpExp := Block30976.hpExp364333, ht := by decide },
  { original := ⟨31050, by norm_num⟩, p := 364349, hp := Block30976.hp364349, r := 253451, t := 138382, hrt := by decide, hc1 := Block30976.hc1364349, hpExp := Block30976.hpExp364349, ht := by decide },
  { original := ⟨31051, by norm_num⟩, p := 364373, hp := Block30976.hp364373, r := 131824, t := 138638, hrt := by decide, hc1 := Block30976.hc1364373, hpExp := Block30976.hpExp364373, ht := by decide },
  { original := ⟨31052, by norm_num⟩, p := 364379, hp := Block30976.hp364379, r := 36223, t := 68640, hrt := by decide, hc1 := Block30976.hc1364379, hpExp := Block30976.hpExp364379, ht := by decide },
  { original := ⟨31053, by norm_num⟩, p := 364379, hp := Block30976.hp364379, r := 308946, t := 289383, hrt := by decide, hc1 := Block30976.hc1364379, hpExp := Block30976.hpExp364379, ht := by decide },
  { original := ⟨31054, by norm_num⟩, p := 364379, hp := Block30976.hp364379, r := 351573, t := 6356, hrt := by decide, hc1 := Block30976.hc1364379, hpExp := Block30976.hpExp364379, ht := by decide },
  { original := ⟨31055, by norm_num⟩, p := 364411, hp := Block30976.hp364411, r := 77228, t := 159315, hrt := by decide, hc1 := Block30976.hc1364411, hpExp := Block30976.hpExp364411, ht := by decide },
  { original := ⟨31056, by norm_num⟩, p := 364411, hp := Block30976.hp364411, r := 232592, t := 314718, hrt := by decide, hc1 := Block30976.hc1364411, hpExp := Block30976.hpExp364411, ht := by decide },
  { original := ⟨31057, by norm_num⟩, p := 364411, hp := Block30976.hp364411, r := 294275, t := 254789, hrt := by decide, hc1 := Block30976.hc1364411, hpExp := Block30976.hpExp364411, ht := by decide },
  { original := ⟨31058, by norm_num⟩, p := 364417, hp := Block30976.hp364417, r := 183405, t := 121499, hrt := by decide, hc1 := Block30976.hc1364417, hpExp := Block30976.hpExp364417, ht := by decide },
  { original := ⟨31059, by norm_num⟩, p := 364423, hp := Block30976.hp364423, r := 15285, t := 142042, hrt := by decide, hc1 := Block30976.hc1364423, hpExp := Block30976.hpExp364423, ht := by decide },
  { original := ⟨31060, by norm_num⟩, p := 364433, hp := Block30976.hp364433, r := 167192, t := 90913, hrt := by decide, hc1 := Block30976.hc1364433, hpExp := Block30976.hpExp364433, ht := by decide },
  { original := ⟨31061, by norm_num⟩, p := 364447, hp := Block30976.hp364447, r := 260939, t := 197914, hrt := by decide, hc1 := Block30976.hc1364447, hpExp := Block30976.hpExp364447, ht := by decide },
  { original := ⟨31062, by norm_num⟩, p := 364459, hp := Block30976.hp364459, r := 81137, t := 271215, hrt := by decide, hc1 := Block30976.hc1364459, hpExp := Block30976.hpExp364459, ht := by decide },
  { original := ⟨31063, by norm_num⟩, p := 364471, hp := Block30976.hp364471, r := 80350, t := 74153, hrt := by decide, hc1 := Block30976.hc1364471, hpExp := Block30976.hpExp364471, ht := by decide },
  { original := ⟨31064, by norm_num⟩, p := 364499, hp := Block30976.hp364499, r := 182314, t := 850, hrt := by decide, hc1 := Block30976.hc1364499, hpExp := Block30976.hpExp364499, ht := by decide },
  { original := ⟨31065, by norm_num⟩, p := 364537, hp := Block30976.hp364537, r := 106528, t := 166511, hrt := by decide, hc1 := Block30976.hc1364537, hpExp := Block30976.hpExp364537, ht := by decide },
  { original := ⟨31066, by norm_num⟩, p := 364541, hp := Block30976.hp364541, r := 209728, t := 221528, hrt := by decide, hc1 := Block30976.hc1364541, hpExp := Block30976.hpExp364541, ht := by decide },
  { original := ⟨31067, by norm_num⟩, p := 364543, hp := Block30976.hp364543, r := 316229, t := 141522, hrt := by decide, hc1 := Block30976.hc1364543, hpExp := Block30976.hpExp364543, ht := by decide },
  { original := ⟨31068, by norm_num⟩, p := 364571, hp := Block30976.hp364571, r := 228725, t := 124182, hrt := by decide, hc1 := Block30976.hc1364571, hpExp := Block30976.hpExp364571, ht := by decide },
  { original := ⟨31069, by norm_num⟩, p := 364601, hp := Block30976.hp364601, r := 46222, t := 139236, hrt := by decide, hc1 := Block30976.hc1364601, hpExp := Block30976.hpExp364601, ht := by decide },
  { original := ⟨31070, by norm_num⟩, p := 364601, hp := Block30976.hp364601, r := 185466, t := 295474, hrt := by decide, hc1 := Block30976.hc1364601, hpExp := Block30976.hpExp364601, ht := by decide },
  { original := ⟨31071, by norm_num⟩, p := 364601, hp := Block30976.hp364601, r := 268592, t := 294492, hrt := by decide, hc1 := Block30976.hc1364601, hpExp := Block30976.hpExp364601, ht := by decide },
  { original := ⟨31072, by norm_num⟩, p := 364607, hp := Block30976.hp364607, r := 29134, t := 166505, hrt := by decide, hc1 := Block30976.hc1364607, hpExp := Block30976.hpExp364607, ht := by decide },
  { original := ⟨31073, by norm_num⟩, p := 364627, hp := Block30976.hp364627, r := 229525, t := 195333, hrt := by decide, hc1 := Block30976.hc1364627, hpExp := Block30976.hpExp364627, ht := by decide },
  { original := ⟨31074, by norm_num⟩, p := 364643, hp := Block30976.hp364643, r := 31534, t := 271657, hrt := by decide, hc1 := Block30976.hc1364643, hpExp := Block30976.hpExp364643, ht := by decide },
  { original := ⟨31075, by norm_num⟩, p := 364643, hp := Block30976.hp364643, r := 219236, t := 343184, hrt := by decide, hc1 := Block30976.hc1364643, hpExp := Block30976.hpExp364643, ht := by decide },
  { original := ⟨31076, by norm_num⟩, p := 364643, hp := Block30976.hp364643, r := 219513, t := 114445, hrt := by decide, hc1 := Block30976.hc1364643, hpExp := Block30976.hpExp364643, ht := by decide },
  { original := ⟨31077, by norm_num⟩, p := 364657, hp := Block30976.hp364657, r := 772, t := 96831, hrt := by decide, hc1 := Block30976.hc1364657, hpExp := Block30976.hpExp364657, ht := by decide },
  { original := ⟨31078, by norm_num⟩, p := 364669, hp := Block30976.hp364669, r := 68252, t := 327371, hrt := by decide, hc1 := Block30976.hc1364669, hpExp := Block30976.hpExp364669, ht := by decide },
  { original := ⟨31079, by norm_num⟩, p := 364687, hp := Block30976.hp364687, r := 355933, t := 69151, hrt := by decide, hc1 := Block30976.hc1364687, hpExp := Block30976.hpExp364687, ht := by decide },
  { original := ⟨31080, by norm_num⟩, p := 364699, hp := Block30976.hp364699, r := 344207, t := 284308, hrt := by decide, hc1 := Block30976.hc1364699, hpExp := Block30976.hpExp364699, ht := by decide },
  { original := ⟨31081, by norm_num⟩, p := 364739, hp := Block30976.hp364739, r := 73629, t := 262304, hrt := by decide, hc1 := Block30976.hc1364739, hpExp := Block30976.hpExp364739, ht := by decide },
  { original := ⟨31082, by norm_num⟩, p := 364747, hp := Block30976.hp364747, r := 255042, t := 236868, hrt := by decide, hc1 := Block30976.hc1364747, hpExp := Block30976.hpExp364747, ht := by decide },
  { original := ⟨31083, by norm_num⟩, p := 364753, hp := Block30976.hp364753, r := 32736, t := 249863, hrt := by decide, hc1 := Block30976.hc1364753, hpExp := Block30976.hpExp364753, ht := by decide },
  { original := ⟨31084, by norm_num⟩, p := 364759, hp := Block30976.hp364759, r := 336179, t := 114224, hrt := by decide, hc1 := Block30976.hc1364759, hpExp := Block30976.hpExp364759, ht := by decide },
  { original := ⟨31085, by norm_num⟩, p := 364829, hp := Block30976.hp364829, r := 99953, t := 232444, hrt := by decide, hc1 := Block30976.hc1364829, hpExp := Block30976.hpExp364829, ht := by decide },
  { original := ⟨31086, by norm_num⟩, p := 364829, hp := Block30976.hp364829, r := 168044, t := 254933, hrt := by decide, hc1 := Block30976.hc1364829, hpExp := Block30976.hpExp364829, ht := by decide },
  { original := ⟨31087, by norm_num⟩, p := 364829, hp := Block30976.hp364829, r := 170488, t := 242281, hrt := by decide, hc1 := Block30976.hc1364829, hpExp := Block30976.hpExp364829, ht := by decide },
  { original := ⟨31088, by norm_num⟩, p := 364873, hp := Block30976.hp364873, r := 204266, t := 202666, hrt := by decide, hc1 := Block30976.hc1364873, hpExp := Block30976.hpExp364873, ht := by decide },
  { original := ⟨31089, by norm_num⟩, p := 364879, hp := Block30976.hp364879, r := 216702, t := 15832, hrt := by decide, hc1 := Block30976.hc1364879, hpExp := Block30976.hpExp364879, ht := by decide },
  { original := ⟨31090, by norm_num⟩, p := 364883, hp := Block30976.hp364883, r := 86493, t := 322292, hrt := by decide, hc1 := Block30976.hc1364883, hpExp := Block30976.hpExp364883, ht := by decide },
  { original := ⟨31091, by norm_num⟩, p := 364883, hp := Block30976.hp364883, r := 207261, t := 151513, hrt := by decide, hc1 := Block30976.hc1364883, hpExp := Block30976.hpExp364883, ht := by decide },
  { original := ⟨31092, by norm_num⟩, p := 364883, hp := Block30976.hp364883, r := 312836, t := 255961, hrt := by decide, hc1 := Block30976.hc1364883, hpExp := Block30976.hpExp364883, ht := by decide },
  { original := ⟨31093, by norm_num⟩, p := 364891, hp := Block30976.hp364891, r := 54892, t := 26204, hrt := by decide, hc1 := Block30976.hc1364891, hpExp := Block30976.hpExp364891, ht := by decide },
  { original := ⟨31094, by norm_num⟩, p := 364891, hp := Block30976.hp364891, r := 156616, t := 103384, hrt := by decide, hc1 := Block30976.hc1364891, hpExp := Block30976.hpExp364891, ht := by decide },
  { original := ⟨31095, by norm_num⟩, p := 364891, hp := Block30976.hp364891, r := 364451, t := 235303, hrt := by decide, hc1 := Block30976.hc1364891, hpExp := Block30976.hpExp364891, ht := by decide },
  { original := ⟨31096, by norm_num⟩, p := 364909, hp := Block30976.hp364909, r := 91267, t := 196653, hrt := by decide, hc1 := Block30976.hc1364909, hpExp := Block30976.hpExp364909, ht := by decide },
  { original := ⟨31097, by norm_num⟩, p := 364919, hp := Block30976.hp364919, r := 316402, t := 88665, hrt := by decide, hc1 := Block30976.hc1364919, hpExp := Block30976.hpExp364919, ht := by decide },
  { original := ⟨31098, by norm_num⟩, p := 364961, hp := Block30976.hp364961, r := 147741, t := 81943, hrt := by decide, hc1 := Block30976.hc1364961, hpExp := Block30976.hpExp364961, ht := by decide },
  { original := ⟨31099, by norm_num⟩, p := 364993, hp := Block30976.hp364993, r := 49434, t := 308323, hrt := by decide, hc1 := Block30976.hc1364993, hpExp := Block30976.hpExp364993, ht := by decide },
  { original := ⟨31100, by norm_num⟩, p := 365003, hp := Block30976.hp365003, r := 140064, t := 117991, hrt := by decide, hc1 := Block30976.hc1365003, hpExp := Block30976.hpExp365003, ht := by decide },
  { original := ⟨31101, by norm_num⟩, p := 365017, hp := Block30976.hp365017, r := 80241, t := 183621, hrt := by decide, hc1 := Block30976.hc1365017, hpExp := Block30976.hpExp365017, ht := by decide },
  { original := ⟨31102, by norm_num⟩, p := 365017, hp := Block30976.hp365017, r := 295412, t := 145606, hrt := by decide, hc1 := Block30976.hc1365017, hpExp := Block30976.hpExp365017, ht := by decide },
  { original := ⟨31103, by norm_num⟩, p := 365017, hp := Block30976.hp365017, r := 355055, t := 35790, hrt := by decide, hc1 := Block30976.hc1365017, hpExp := Block30976.hpExp365017, ht := by decide },
  { original := ⟨31104, by norm_num⟩, p := 365021, hp := Block30976.hp365021, r := 54505, t := 165796, hrt := by decide, hc1 := Block30976.hc1365021, hpExp := Block30976.hpExp365021, ht := by decide },
  { original := ⟨31105, by norm_num⟩, p := 365021, hp := Block30976.hp365021, r := 125639, t := 91174, hrt := by decide, hc1 := Block30976.hc1365021, hpExp := Block30976.hpExp365021, ht := by decide },
  { original := ⟨31106, by norm_num⟩, p := 365021, hp := Block30976.hp365021, r := 178542, t := 108051, hrt := by decide, hc1 := Block30976.hc1365021, hpExp := Block30976.hpExp365021, ht := by decide },
  { original := ⟨31107, by norm_num⟩, p := 365039, hp := Block30976.hp365039, r := 47355, t := 113324, hrt := by decide, hc1 := Block30976.hc1365039, hpExp := Block30976.hpExp365039, ht := by decide },
  { original := ⟨31108, by norm_num⟩, p := 365039, hp := Block30976.hp365039, r := 184613, t := 67551, hrt := by decide, hc1 := Block30976.hc1365039, hpExp := Block30976.hpExp365039, ht := by decide },
  { original := ⟨31109, by norm_num⟩, p := 365039, hp := Block30976.hp365039, r := 284264, t := 184164, hrt := by decide, hc1 := Block30976.hc1365039, hpExp := Block30976.hpExp365039, ht := by decide },
  { original := ⟨31110, by norm_num⟩, p := 365063, hp := Block30976.hp365063, r := 165208, t := 45489, hrt := by decide, hc1 := Block30976.hc1365063, hpExp := Block30976.hpExp365063, ht := by decide },
  { original := ⟨31111, by norm_num⟩, p := 365063, hp := Block30976.hp365063, r := 220091, t := 37657, hrt := by decide, hc1 := Block30976.hc1365063, hpExp := Block30976.hpExp365063, ht := by decide },
  { original := ⟨31112, by norm_num⟩, p := 365063, hp := Block30976.hp365063, r := 321254, t := 281917, hrt := by decide, hc1 := Block30976.hc1365063, hpExp := Block30976.hpExp365063, ht := by decide },
  { original := ⟨31113, by norm_num⟩, p := 365069, hp := Block30976.hp365069, r := 303033, t := 178809, hrt := by decide, hc1 := Block30976.hc1365069, hpExp := Block30976.hpExp365069, ht := by decide },
  { original := ⟨31114, by norm_num⟩, p := 365089, hp := Block30976.hp365089, r := 109238, t := 188952, hrt := by decide, hc1 := Block30976.hc1365089, hpExp := Block30976.hpExp365089, ht := by decide },
  { original := ⟨31115, by norm_num⟩, p := 365089, hp := Block30976.hp365089, r := 229249, t := 186956, hrt := by decide, hc1 := Block30976.hc1365089, hpExp := Block30976.hpExp365089, ht := by decide },
  { original := ⟨31116, by norm_num⟩, p := 365089, hp := Block30976.hp365089, r := 281749, t := 354270, hrt := by decide, hc1 := Block30976.hc1365089, hpExp := Block30976.hpExp365089, ht := by decide },
  { original := ⟨31117, by norm_num⟩, p := 365107, hp := Block30976.hp365107, r := 216233, t := 324648, hrt := by decide, hc1 := Block30976.hc1365107, hpExp := Block30976.hpExp365107, ht := by decide },
  { original := ⟨31118, by norm_num⟩, p := 365129, hp := Block30976.hp365129, r := 84228, t := 142673, hrt := by decide, hc1 := Block30976.hc1365129, hpExp := Block30976.hpExp365129, ht := by decide },
  { original := ⟨31119, by norm_num⟩, p := 365129, hp := Block30976.hp365129, r := 151147, t := 33622, hrt := by decide, hc1 := Block30976.hc1365129, hpExp := Block30976.hpExp365129, ht := by decide },
  { original := ⟨31120, by norm_num⟩, p := 365129, hp := Block30976.hp365129, r := 338744, t := 188834, hrt := by decide, hc1 := Block30976.hc1365129, hpExp := Block30976.hpExp365129, ht := by decide },
  { original := ⟨31121, by norm_num⟩, p := 365147, hp := Block30976.hp365147, r := 58881, t := 173736, hrt := by decide, hc1 := Block30976.hc1365147, hpExp := Block30976.hpExp365147, ht := by decide },
  { original := ⟨31122, by norm_num⟩, p := 365159, hp := Block30976.hp365159, r := 62088, t := 268115, hrt := by decide, hc1 := Block30976.hc1365159, hpExp := Block30976.hpExp365159, ht := by decide },
  { original := ⟨31123, by norm_num⟩, p := 365159, hp := Block30976.hp365159, r := 215237, t := 27536, hrt := by decide, hc1 := Block30976.hc1365159, hpExp := Block30976.hpExp365159, ht := by decide },
  { original := ⟨31124, by norm_num⟩, p := 365159, hp := Block30976.hp365159, r := 302500, t := 69508, hrt := by decide, hc1 := Block30976.hc1365159, hpExp := Block30976.hpExp365159, ht := by decide },
  { original := ⟨31125, by norm_num⟩, p := 365173, hp := Block30976.hp365173, r := 182685, t := 113333, hrt := by decide, hc1 := Block30976.hc1365173, hpExp := Block30976.hpExp365173, ht := by decide },
  { original := ⟨31126, by norm_num⟩, p := 365201, hp := Block30976.hp365201, r := 248517, t := 22243, hrt := by decide, hc1 := Block30976.hc1365201, hpExp := Block30976.hpExp365201, ht := by decide },
  { original := ⟨31127, by norm_num⟩, p := 365231, hp := Block30976.hp365231, r := 141675, t := 22541, hrt := by decide, hc1 := Block30976.hc1365231, hpExp := Block30976.hpExp365231, ht := by decide },
  { original := ⟨31128, by norm_num⟩, p := 365249, hp := Block30976.hp365249, r := 276274, t := 15738, hrt := by decide, hc1 := Block30976.hc1365249, hpExp := Block30976.hpExp365249, ht := by decide },
  { original := ⟨31129, by norm_num⟩, p := 365251, hp := Block30976.hp365251, r := 30281, t := 21648, hrt := by decide, hc1 := Block30976.hc1365251, hpExp := Block30976.hpExp365251, ht := by decide },
  { original := ⟨31130, by norm_num⟩, p := 365257, hp := Block30976.hp365257, r := 114480, t := 178616, hrt := by decide, hc1 := Block30976.hc1365257, hpExp := Block30976.hpExp365257, ht := by decide },
  { original := ⟨31131, by norm_num⟩, p := 365291, hp := Block30976.hp365291, r := 355893, t := 106467, hrt := by decide, hc1 := Block30976.hc1365291, hpExp := Block30976.hpExp365291, ht := by decide },
  { original := ⟨31132, by norm_num⟩, p := 365293, hp := Block30976.hp365293, r := 335499, t := 195328, hrt := by decide, hc1 := Block30976.hc1365293, hpExp := Block30976.hpExp365293, ht := by decide },
  { original := ⟨31133, by norm_num⟩, p := 365297, hp := Block30976.hp365297, r := 85628, t := 351251, hrt := by decide, hc1 := Block30976.hc1365297, hpExp := Block30976.hpExp365297, ht := by decide },
  { original := ⟨31134, by norm_num⟩, p := 365297, hp := Block30976.hp365297, r := 160381, t := 264273, hrt := by decide, hc1 := Block30976.hc1365297, hpExp := Block30976.hpExp365297, ht := by decide },
  { original := ⟨31135, by norm_num⟩, p := 365297, hp := Block30976.hp365297, r := 250810, t := 115070, hrt := by decide, hc1 := Block30976.hc1365297, hpExp := Block30976.hpExp365297, ht := by decide },
  { original := ⟨31136, by norm_num⟩, p := 365333, hp := Block30976.hp365333, r := 323942, t := 59539, hrt := by decide, hc1 := Block30976.hc1365333, hpExp := Block30976.hpExp365333, ht := by decide },
  { original := ⟨31137, by norm_num⟩, p := 365357, hp := Block30976.hp365357, r := 88572, t := 149740, hrt := by decide, hc1 := Block30976.hc1365357, hpExp := Block30976.hpExp365357, ht := by decide },
  { original := ⟨31138, by norm_num⟩, p := 365357, hp := Block30976.hp365357, r := 217444, t := 57469, hrt := by decide, hc1 := Block30976.hc1365357, hpExp := Block30976.hpExp365357, ht := by decide },
  { original := ⟨31139, by norm_num⟩, p := 365357, hp := Block30976.hp365357, r := 230521, t := 158148, hrt := by decide, hc1 := Block30976.hc1365357, hpExp := Block30976.hpExp365357, ht := by decide },
  { original := ⟨31140, by norm_num⟩, p := 365369, hp := Block30976.hp365369, r := 5044, t := 9184, hrt := by decide, hc1 := Block30976.hc1365369, hpExp := Block30976.hpExp365369, ht := by decide },
  { original := ⟨31141, by norm_num⟩, p := 365369, hp := Block30976.hp365369, r := 122148, t := 204399, hrt := by decide, hc1 := Block30976.hc1365369, hpExp := Block30976.hpExp365369, ht := by decide },
  { original := ⟨31142, by norm_num⟩, p := 365369, hp := Block30976.hp365369, r := 354688, t := 151786, hrt := by decide, hc1 := Block30976.hc1365369, hpExp := Block30976.hpExp365369, ht := by decide },
  { original := ⟨31143, by norm_num⟩, p := 365413, hp := Block30976.hp365413, r := 92044, t := 345232, hrt := by decide, hc1 := Block30976.hc1365413, hpExp := Block30976.hpExp365413, ht := by decide },
  { original := ⟨31144, by norm_num⟩, p := 365461, hp := Block30976.hp365461, r := 184494, t := 163286, hrt := by decide, hc1 := Block30976.hc1365461, hpExp := Block30976.hpExp365461, ht := by decide },
  { original := ⟨31145, by norm_num⟩, p := 365467, hp := Block30976.hp365467, r := 13137, t := 243456, hrt := by decide, hc1 := Block30976.hc1365467, hpExp := Block30976.hpExp365467, ht := by decide },
  { original := ⟨31146, by norm_num⟩, p := 365473, hp := Block30976.hp365473, r := 287231, t := 153120, hrt := by decide, hc1 := Block30976.hc1365473, hpExp := Block30976.hpExp365473, ht := by decide },
  { original := ⟨31147, by norm_num⟩, p := 365479, hp := Block30976.hp365479, r := 162271, t := 223390, hrt := by decide, hc1 := Block30976.hc1365479, hpExp := Block30976.hpExp365479, ht := by decide },
  { original := ⟨31148, by norm_num⟩, p := 365507, hp := Block30976.hp365507, r := 290001, t := 97987, hrt := by decide, hc1 := Block30976.hc1365507, hpExp := Block30976.hpExp365507, ht := by decide },
  { original := ⟨31149, by norm_num⟩, p := 365513, hp := Block30976.hp365513, r := 44319, t := 345262, hrt := by decide, hc1 := Block30976.hc1365513, hpExp := Block30976.hpExp365513, ht := by decide },
  { original := ⟨31150, by norm_num⟩, p := 365527, hp := Block30976.hp365527, r := 192594, t := 320437, hrt := by decide, hc1 := Block30976.hc1365527, hpExp := Block30976.hpExp365527, ht := by decide },
  { original := ⟨31151, by norm_num⟩, p := 365531, hp := Block30976.hp365531, r := 313690, t := 142259, hrt := by decide, hc1 := Block30976.hc1365531, hpExp := Block30976.hpExp365531, ht := by decide },
  { original := ⟨31152, by norm_num⟩, p := 365557, hp := Block30976.hp365557, r := 212057, t := 131849, hrt := by decide, hc1 := Block30976.hc1365557, hpExp := Block30976.hpExp365557, ht := by decide },
  { original := ⟨31153, by norm_num⟩, p := 365569, hp := Block30976.hp365569, r := 254370, t := 211656, hrt := by decide, hc1 := Block30976.hc1365569, hpExp := Block30976.hpExp365569, ht := by decide },
  { original := ⟨31154, by norm_num⟩, p := 365591, hp := Block30976.hp365591, r := 142433, t := 116531, hrt := by decide, hc1 := Block30976.hc1365591, hpExp := Block30976.hpExp365591, ht := by decide },
  { original := ⟨31155, by norm_num⟩, p := 365591, hp := Block30976.hp365591, r := 218837, t := 78718, hrt := by decide, hc1 := Block30976.hc1365591, hpExp := Block30976.hpExp365591, ht := by decide },
  { original := ⟨31156, by norm_num⟩, p := 365591, hp := Block30976.hp365591, r := 286397, t := 170342, hrt := by decide, hc1 := Block30976.hc1365591, hpExp := Block30976.hpExp365591, ht := by decide },
  { original := ⟨31157, by norm_num⟩, p := 365639, hp := Block30976.hp365639, r := 154708, t := 117479, hrt := by decide, hc1 := Block30976.hc1365639, hpExp := Block30976.hpExp365639, ht := by decide },
  { original := ⟨31158, by norm_num⟩, p := 365641, hp := Block30976.hp365641, r := 234735, t := 272022, hrt := by decide, hc1 := Block30976.hc1365641, hpExp := Block30976.hpExp365641, ht := by decide },
  { original := ⟨31159, by norm_num⟩, p := 365683, hp := Block30976.hp365683, r := 46024, t := 146838, hrt := by decide, hc1 := Block30976.hc1365683, hpExp := Block30976.hpExp365683, ht := by decide },
  { original := ⟨31160, by norm_num⟩, p := 365689, hp := Block30976.hp365689, r := 29453, t := 94388, hrt := by decide, hc1 := Block30976.hc1365689, hpExp := Block30976.hpExp365689, ht := by decide },
  { original := ⟨31161, by norm_num⟩, p := 365699, hp := Block30976.hp365699, r := 26629, t := 280258, hrt := by decide, hc1 := Block30976.hc1365699, hpExp := Block30976.hpExp365699, ht := by decide },
  { original := ⟨31162, by norm_num⟩, p := 365747, hp := Block30976.hp365747, r := 16421, t := 103133, hrt := by decide, hc1 := Block30976.hc1365747, hpExp := Block30976.hpExp365747, ht := by decide },
  { original := ⟨31163, by norm_num⟩, p := 365749, hp := Block30976.hp365749, r := 104392, t := 244380, hrt := by decide, hc1 := Block30976.hc1365749, hpExp := Block30976.hpExp365749, ht := by decide },
  { original := ⟨31164, by norm_num⟩, p := 365759, hp := Block30976.hp365759, r := 227252, t := 231547, hrt := by decide, hc1 := Block30976.hc1365759, hpExp := Block30976.hpExp365759, ht := by decide },
  { original := ⟨31165, by norm_num⟩, p := 365779, hp := Block30976.hp365779, r := 131474, t := 182157, hrt := by decide, hc1 := Block30976.hc1365779, hpExp := Block30976.hpExp365779, ht := by decide },
  { original := ⟨31166, by norm_num⟩, p := 365779, hp := Block30976.hp365779, r := 189567, t := 81286, hrt := by decide, hc1 := Block30976.hc1365779, hpExp := Block30976.hpExp365779, ht := by decide },
  { original := ⟨31167, by norm_num⟩, p := 365779, hp := Block30976.hp365779, r := 271758, t := 102336, hrt := by decide, hc1 := Block30976.hc1365779, hpExp := Block30976.hpExp365779, ht := by decide },
  { original := ⟨31168, by norm_num⟩, p := 365791, hp := Block30976.hp365791, r := 364966, t := 280012, hrt := by decide, hc1 := Block30976.hc1365791, hpExp := Block30976.hpExp365791, ht := by decide },
  { original := ⟨31169, by norm_num⟩, p := 365809, hp := Block30976.hp365809, r := 58970, t := 347930, hrt := by decide, hc1 := Block30976.hc1365809, hpExp := Block30976.hpExp365809, ht := by decide },
  { original := ⟨31170, by norm_num⟩, p := 365837, hp := Block30976.hp365837, r := 94084, t := 218323, hrt := by decide, hc1 := Block30976.hc1365837, hpExp := Block30976.hpExp365837, ht := by decide },
  { original := ⟨31171, by norm_num⟩, p := 365837, hp := Block30976.hp365837, r := 146106, t := 234864, hrt := by decide, hc1 := Block30976.hc1365837, hpExp := Block30976.hpExp365837, ht := by decide },
  { original := ⟨31172, by norm_num⟩, p := 365837, hp := Block30976.hp365837, r := 223785, t := 278487, hrt := by decide, hc1 := Block30976.hc1365837, hpExp := Block30976.hpExp365837, ht := by decide },
  { original := ⟨31173, by norm_num⟩, p := 365839, hp := Block30976.hp365839, r := 149056, t := 244008, hrt := by decide, hc1 := Block30976.hc1365839, hpExp := Block30976.hpExp365839, ht := by decide },
  { original := ⟨31174, by norm_num⟩, p := 365933, hp := Block30976.hp365933, r := 212328, t := 227383, hrt := by decide, hc1 := Block30976.hc1365933, hpExp := Block30976.hpExp365933, ht := by decide },
  { original := ⟨31175, by norm_num⟩, p := 365941, hp := Block30976.hp365941, r := 101311, t := 237276, hrt := by decide, hc1 := Block30976.hc1365941, hpExp := Block30976.hpExp365941, ht := by decide },
  { original := ⟨31176, by norm_num⟩, p := 365941, hp := Block30976.hp365941, r := 211892, t := 348706, hrt := by decide, hc1 := Block30976.hc1365941, hpExp := Block30976.hpExp365941, ht := by decide },
  { original := ⟨31177, by norm_num⟩, p := 365941, hp := Block30976.hp365941, r := 248350, t := 145900, hrt := by decide, hc1 := Block30976.hc1365941, hpExp := Block30976.hpExp365941, ht := by decide },
  { original := ⟨31178, by norm_num⟩, p := 365969, hp := Block30976.hp365969, r := 152718, t := 80855, hrt := by decide, hc1 := Block30976.hc1365969, hpExp := Block30976.hpExp365969, ht := by decide },
  { original := ⟨31179, by norm_num⟩, p := 365983, hp := Block30976.hp365983, r := 125161, t := 237044, hrt := by decide, hc1 := Block30976.hc1365983, hpExp := Block30976.hpExp365983, ht := by decide },
  { original := ⟨31180, by norm_num⟩, p := 366013, hp := Block30976.hp366013, r := 57067, t := 88886, hrt := by decide, hc1 := Block30976.hc1366013, hpExp := Block30976.hpExp366013, ht := by decide },
  { original := ⟨31181, by norm_num⟩, p := 366019, hp := Block30976.hp366019, r := 328051, t := 185144, hrt := by decide, hc1 := Block30976.hc1366019, hpExp := Block30976.hpExp366019, ht := by decide },
  { original := ⟨31182, by norm_num⟩, p := 366031, hp := Block30976.hp366031, r := 349766, t := 112295, hrt := by decide, hc1 := Block30976.hc1366031, hpExp := Block30976.hpExp366031, ht := by decide },
  { original := ⟨31183, by norm_num⟩, p := 366077, hp := Block30976.hp366077, r := 88095, t := 258675, hrt := by decide, hc1 := Block30976.hc1366077, hpExp := Block30976.hpExp366077, ht := by decide },
  { original := ⟨31184, by norm_num⟩, p := 366097, hp := Block30976.hp366097, r := 25804, t := 361407, hrt := by decide, hc1 := Block30976.hc1366097, hpExp := Block30976.hpExp366097, ht := by decide },
  { original := ⟨31185, by norm_num⟩, p := 366127, hp := Block30976.hp366127, r := 296291, t := 84231, hrt := by decide, hc1 := Block30976.hc1366127, hpExp := Block30976.hpExp366127, ht := by decide },
  { original := ⟨31186, by norm_num⟩, p := 366161, hp := Block30976.hp366161, r := 274739, t := 146920, hrt := by decide, hc1 := Block30976.hc1366161, hpExp := Block30976.hpExp366161, ht := by decide },
  { original := ⟨31187, by norm_num⟩, p := 366173, hp := Block30976.hp366173, r := 38031, t := 200243, hrt := by decide, hc1 := Block30976.hc1366173, hpExp := Block30976.hpExp366173, ht := by decide },
  { original := ⟨31188, by norm_num⟩, p := 366193, hp := Block30976.hp366193, r := 185898, t := 329775, hrt := by decide, hc1 := Block30976.hc1366193, hpExp := Block30976.hpExp366193, ht := by decide },
  { original := ⟨31189, by norm_num⟩, p := 366193, hp := Block30976.hp366193, r := 260759, t := 52150, hrt := by decide, hc1 := Block30976.hc1366193, hpExp := Block30976.hpExp366193, ht := by decide },
  { original := ⟨31190, by norm_num⟩, p := 366193, hp := Block30976.hp366193, r := 292202, t := 350461, hrt := by decide, hc1 := Block30976.hc1366193, hpExp := Block30976.hpExp366193, ht := by decide },
  { original := ⟨31191, by norm_num⟩, p := 366199, hp := Block30976.hp366199, r := 342072, t := 348662, hrt := by decide, hc1 := Block30976.hc1366199, hpExp := Block30976.hpExp366199, ht := by decide },
  { original := ⟨31192, by norm_num⟩, p := 366211, hp := Block30976.hp366211, r := 131322, t := 40119, hrt := by decide, hc1 := Block30976.hc1366211, hpExp := Block30976.hpExp366211, ht := by decide },
  { original := ⟨31193, by norm_num⟩, p := 366217, hp := Block30976.hp366217, r := 141406, t := 54075, hrt := by decide, hc1 := Block30976.hc1366217, hpExp := Block30976.hpExp366217, ht := by decide },
  { original := ⟨31194, by norm_num⟩, p := 366227, hp := Block30976.hp366227, r := 200929, t := 118704, hrt := by decide, hc1 := Block30976.hc1366227, hpExp := Block30976.hpExp366227, ht := by decide },
  { original := ⟨31195, by norm_num⟩, p := 366239, hp := Block30976.hp366239, r := 103011, t := 342167, hrt := by decide, hc1 := Block30976.hc1366239, hpExp := Block30976.hpExp366239, ht := by decide },
  { original := ⟨31196, by norm_num⟩, p := 366239, hp := Block30976.hp366239, r := 178400, t := 253782, hrt := by decide, hc1 := Block30976.hc1366239, hpExp := Block30976.hpExp366239, ht := by decide },
  { original := ⟨31197, by norm_num⟩, p := 366239, hp := Block30976.hp366239, r := 356964, t := 136529, hrt := by decide, hc1 := Block30976.hc1366239, hpExp := Block30976.hpExp366239, ht := by decide },
  { original := ⟨31198, by norm_num⟩, p := 366259, hp := Block30976.hp366259, r := 65687, t := 263091, hrt := by decide, hc1 := Block30976.hc1366259, hpExp := Block30976.hpExp366259, ht := by decide },
  { original := ⟨31199, by norm_num⟩, p := 366259, hp := Block30976.hp366259, r := 221143, t := 254869, hrt := by decide, hc1 := Block30976.hc1366259, hpExp := Block30976.hpExp366259, ht := by decide },
  { original := ⟨31200, by norm_num⟩, p := 366259, hp := Block30976.hp366259, r := 226654, t := 214558, hrt := by decide, hc1 := Block30976.hc1366259, hpExp := Block30976.hpExp366259, ht := by decide },
  { original := ⟨31201, by norm_num⟩, p := 366269, hp := Block30976.hp366269, r := 231422, t := 233851, hrt := by decide, hc1 := Block30976.hc1366269, hpExp := Block30976.hpExp366269, ht := by decide },
  { original := ⟨31202, by norm_num⟩, p := 366277, hp := Block30976.hp366277, r := 211583, t := 132866, hrt := by decide, hc1 := Block30976.hc1366277, hpExp := Block30976.hpExp366277, ht := by decide },
  { original := ⟨31203, by norm_num⟩, p := 366287, hp := Block30976.hp366287, r := 190870, t := 112532, hrt := by decide, hc1 := Block30976.hc1366287, hpExp := Block30976.hpExp366287, ht := by decide },
  { original := ⟨31204, by norm_num⟩, p := 366293, hp := Block30976.hp366293, r := 158891, t := 140753, hrt := by decide, hc1 := Block30976.hc1366293, hpExp := Block30976.hpExp366293, ht := by decide },
  { original := ⟨31205, by norm_num⟩, p := 366307, hp := Block30976.hp366307, r := 224648, t := 249598, hrt := by decide, hc1 := Block30976.hc1366307, hpExp := Block30976.hpExp366307, ht := by decide },
  { original := ⟨31206, by norm_num⟩, p := 366313, hp := Block30976.hp366313, r := 53038, t := 273715, hrt := by decide, hc1 := Block30976.hc1366313, hpExp := Block30976.hpExp366313, ht := by decide },
  { original := ⟨31207, by norm_num⟩, p := 366313, hp := Block30976.hp366313, r := 163744, t := 236380, hrt := by decide, hc1 := Block30976.hc1366313, hpExp := Block30976.hpExp366313, ht := by decide },
  { original := ⟨31208, by norm_num⟩, p := 366313, hp := Block30976.hp366313, r := 296174, t := 222531, hrt := by decide, hc1 := Block30976.hc1366313, hpExp := Block30976.hpExp366313, ht := by decide },
  { original := ⟨31209, by norm_num⟩, p := 366329, hp := Block30976.hp366329, r := 260004, t := 353409, hrt := by decide, hc1 := Block30976.hc1366329, hpExp := Block30976.hpExp366329, ht := by decide },
  { original := ⟨31210, by norm_num⟩, p := 366341, hp := Block30976.hp366341, r := 69046, t := 304147, hrt := by decide, hc1 := Block30976.hc1366341, hpExp := Block30976.hpExp366341, ht := by decide },
  { original := ⟨31211, by norm_num⟩, p := 366341, hp := Block30976.hp366341, r := 91676, t := 131548, hrt := by decide, hc1 := Block30976.hc1366341, hpExp := Block30976.hpExp366341, ht := by decide },
  { original := ⟨31212, by norm_num⟩, p := 366341, hp := Block30976.hp366341, r := 106583, t := 296987, hrt := by decide, hc1 := Block30976.hc1366341, hpExp := Block30976.hpExp366341, ht := by decide },
  { original := ⟨31213, by norm_num⟩, p := 366347, hp := Block30976.hp366347, r := 173099, t := 311318, hrt := by decide, hc1 := Block30976.hc1366347, hpExp := Block30976.hpExp366347, ht := by decide },
  { original := ⟨31214, by norm_num⟩, p := 366347, hp := Block30976.hp366347, r := 181472, t := 17557, hrt := by decide, hc1 := Block30976.hc1366347, hpExp := Block30976.hpExp366347, ht := by decide },
  { original := ⟨31215, by norm_num⟩, p := 366347, hp := Block30976.hp366347, r := 345634, t := 37472, hrt := by decide, hc1 := Block30976.hc1366347, hpExp := Block30976.hpExp366347, ht := by decide },
  { original := ⟨31216, by norm_num⟩, p := 366409, hp := Block30976.hp366409, r := 334438, t := 266953, hrt := by decide, hc1 := Block30976.hc1366409, hpExp := Block30976.hpExp366409, ht := by decide },
  { original := ⟨31217, by norm_num⟩, p := 366419, hp := Block30976.hp366419, r := 162602, t := 79488, hrt := by decide, hc1 := Block30976.hc1366419, hpExp := Block30976.hpExp366419, ht := by decide },
  { original := ⟨31218, by norm_num⟩, p := 366419, hp := Block30976.hp366419, r := 248050, t := 356810, hrt := by decide, hc1 := Block30976.hc1366419, hpExp := Block30976.hpExp366419, ht := by decide },
  { original := ⟨31219, by norm_num⟩, p := 366419, hp := Block30976.hp366419, r := 344111, t := 296540, hrt := by decide, hc1 := Block30976.hc1366419, hpExp := Block30976.hpExp366419, ht := by decide },
  { original := ⟨31220, by norm_num⟩, p := 366437, hp := Block30976.hp366437, r := 271255, t := 98324, hrt := by decide, hc1 := Block30976.hc1366437, hpExp := Block30976.hpExp366437, ht := by decide },
  { original := ⟨31221, by norm_num⟩, p := 366439, hp := Block30976.hp366439, r := 209155, t := 273129, hrt := by decide, hc1 := Block30976.hc1366439, hpExp := Block30976.hpExp366439, ht := by decide },
  { original := ⟨31222, by norm_num⟩, p := 366461, hp := Block30976.hp366461, r := 316408, t := 326652, hrt := by decide, hc1 := Block30976.hc1366461, hpExp := Block30976.hpExp366461, ht := by decide },
  { original := ⟨31223, by norm_num⟩, p := 366479, hp := Block30976.hp366479, r := 24283, t := 273334, hrt := by decide, hc1 := Block30976.hc1366479, hpExp := Block30976.hpExp366479, ht := by decide },
  { original := ⟨31224, by norm_num⟩, p := 366479, hp := Block30976.hp366479, r := 147142, t := 6860, hrt := by decide, hc1 := Block30976.hc1366479, hpExp := Block30976.hpExp366479, ht := by decide },
  { original := ⟨31225, by norm_num⟩, p := 366479, hp := Block30976.hp366479, r := 253403, t := 86285, hrt := by decide, hc1 := Block30976.hc1366479, hpExp := Block30976.hpExp366479, ht := by decide },
  { original := ⟨31226, by norm_num⟩, p := 366497, hp := Block30976.hp366497, r := 34493, t := 224871, hrt := by decide, hc1 := Block30976.hc1366497, hpExp := Block30976.hpExp366497, ht := by decide },
  { original := ⟨31227, by norm_num⟩, p := 366497, hp := Block30976.hp366497, r := 305403, t := 84715, hrt := by decide, hc1 := Block30976.hc1366497, hpExp := Block30976.hpExp366497, ht := by decide },
  { original := ⟨31228, by norm_num⟩, p := 366497, hp := Block30976.hp366497, r := 340423, t := 56911, hrt := by decide, hc1 := Block30976.hc1366497, hpExp := Block30976.hpExp366497, ht := by decide },
  { original := ⟨31229, by norm_num⟩, p := 366511, hp := Block30976.hp366511, r := 195423, t := 84290, hrt := by decide, hc1 := Block30976.hc1366511, hpExp := Block30976.hpExp366511, ht := by decide },
  { original := ⟨31230, by norm_num⟩, p := 366517, hp := Block30976.hp366517, r := 364633, t := 277013, hrt := by decide, hc1 := Block30976.hc1366517, hpExp := Block30976.hpExp366517, ht := by decide },
  { original := ⟨31231, by norm_num⟩, p := 366521, hp := Block30976.hp366521, r := 111239, t := 319682, hrt := by decide, hc1 := Block30976.hc1366521, hpExp := Block30976.hpExp366521, ht := by decide },
  { original := ⟨31232, by norm_num⟩, p := 366547, hp := Block30976.hp366547, r := 133160, t := 66636, hrt := by decide, hc1 := Block30976.hc1366547, hpExp := Block30976.hpExp366547, ht := by decide },
  { original := ⟨31233, by norm_num⟩, p := 366593, hp := Block30976.hp366593, r := 67868, t := 164103, hrt := by decide, hc1 := Block30976.hc1366593, hpExp := Block30976.hpExp366593, ht := by decide },
  { original := ⟨31234, by norm_num⟩, p := 366599, hp := Block30976.hp366599, r := 249998, t := 212485, hrt := by decide, hc1 := Block30976.hc1366599, hpExp := Block30976.hpExp366599, ht := by decide },
  { original := ⟨31235, by norm_num⟩, p := 366599, hp := Block30976.hp366599, r := 262458, t := 46122, hrt := by decide, hc1 := Block30976.hc1366599, hpExp := Block30976.hpExp366599, ht := by decide },
  { original := ⟨31236, by norm_num⟩, p := 366599, hp := Block30976.hp366599, r := 292899, t := 107992, hrt := by decide, hc1 := Block30976.hc1366599, hpExp := Block30976.hpExp366599, ht := by decide },
  { original := ⟨31237, by norm_num⟩, p := 366607, hp := Block30976.hp366607, r := 294196, t := 266345, hrt := by decide, hc1 := Block30976.hc1366607, hpExp := Block30976.hpExp366607, ht := by decide },
  { original := ⟨31238, by norm_num⟩, p := 366631, hp := Block30976.hp366631, r := 306024, t := 564, hrt := by decide, hc1 := Block30976.hc1366631, hpExp := Block30976.hpExp366631, ht := by decide },
  { original := ⟨31239, by norm_num⟩, p := 366677, hp := Block30976.hp366677, r := 345335, t := 162626, hrt := by decide, hc1 := Block30976.hc1366677, hpExp := Block30976.hpExp366677, ht := by decide },
  { original := ⟨31240, by norm_num⟩, p := 366697, hp := Block30976.hp366697, r := 23977, t := 330500, hrt := by decide, hc1 := Block30976.hc1366697, hpExp := Block30976.hpExp366697, ht := by decide },
  { original := ⟨31241, by norm_num⟩, p := 366697, hp := Block30976.hp366697, r := 140001, t := 27650, hrt := by decide, hc1 := Block30976.hc1366697, hpExp := Block30976.hpExp366697, ht := by decide },
  { original := ⟨31242, by norm_num⟩, p := 366697, hp := Block30976.hp366697, r := 310325, t := 8547, hrt := by decide, hc1 := Block30976.hc1366697, hpExp := Block30976.hpExp366697, ht := by decide },
  { original := ⟨31243, by norm_num⟩, p := 366701, hp := Block30976.hp366701, r := 296691, t := 298001, hrt := by decide, hc1 := Block30976.hc1366701, hpExp := Block30976.hpExp366701, ht := by decide },
  { original := ⟨31244, by norm_num⟩, p := 366703, hp := Block30976.hp366703, r := 161632, t := 225375, hrt := by decide, hc1 := Block30976.hc1366703, hpExp := Block30976.hpExp366703, ht := by decide },
  { original := ⟨31245, by norm_num⟩, p := 366713, hp := Block30976.hp366713, r := 31764, t := 158853, hrt := by decide, hc1 := Block30976.hc1366713, hpExp := Block30976.hpExp366713, ht := by decide },
  { original := ⟨31246, by norm_num⟩, p := 366721, hp := Block30976.hp366721, r := 29376, t := 225266, hrt := by decide, hc1 := Block30976.hc1366721, hpExp := Block30976.hpExp366721, ht := by decide },
  { original := ⟨31247, by norm_num⟩, p := 366727, hp := Block30976.hp366727, r := 337211, t := 332930, hrt := by decide, hc1 := Block30976.hc1366727, hpExp := Block30976.hpExp366727, ht := by decide },
  { original := ⟨31248, by norm_num⟩, p := 366733, hp := Block30976.hp366733, r := 311342, t := 333280, hrt := by decide, hc1 := Block30976.hc1366733, hpExp := Block30976.hpExp366733, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime30976 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert30976 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert30976_original : CertSeq 30976 cert30976 := by intro i; fin_cases i <;> rfl

theorem cert30976_rawRoot (i : Fin 256) : rawEval (cert30976 i).p (cert30976 i).r = 0 := by
  exact cert_rawRoot (cert30976 i)

@[simp] theorem prime30976_absNorm (i : Fin 256) :
    (prime30976 i).asIdeal.absNorm = (cert30976 i).p := by
  simp [prime30976]

@[simp] theorem prime30976_inertiaDeg (i : Fin 256) :
    (prime30976 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime30976]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert30976_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert30976_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime30976_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime30976_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
