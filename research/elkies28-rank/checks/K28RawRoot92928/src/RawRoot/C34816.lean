import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block34816
theorem hp413759 : Nat.Prime 413759 := by norm_num
theorem hc1413759 : (K28Cubic.c1 : ZMod 413759) ≠ 0 := by decide
theorem hpExp413759 : ¬ 413759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413779 : Nat.Prime 413779 := by norm_num
theorem hc1413779 : (K28Cubic.c1 : ZMod 413779) ≠ 0 := by decide
theorem hpExp413779 : ¬ 413779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413783 : Nat.Prime 413783 := by norm_num
theorem hc1413783 : (K28Cubic.c1 : ZMod 413783) ≠ 0 := by decide
theorem hpExp413783 : ¬ 413783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413827 : Nat.Prime 413827 := by norm_num
theorem hc1413827 : (K28Cubic.c1 : ZMod 413827) ≠ 0 := by decide
theorem hpExp413827 : ¬ 413827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413849 : Nat.Prime 413849 := by norm_num
theorem hc1413849 : (K28Cubic.c1 : ZMod 413849) ≠ 0 := by decide
theorem hpExp413849 : ¬ 413849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413863 : Nat.Prime 413863 := by norm_num
theorem hc1413863 : (K28Cubic.c1 : ZMod 413863) ≠ 0 := by decide
theorem hpExp413863 : ¬ 413863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413867 : Nat.Prime 413867 := by norm_num
theorem hc1413867 : (K28Cubic.c1 : ZMod 413867) ≠ 0 := by decide
theorem hpExp413867 : ¬ 413867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413869 : Nat.Prime 413869 := by norm_num
theorem hc1413869 : (K28Cubic.c1 : ZMod 413869) ≠ 0 := by decide
theorem hpExp413869 : ¬ 413869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413879 : Nat.Prime 413879 := by norm_num
theorem hc1413879 : (K28Cubic.c1 : ZMod 413879) ≠ 0 := by decide
theorem hpExp413879 : ¬ 413879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413887 : Nat.Prime 413887 := by norm_num
theorem hc1413887 : (K28Cubic.c1 : ZMod 413887) ≠ 0 := by decide
theorem hpExp413887 : ¬ 413887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp413911 : Nat.Prime 413911 := by norm_num
theorem hc1413911 : (K28Cubic.c1 : ZMod 413911) ≠ 0 := by decide
theorem hpExp413911 : ¬ 413911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 413911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414017 : Nat.Prime 414017 := by norm_num
theorem hc1414017 : (K28Cubic.c1 : ZMod 414017) ≠ 0 := by decide
theorem hpExp414017 : ¬ 414017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414019 : Nat.Prime 414019 := by norm_num
theorem hc1414019 : (K28Cubic.c1 : ZMod 414019) ≠ 0 := by decide
theorem hpExp414019 : ¬ 414019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414031 : Nat.Prime 414031 := by norm_num
theorem hc1414031 : (K28Cubic.c1 : ZMod 414031) ≠ 0 := by decide
theorem hpExp414031 : ¬ 414031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414049 : Nat.Prime 414049 := by norm_num
theorem hc1414049 : (K28Cubic.c1 : ZMod 414049) ≠ 0 := by decide
theorem hpExp414049 : ¬ 414049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414061 : Nat.Prime 414061 := by norm_num
theorem hc1414061 : (K28Cubic.c1 : ZMod 414061) ≠ 0 := by decide
theorem hpExp414061 : ¬ 414061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414083 : Nat.Prime 414083 := by norm_num
theorem hc1414083 : (K28Cubic.c1 : ZMod 414083) ≠ 0 := by decide
theorem hpExp414083 : ¬ 414083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414097 : Nat.Prime 414097 := by norm_num
theorem hc1414097 : (K28Cubic.c1 : ZMod 414097) ≠ 0 := by decide
theorem hpExp414097 : ¬ 414097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414101 : Nat.Prime 414101 := by norm_num
theorem hc1414101 : (K28Cubic.c1 : ZMod 414101) ≠ 0 := by decide
theorem hpExp414101 : ¬ 414101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414107 : Nat.Prime 414107 := by norm_num
theorem hc1414107 : (K28Cubic.c1 : ZMod 414107) ≠ 0 := by decide
theorem hpExp414107 : ¬ 414107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414109 : Nat.Prime 414109 := by norm_num
theorem hc1414109 : (K28Cubic.c1 : ZMod 414109) ≠ 0 := by decide
theorem hpExp414109 : ¬ 414109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414131 : Nat.Prime 414131 := by norm_num
theorem hc1414131 : (K28Cubic.c1 : ZMod 414131) ≠ 0 := by decide
theorem hpExp414131 : ¬ 414131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414157 : Nat.Prime 414157 := by norm_num
theorem hc1414157 : (K28Cubic.c1 : ZMod 414157) ≠ 0 := by decide
theorem hpExp414157 : ¬ 414157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414179 : Nat.Prime 414179 := by norm_num
theorem hc1414179 : (K28Cubic.c1 : ZMod 414179) ≠ 0 := by decide
theorem hpExp414179 : ¬ 414179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414199 : Nat.Prime 414199 := by norm_num
theorem hc1414199 : (K28Cubic.c1 : ZMod 414199) ≠ 0 := by decide
theorem hpExp414199 : ¬ 414199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414203 : Nat.Prime 414203 := by norm_num
theorem hc1414203 : (K28Cubic.c1 : ZMod 414203) ≠ 0 := by decide
theorem hpExp414203 : ¬ 414203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414217 : Nat.Prime 414217 := by norm_num
theorem hc1414217 : (K28Cubic.c1 : ZMod 414217) ≠ 0 := by decide
theorem hpExp414217 : ¬ 414217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414259 : Nat.Prime 414259 := by norm_num
theorem hc1414259 : (K28Cubic.c1 : ZMod 414259) ≠ 0 := by decide
theorem hpExp414259 : ¬ 414259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414269 : Nat.Prime 414269 := by norm_num
theorem hc1414269 : (K28Cubic.c1 : ZMod 414269) ≠ 0 := by decide
theorem hpExp414269 : ¬ 414269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414283 : Nat.Prime 414283 := by norm_num
theorem hc1414283 : (K28Cubic.c1 : ZMod 414283) ≠ 0 := by decide
theorem hpExp414283 : ¬ 414283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414311 : Nat.Prime 414311 := by norm_num
theorem hc1414311 : (K28Cubic.c1 : ZMod 414311) ≠ 0 := by decide
theorem hpExp414311 : ¬ 414311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414313 : Nat.Prime 414313 := by norm_num
theorem hc1414313 : (K28Cubic.c1 : ZMod 414313) ≠ 0 := by decide
theorem hpExp414313 : ¬ 414313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414331 : Nat.Prime 414331 := by norm_num
theorem hc1414331 : (K28Cubic.c1 : ZMod 414331) ≠ 0 := by decide
theorem hpExp414331 : ¬ 414331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414347 : Nat.Prime 414347 := by norm_num
theorem hc1414347 : (K28Cubic.c1 : ZMod 414347) ≠ 0 := by decide
theorem hpExp414347 : ¬ 414347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414389 : Nat.Prime 414389 := by norm_num
theorem hc1414389 : (K28Cubic.c1 : ZMod 414389) ≠ 0 := by decide
theorem hpExp414389 : ¬ 414389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414397 : Nat.Prime 414397 := by norm_num
theorem hc1414397 : (K28Cubic.c1 : ZMod 414397) ≠ 0 := by decide
theorem hpExp414397 : ¬ 414397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414431 : Nat.Prime 414431 := by norm_num
theorem hc1414431 : (K28Cubic.c1 : ZMod 414431) ≠ 0 := by decide
theorem hpExp414431 : ¬ 414431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414451 : Nat.Prime 414451 := by norm_num
theorem hc1414451 : (K28Cubic.c1 : ZMod 414451) ≠ 0 := by decide
theorem hpExp414451 : ¬ 414451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414467 : Nat.Prime 414467 := by norm_num
theorem hc1414467 : (K28Cubic.c1 : ZMod 414467) ≠ 0 := by decide
theorem hpExp414467 : ¬ 414467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414487 : Nat.Prime 414487 := by norm_num
theorem hc1414487 : (K28Cubic.c1 : ZMod 414487) ≠ 0 := by decide
theorem hpExp414487 : ¬ 414487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414553 : Nat.Prime 414553 := by norm_num
theorem hc1414553 : (K28Cubic.c1 : ZMod 414553) ≠ 0 := by decide
theorem hpExp414553 : ¬ 414553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414559 : Nat.Prime 414559 := by norm_num
theorem hc1414559 : (K28Cubic.c1 : ZMod 414559) ≠ 0 := by decide
theorem hpExp414559 : ¬ 414559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414607 : Nat.Prime 414607 := by norm_num
theorem hc1414607 : (K28Cubic.c1 : ZMod 414607) ≠ 0 := by decide
theorem hpExp414607 : ¬ 414607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414611 : Nat.Prime 414611 := by norm_num
theorem hc1414611 : (K28Cubic.c1 : ZMod 414611) ≠ 0 := by decide
theorem hpExp414611 : ¬ 414611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414629 : Nat.Prime 414629 := by norm_num
theorem hc1414629 : (K28Cubic.c1 : ZMod 414629) ≠ 0 := by decide
theorem hpExp414629 : ¬ 414629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414643 : Nat.Prime 414643 := by norm_num
theorem hc1414643 : (K28Cubic.c1 : ZMod 414643) ≠ 0 := by decide
theorem hpExp414643 : ¬ 414643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414679 : Nat.Prime 414679 := by norm_num
theorem hc1414679 : (K28Cubic.c1 : ZMod 414679) ≠ 0 := by decide
theorem hpExp414679 : ¬ 414679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414683 : Nat.Prime 414683 := by norm_num
theorem hc1414683 : (K28Cubic.c1 : ZMod 414683) ≠ 0 := by decide
theorem hpExp414683 : ¬ 414683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414691 : Nat.Prime 414691 := by norm_num
theorem hc1414691 : (K28Cubic.c1 : ZMod 414691) ≠ 0 := by decide
theorem hpExp414691 : ¬ 414691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414703 : Nat.Prime 414703 := by norm_num
theorem hc1414703 : (K28Cubic.c1 : ZMod 414703) ≠ 0 := by decide
theorem hpExp414703 : ¬ 414703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414707 : Nat.Prime 414707 := by norm_num
theorem hc1414707 : (K28Cubic.c1 : ZMod 414707) ≠ 0 := by decide
theorem hpExp414707 : ¬ 414707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414709 : Nat.Prime 414709 := by norm_num
theorem hc1414709 : (K28Cubic.c1 : ZMod 414709) ≠ 0 := by decide
theorem hpExp414709 : ¬ 414709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414721 : Nat.Prime 414721 := by norm_num
theorem hc1414721 : (K28Cubic.c1 : ZMod 414721) ≠ 0 := by decide
theorem hpExp414721 : ¬ 414721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414731 : Nat.Prime 414731 := by norm_num
theorem hc1414731 : (K28Cubic.c1 : ZMod 414731) ≠ 0 := by decide
theorem hpExp414731 : ¬ 414731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414763 : Nat.Prime 414763 := by norm_num
theorem hc1414763 : (K28Cubic.c1 : ZMod 414763) ≠ 0 := by decide
theorem hpExp414763 : ¬ 414763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414767 : Nat.Prime 414767 := by norm_num
theorem hc1414767 : (K28Cubic.c1 : ZMod 414767) ≠ 0 := by decide
theorem hpExp414767 : ¬ 414767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414779 : Nat.Prime 414779 := by norm_num
theorem hc1414779 : (K28Cubic.c1 : ZMod 414779) ≠ 0 := by decide
theorem hpExp414779 : ¬ 414779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414793 : Nat.Prime 414793 := by norm_num
theorem hc1414793 : (K28Cubic.c1 : ZMod 414793) ≠ 0 := by decide
theorem hpExp414793 : ¬ 414793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414803 : Nat.Prime 414803 := by norm_num
theorem hc1414803 : (K28Cubic.c1 : ZMod 414803) ≠ 0 := by decide
theorem hpExp414803 : ¬ 414803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414809 : Nat.Prime 414809 := by norm_num
theorem hc1414809 : (K28Cubic.c1 : ZMod 414809) ≠ 0 := by decide
theorem hpExp414809 : ¬ 414809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414833 : Nat.Prime 414833 := by norm_num
theorem hc1414833 : (K28Cubic.c1 : ZMod 414833) ≠ 0 := by decide
theorem hpExp414833 : ¬ 414833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414857 : Nat.Prime 414857 := by norm_num
theorem hc1414857 : (K28Cubic.c1 : ZMod 414857) ≠ 0 := by decide
theorem hpExp414857 : ¬ 414857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414871 : Nat.Prime 414871 := by norm_num
theorem hc1414871 : (K28Cubic.c1 : ZMod 414871) ≠ 0 := by decide
theorem hpExp414871 : ¬ 414871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414893 : Nat.Prime 414893 := by norm_num
theorem hc1414893 : (K28Cubic.c1 : ZMod 414893) ≠ 0 := by decide
theorem hpExp414893 : ¬ 414893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414899 : Nat.Prime 414899 := by norm_num
theorem hc1414899 : (K28Cubic.c1 : ZMod 414899) ≠ 0 := by decide
theorem hpExp414899 : ¬ 414899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414913 : Nat.Prime 414913 := by norm_num
theorem hc1414913 : (K28Cubic.c1 : ZMod 414913) ≠ 0 := by decide
theorem hpExp414913 : ¬ 414913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414929 : Nat.Prime 414929 := by norm_num
theorem hc1414929 : (K28Cubic.c1 : ZMod 414929) ≠ 0 := by decide
theorem hpExp414929 : ¬ 414929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414959 : Nat.Prime 414959 := by norm_num
theorem hc1414959 : (K28Cubic.c1 : ZMod 414959) ≠ 0 := by decide
theorem hpExp414959 : ¬ 414959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414971 : Nat.Prime 414971 := by norm_num
theorem hc1414971 : (K28Cubic.c1 : ZMod 414971) ≠ 0 := by decide
theorem hpExp414971 : ¬ 414971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp414977 : Nat.Prime 414977 := by norm_num
theorem hc1414977 : (K28Cubic.c1 : ZMod 414977) ≠ 0 := by decide
theorem hpExp414977 : ¬ 414977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 414977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415013 : Nat.Prime 415013 := by norm_num
theorem hc1415013 : (K28Cubic.c1 : ZMod 415013) ≠ 0 := by decide
theorem hpExp415013 : ¬ 415013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415031 : Nat.Prime 415031 := by norm_num
theorem hc1415031 : (K28Cubic.c1 : ZMod 415031) ≠ 0 := by decide
theorem hpExp415031 : ¬ 415031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415039 : Nat.Prime 415039 := by norm_num
theorem hc1415039 : (K28Cubic.c1 : ZMod 415039) ≠ 0 := by decide
theorem hpExp415039 : ¬ 415039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415073 : Nat.Prime 415073 := by norm_num
theorem hc1415073 : (K28Cubic.c1 : ZMod 415073) ≠ 0 := by decide
theorem hpExp415073 : ¬ 415073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415097 : Nat.Prime 415097 := by norm_num
theorem hc1415097 : (K28Cubic.c1 : ZMod 415097) ≠ 0 := by decide
theorem hpExp415097 : ¬ 415097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415109 : Nat.Prime 415109 := by norm_num
theorem hc1415109 : (K28Cubic.c1 : ZMod 415109) ≠ 0 := by decide
theorem hpExp415109 : ¬ 415109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415133 : Nat.Prime 415133 := by norm_num
theorem hc1415133 : (K28Cubic.c1 : ZMod 415133) ≠ 0 := by decide
theorem hpExp415133 : ¬ 415133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415141 : Nat.Prime 415141 := by norm_num
theorem hc1415141 : (K28Cubic.c1 : ZMod 415141) ≠ 0 := by decide
theorem hpExp415141 : ¬ 415141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415153 : Nat.Prime 415153 := by norm_num
theorem hc1415153 : (K28Cubic.c1 : ZMod 415153) ≠ 0 := by decide
theorem hpExp415153 : ¬ 415153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415187 : Nat.Prime 415187 := by norm_num
theorem hc1415187 : (K28Cubic.c1 : ZMod 415187) ≠ 0 := by decide
theorem hpExp415187 : ¬ 415187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415201 : Nat.Prime 415201 := by norm_num
theorem hc1415201 : (K28Cubic.c1 : ZMod 415201) ≠ 0 := by decide
theorem hpExp415201 : ¬ 415201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415271 : Nat.Prime 415271 := by norm_num
theorem hc1415271 : (K28Cubic.c1 : ZMod 415271) ≠ 0 := by decide
theorem hpExp415271 : ¬ 415271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415273 : Nat.Prime 415273 := by norm_num
theorem hc1415273 : (K28Cubic.c1 : ZMod 415273) ≠ 0 := by decide
theorem hpExp415273 : ¬ 415273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415319 : Nat.Prime 415319 := by norm_num
theorem hc1415319 : (K28Cubic.c1 : ZMod 415319) ≠ 0 := by decide
theorem hpExp415319 : ¬ 415319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415409 : Nat.Prime 415409 := by norm_num
theorem hc1415409 : (K28Cubic.c1 : ZMod 415409) ≠ 0 := by decide
theorem hpExp415409 : ¬ 415409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415427 : Nat.Prime 415427 := by norm_num
theorem hc1415427 : (K28Cubic.c1 : ZMod 415427) ≠ 0 := by decide
theorem hpExp415427 : ¬ 415427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415447 : Nat.Prime 415447 := by norm_num
theorem hc1415447 : (K28Cubic.c1 : ZMod 415447) ≠ 0 := by decide
theorem hpExp415447 : ¬ 415447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415469 : Nat.Prime 415469 := by norm_num
theorem hc1415469 : (K28Cubic.c1 : ZMod 415469) ≠ 0 := by decide
theorem hpExp415469 : ¬ 415469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415477 : Nat.Prime 415477 := by norm_num
theorem hc1415477 : (K28Cubic.c1 : ZMod 415477) ≠ 0 := by decide
theorem hpExp415477 : ¬ 415477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415489 : Nat.Prime 415489 := by norm_num
theorem hc1415489 : (K28Cubic.c1 : ZMod 415489) ≠ 0 := by decide
theorem hpExp415489 : ¬ 415489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415507 : Nat.Prime 415507 := by norm_num
theorem hc1415507 : (K28Cubic.c1 : ZMod 415507) ≠ 0 := by decide
theorem hpExp415507 : ¬ 415507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415517 : Nat.Prime 415517 := by norm_num
theorem hc1415517 : (K28Cubic.c1 : ZMod 415517) ≠ 0 := by decide
theorem hpExp415517 : ¬ 415517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415523 : Nat.Prime 415523 := by norm_num
theorem hc1415523 : (K28Cubic.c1 : ZMod 415523) ≠ 0 := by decide
theorem hpExp415523 : ¬ 415523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415553 : Nat.Prime 415553 := by norm_num
theorem hc1415553 : (K28Cubic.c1 : ZMod 415553) ≠ 0 := by decide
theorem hpExp415553 : ¬ 415553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415559 : Nat.Prime 415559 := by norm_num
theorem hc1415559 : (K28Cubic.c1 : ZMod 415559) ≠ 0 := by decide
theorem hpExp415559 : ¬ 415559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415567 : Nat.Prime 415567 := by norm_num
theorem hc1415567 : (K28Cubic.c1 : ZMod 415567) ≠ 0 := by decide
theorem hpExp415567 : ¬ 415567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415603 : Nat.Prime 415603 := by norm_num
theorem hc1415603 : (K28Cubic.c1 : ZMod 415603) ≠ 0 := by decide
theorem hpExp415603 : ¬ 415603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415607 : Nat.Prime 415607 := by norm_num
theorem hc1415607 : (K28Cubic.c1 : ZMod 415607) ≠ 0 := by decide
theorem hpExp415607 : ¬ 415607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415609 : Nat.Prime 415609 := by norm_num
theorem hc1415609 : (K28Cubic.c1 : ZMod 415609) ≠ 0 := by decide
theorem hpExp415609 : ¬ 415609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415627 : Nat.Prime 415627 := by norm_num
theorem hc1415627 : (K28Cubic.c1 : ZMod 415627) ≠ 0 := by decide
theorem hpExp415627 : ¬ 415627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415631 : Nat.Prime 415631 := by norm_num
theorem hc1415631 : (K28Cubic.c1 : ZMod 415631) ≠ 0 := by decide
theorem hpExp415631 : ¬ 415631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415643 : Nat.Prime 415643 := by norm_num
theorem hc1415643 : (K28Cubic.c1 : ZMod 415643) ≠ 0 := by decide
theorem hpExp415643 : ¬ 415643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415661 : Nat.Prime 415661 := by norm_num
theorem hc1415661 : (K28Cubic.c1 : ZMod 415661) ≠ 0 := by decide
theorem hpExp415661 : ¬ 415661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415669 : Nat.Prime 415669 := by norm_num
theorem hc1415669 : (K28Cubic.c1 : ZMod 415669) ≠ 0 := by decide
theorem hpExp415669 : ¬ 415669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415687 : Nat.Prime 415687 := by norm_num
theorem hc1415687 : (K28Cubic.c1 : ZMod 415687) ≠ 0 := by decide
theorem hpExp415687 : ¬ 415687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415697 : Nat.Prime 415697 := by norm_num
theorem hc1415697 : (K28Cubic.c1 : ZMod 415697) ≠ 0 := by decide
theorem hpExp415697 : ¬ 415697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415717 : Nat.Prime 415717 := by norm_num
theorem hc1415717 : (K28Cubic.c1 : ZMod 415717) ≠ 0 := by decide
theorem hpExp415717 : ¬ 415717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415729 : Nat.Prime 415729 := by norm_num
theorem hc1415729 : (K28Cubic.c1 : ZMod 415729) ≠ 0 := by decide
theorem hpExp415729 : ¬ 415729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415759 : Nat.Prime 415759 := by norm_num
theorem hc1415759 : (K28Cubic.c1 : ZMod 415759) ≠ 0 := by decide
theorem hpExp415759 : ¬ 415759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415783 : Nat.Prime 415783 := by norm_num
theorem hc1415783 : (K28Cubic.c1 : ZMod 415783) ≠ 0 := by decide
theorem hpExp415783 : ¬ 415783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415787 : Nat.Prime 415787 := by norm_num
theorem hc1415787 : (K28Cubic.c1 : ZMod 415787) ≠ 0 := by decide
theorem hpExp415787 : ¬ 415787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415799 : Nat.Prime 415799 := by norm_num
theorem hc1415799 : (K28Cubic.c1 : ZMod 415799) ≠ 0 := by decide
theorem hpExp415799 : ¬ 415799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415819 : Nat.Prime 415819 := by norm_num
theorem hc1415819 : (K28Cubic.c1 : ZMod 415819) ≠ 0 := by decide
theorem hpExp415819 : ¬ 415819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415823 : Nat.Prime 415823 := by norm_num
theorem hc1415823 : (K28Cubic.c1 : ZMod 415823) ≠ 0 := by decide
theorem hpExp415823 : ¬ 415823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415879 : Nat.Prime 415879 := by norm_num
theorem hc1415879 : (K28Cubic.c1 : ZMod 415879) ≠ 0 := by decide
theorem hpExp415879 : ¬ 415879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415949 : Nat.Prime 415949 := by norm_num
theorem hc1415949 : (K28Cubic.c1 : ZMod 415949) ≠ 0 := by decide
theorem hpExp415949 : ¬ 415949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415951 : Nat.Prime 415951 := by norm_num
theorem hc1415951 : (K28Cubic.c1 : ZMod 415951) ≠ 0 := by decide
theorem hpExp415951 : ¬ 415951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415969 : Nat.Prime 415969 := by norm_num
theorem hc1415969 : (K28Cubic.c1 : ZMod 415969) ≠ 0 := by decide
theorem hpExp415969 : ¬ 415969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp415979 : Nat.Prime 415979 := by norm_num
theorem hc1415979 : (K28Cubic.c1 : ZMod 415979) ≠ 0 := by decide
theorem hpExp415979 : ¬ 415979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 415979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416011 : Nat.Prime 416011 := by norm_num
theorem hc1416011 : (K28Cubic.c1 : ZMod 416011) ≠ 0 := by decide
theorem hpExp416011 : ¬ 416011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416023 : Nat.Prime 416023 := by norm_num
theorem hc1416023 : (K28Cubic.c1 : ZMod 416023) ≠ 0 := by decide
theorem hpExp416023 : ¬ 416023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416071 : Nat.Prime 416071 := by norm_num
theorem hc1416071 : (K28Cubic.c1 : ZMod 416071) ≠ 0 := by decide
theorem hpExp416071 : ¬ 416071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416089 : Nat.Prime 416089 := by norm_num
theorem hc1416089 : (K28Cubic.c1 : ZMod 416089) ≠ 0 := by decide
theorem hpExp416089 : ¬ 416089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416149 : Nat.Prime 416149 := by norm_num
theorem hc1416149 : (K28Cubic.c1 : ZMod 416149) ≠ 0 := by decide
theorem hpExp416149 : ¬ 416149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416159 : Nat.Prime 416159 := by norm_num
theorem hc1416159 : (K28Cubic.c1 : ZMod 416159) ≠ 0 := by decide
theorem hpExp416159 : ¬ 416159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416167 : Nat.Prime 416167 := by norm_num
theorem hc1416167 : (K28Cubic.c1 : ZMod 416167) ≠ 0 := by decide
theorem hpExp416167 : ¬ 416167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416201 : Nat.Prime 416201 := by norm_num
theorem hc1416201 : (K28Cubic.c1 : ZMod 416201) ≠ 0 := by decide
theorem hpExp416201 : ¬ 416201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416239 : Nat.Prime 416239 := by norm_num
theorem hc1416239 : (K28Cubic.c1 : ZMod 416239) ≠ 0 := by decide
theorem hpExp416239 : ¬ 416239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416257 : Nat.Prime 416257 := by norm_num
theorem hc1416257 : (K28Cubic.c1 : ZMod 416257) ≠ 0 := by decide
theorem hpExp416257 : ¬ 416257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416263 : Nat.Prime 416263 := by norm_num
theorem hc1416263 : (K28Cubic.c1 : ZMod 416263) ≠ 0 := by decide
theorem hpExp416263 : ¬ 416263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416291 : Nat.Prime 416291 := by norm_num
theorem hc1416291 : (K28Cubic.c1 : ZMod 416291) ≠ 0 := by decide
theorem hpExp416291 : ¬ 416291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416387 : Nat.Prime 416387 := by norm_num
theorem hc1416387 : (K28Cubic.c1 : ZMod 416387) ≠ 0 := by decide
theorem hpExp416387 : ¬ 416387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416389 : Nat.Prime 416389 := by norm_num
theorem hc1416389 : (K28Cubic.c1 : ZMod 416389) ≠ 0 := by decide
theorem hpExp416389 : ¬ 416389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416393 : Nat.Prime 416393 := by norm_num
theorem hc1416393 : (K28Cubic.c1 : ZMod 416393) ≠ 0 := by decide
theorem hpExp416393 : ¬ 416393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416399 : Nat.Prime 416399 := by norm_num
theorem hc1416399 : (K28Cubic.c1 : ZMod 416399) ≠ 0 := by decide
theorem hpExp416399 : ¬ 416399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416413 : Nat.Prime 416413 := by norm_num
theorem hc1416413 : (K28Cubic.c1 : ZMod 416413) ≠ 0 := by decide
theorem hpExp416413 : ¬ 416413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416417 : Nat.Prime 416417 := by norm_num
theorem hc1416417 : (K28Cubic.c1 : ZMod 416417) ≠ 0 := by decide
theorem hpExp416417 : ¬ 416417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416419 : Nat.Prime 416419 := by norm_num
theorem hc1416419 : (K28Cubic.c1 : ZMod 416419) ≠ 0 := by decide
theorem hpExp416419 : ¬ 416419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416443 : Nat.Prime 416443 := by norm_num
theorem hc1416443 : (K28Cubic.c1 : ZMod 416443) ≠ 0 := by decide
theorem hpExp416443 : ¬ 416443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416459 : Nat.Prime 416459 := by norm_num
theorem hc1416459 : (K28Cubic.c1 : ZMod 416459) ≠ 0 := by decide
theorem hpExp416459 : ¬ 416459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416473 : Nat.Prime 416473 := by norm_num
theorem hc1416473 : (K28Cubic.c1 : ZMod 416473) ≠ 0 := by decide
theorem hpExp416473 : ¬ 416473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416477 : Nat.Prime 416477 := by norm_num
theorem hc1416477 : (K28Cubic.c1 : ZMod 416477) ≠ 0 := by decide
theorem hpExp416477 : ¬ 416477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416491 : Nat.Prime 416491 := by norm_num
theorem hc1416491 : (K28Cubic.c1 : ZMod 416491) ≠ 0 := by decide
theorem hpExp416491 : ¬ 416491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416501 : Nat.Prime 416501 := by norm_num
theorem hc1416501 : (K28Cubic.c1 : ZMod 416501) ≠ 0 := by decide
theorem hpExp416501 : ¬ 416501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416503 : Nat.Prime 416503 := by norm_num
theorem hc1416503 : (K28Cubic.c1 : ZMod 416503) ≠ 0 := by decide
theorem hpExp416503 : ¬ 416503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416531 : Nat.Prime 416531 := by norm_num
theorem hc1416531 : (K28Cubic.c1 : ZMod 416531) ≠ 0 := by decide
theorem hpExp416531 : ¬ 416531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416543 : Nat.Prime 416543 := by norm_num
theorem hc1416543 : (K28Cubic.c1 : ZMod 416543) ≠ 0 := by decide
theorem hpExp416543 : ¬ 416543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416593 : Nat.Prime 416593 := by norm_num
theorem hc1416593 : (K28Cubic.c1 : ZMod 416593) ≠ 0 := by decide
theorem hpExp416593 : ¬ 416593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416621 : Nat.Prime 416621 := by norm_num
theorem hc1416621 : (K28Cubic.c1 : ZMod 416621) ≠ 0 := by decide
theorem hpExp416621 : ¬ 416621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416623 : Nat.Prime 416623 := by norm_num
theorem hc1416623 : (K28Cubic.c1 : ZMod 416623) ≠ 0 := by decide
theorem hpExp416623 : ¬ 416623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416629 : Nat.Prime 416629 := by norm_num
theorem hc1416629 : (K28Cubic.c1 : ZMod 416629) ≠ 0 := by decide
theorem hpExp416629 : ¬ 416629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416659 : Nat.Prime 416659 := by norm_num
theorem hc1416659 : (K28Cubic.c1 : ZMod 416659) ≠ 0 := by decide
theorem hpExp416659 : ¬ 416659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416677 : Nat.Prime 416677 := by norm_num
theorem hc1416677 : (K28Cubic.c1 : ZMod 416677) ≠ 0 := by decide
theorem hpExp416677 : ¬ 416677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416693 : Nat.Prime 416693 := by norm_num
theorem hc1416693 : (K28Cubic.c1 : ZMod 416693) ≠ 0 := by decide
theorem hpExp416693 : ¬ 416693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416797 : Nat.Prime 416797 := by norm_num
theorem hc1416797 : (K28Cubic.c1 : ZMod 416797) ≠ 0 := by decide
theorem hpExp416797 : ¬ 416797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416821 : Nat.Prime 416821 := by norm_num
theorem hc1416821 : (K28Cubic.c1 : ZMod 416821) ≠ 0 := by decide
theorem hpExp416821 : ¬ 416821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416833 : Nat.Prime 416833 := by norm_num
theorem hc1416833 : (K28Cubic.c1 : ZMod 416833) ≠ 0 := by decide
theorem hpExp416833 : ¬ 416833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416849 : Nat.Prime 416849 := by norm_num
theorem hc1416849 : (K28Cubic.c1 : ZMod 416849) ≠ 0 := by decide
theorem hpExp416849 : ¬ 416849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416851 : Nat.Prime 416851 := by norm_num
theorem hc1416851 : (K28Cubic.c1 : ZMod 416851) ≠ 0 := by decide
theorem hpExp416851 : ¬ 416851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416873 : Nat.Prime 416873 := by norm_num
theorem hc1416873 : (K28Cubic.c1 : ZMod 416873) ≠ 0 := by decide
theorem hpExp416873 : ¬ 416873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416881 : Nat.Prime 416881 := by norm_num
theorem hc1416881 : (K28Cubic.c1 : ZMod 416881) ≠ 0 := by decide
theorem hpExp416881 : ¬ 416881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416947 : Nat.Prime 416947 := by norm_num
theorem hc1416947 : (K28Cubic.c1 : ZMod 416947) ≠ 0 := by decide
theorem hpExp416947 : ¬ 416947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416957 : Nat.Prime 416957 := by norm_num
theorem hc1416957 : (K28Cubic.c1 : ZMod 416957) ≠ 0 := by decide
theorem hpExp416957 : ¬ 416957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp416963 : Nat.Prime 416963 := by norm_num
theorem hc1416963 : (K28Cubic.c1 : ZMod 416963) ≠ 0 := by decide
theorem hpExp416963 : ¬ 416963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 416963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417007 : Nat.Prime 417007 := by norm_num
theorem hc1417007 : (K28Cubic.c1 : ZMod 417007) ≠ 0 := by decide
theorem hpExp417007 : ¬ 417007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417019 : Nat.Prime 417019 := by norm_num
theorem hc1417019 : (K28Cubic.c1 : ZMod 417019) ≠ 0 := by decide
theorem hpExp417019 : ¬ 417019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp417037 : Nat.Prime 417037 := by norm_num
theorem hc1417037 : (K28Cubic.c1 : ZMod 417037) ≠ 0 := by decide
theorem hpExp417037 : ¬ 417037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 417037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block34816

/-- Raw-root certificates 34816 through 35071; original columns are stored explicitly. -/
def cert34816 : Fin 256 → RootCert := ![
  { original := ⟨34833, by norm_num⟩, p := 413759, hp := Block34816.hp413759, r := 276752, t := 96034, hrt := by decide, hc1 := Block34816.hc1413759, hpExp := Block34816.hpExp413759, ht := by decide },
  { original := ⟨34834, by norm_num⟩, p := 413779, hp := Block34816.hp413779, r := 19165, t := 243478, hrt := by decide, hc1 := Block34816.hc1413779, hpExp := Block34816.hpExp413779, ht := by decide },
  { original := ⟨34835, by norm_num⟩, p := 413783, hp := Block34816.hp413783, r := 121321, t := 298955, hrt := by decide, hc1 := Block34816.hc1413783, hpExp := Block34816.hpExp413783, ht := by decide },
  { original := ⟨34836, by norm_num⟩, p := 413783, hp := Block34816.hp413783, r := 238028, t := 86342, hrt := by decide, hc1 := Block34816.hc1413783, hpExp := Block34816.hpExp413783, ht := by decide },
  { original := ⟨34837, by norm_num⟩, p := 413783, hp := Block34816.hp413783, r := 327432, t := 28486, hrt := by decide, hc1 := Block34816.hc1413783, hpExp := Block34816.hpExp413783, ht := by decide },
  { original := ⟨34838, by norm_num⟩, p := 413827, hp := Block34816.hp413827, r := 388980, t := 95552, hrt := by decide, hc1 := Block34816.hc1413827, hpExp := Block34816.hpExp413827, ht := by decide },
  { original := ⟨34839, by norm_num⟩, p := 413849, hp := Block34816.hp413849, r := 71913, t := 197589, hrt := by decide, hc1 := Block34816.hc1413849, hpExp := Block34816.hpExp413849, ht := by decide },
  { original := ⟨34840, by norm_num⟩, p := 413849, hp := Block34816.hp413849, r := 321571, t := 366358, hrt := by decide, hc1 := Block34816.hc1413849, hpExp := Block34816.hpExp413849, ht := by decide },
  { original := ⟨34841, by norm_num⟩, p := 413849, hp := Block34816.hp413849, r := 411076, t := 263751, hrt := by decide, hc1 := Block34816.hc1413849, hpExp := Block34816.hpExp413849, ht := by decide },
  { original := ⟨34842, by norm_num⟩, p := 413863, hp := Block34816.hp413863, r := 50099, t := 394955, hrt := by decide, hc1 := Block34816.hc1413863, hpExp := Block34816.hpExp413863, ht := by decide },
  { original := ⟨34843, by norm_num⟩, p := 413863, hp := Block34816.hp413863, r := 343301, t := 332326, hrt := by decide, hc1 := Block34816.hc1413863, hpExp := Block34816.hpExp413863, ht := by decide },
  { original := ⟨34844, by norm_num⟩, p := 413863, hp := Block34816.hp413863, r := 411395, t := 100445, hrt := by decide, hc1 := Block34816.hc1413863, hpExp := Block34816.hpExp413863, ht := by decide },
  { original := ⟨34845, by norm_num⟩, p := 413867, hp := Block34816.hp413867, r := 119846, t := 309394, hrt := by decide, hc1 := Block34816.hc1413867, hpExp := Block34816.hpExp413867, ht := by decide },
  { original := ⟨34846, by norm_num⟩, p := 413869, hp := Block34816.hp413869, r := 201668, t := 10470, hrt := by decide, hc1 := Block34816.hc1413869, hpExp := Block34816.hpExp413869, ht := by decide },
  { original := ⟨34847, by norm_num⟩, p := 413879, hp := Block34816.hp413879, r := 184882, t := 162491, hrt := by decide, hc1 := Block34816.hc1413879, hpExp := Block34816.hpExp413879, ht := by decide },
  { original := ⟨34848, by norm_num⟩, p := 413887, hp := Block34816.hp413887, r := 63246, t := 199331, hrt := by decide, hc1 := Block34816.hc1413887, hpExp := Block34816.hpExp413887, ht := by decide },
  { original := ⟨34849, by norm_num⟩, p := 413911, hp := Block34816.hp413911, r := 146447, t := 310643, hrt := by decide, hc1 := Block34816.hc1413911, hpExp := Block34816.hpExp413911, ht := by decide },
  { original := ⟨34850, by norm_num⟩, p := 413911, hp := Block34816.hp413911, r := 348660, t := 175916, hrt := by decide, hc1 := Block34816.hc1413911, hpExp := Block34816.hpExp413911, ht := by decide },
  { original := ⟨34851, by norm_num⟩, p := 413911, hp := Block34816.hp413911, r := 348829, t := 341263, hrt := by decide, hc1 := Block34816.hc1413911, hpExp := Block34816.hpExp413911, ht := by decide },
  { original := ⟨34852, by norm_num⟩, p := 414017, hp := Block34816.hp414017, r := 354362, t := 213310, hrt := by decide, hc1 := Block34816.hc1414017, hpExp := Block34816.hpExp414017, ht := by decide },
  { original := ⟨34853, by norm_num⟩, p := 414019, hp := Block34816.hp414019, r := 119575, t := 40847, hrt := by decide, hc1 := Block34816.hc1414019, hpExp := Block34816.hpExp414019, ht := by decide },
  { original := ⟨34854, by norm_num⟩, p := 414031, hp := Block34816.hp414031, r := 166995, t := 331375, hrt := by decide, hc1 := Block34816.hc1414031, hpExp := Block34816.hpExp414031, ht := by decide },
  { original := ⟨34855, by norm_num⟩, p := 414049, hp := Block34816.hp414049, r := 261617, t := 384057, hrt := by decide, hc1 := Block34816.hc1414049, hpExp := Block34816.hpExp414049, ht := by decide },
  { original := ⟨34856, by norm_num⟩, p := 414061, hp := Block34816.hp414061, r := 226204, t := 288389, hrt := by decide, hc1 := Block34816.hc1414061, hpExp := Block34816.hpExp414061, ht := by decide },
  { original := ⟨34857, by norm_num⟩, p := 414083, hp := Block34816.hp414083, r := 179698, t := 3001, hrt := by decide, hc1 := Block34816.hc1414083, hpExp := Block34816.hpExp414083, ht := by decide },
  { original := ⟨34858, by norm_num⟩, p := 414097, hp := Block34816.hp414097, r := 211258, t := 277007, hrt := by decide, hc1 := Block34816.hc1414097, hpExp := Block34816.hpExp414097, ht := by decide },
  { original := ⟨34859, by norm_num⟩, p := 414097, hp := Block34816.hp414097, r := 259004, t := 32430, hrt := by decide, hc1 := Block34816.hc1414097, hpExp := Block34816.hpExp414097, ht := by decide },
  { original := ⟨34860, by norm_num⟩, p := 414097, hp := Block34816.hp414097, r := 265131, t := 104660, hrt := by decide, hc1 := Block34816.hc1414097, hpExp := Block34816.hpExp414097, ht := by decide },
  { original := ⟨34861, by norm_num⟩, p := 414101, hp := Block34816.hp414101, r := 385463, t := 138665, hrt := by decide, hc1 := Block34816.hc1414101, hpExp := Block34816.hpExp414101, ht := by decide },
  { original := ⟨34862, by norm_num⟩, p := 414107, hp := Block34816.hp414107, r := 148337, t := 14633, hrt := by decide, hc1 := Block34816.hc1414107, hpExp := Block34816.hpExp414107, ht := by decide },
  { original := ⟨34863, by norm_num⟩, p := 414109, hp := Block34816.hp414109, r := 208377, t := 136387, hrt := by decide, hc1 := Block34816.hc1414109, hpExp := Block34816.hpExp414109, ht := by decide },
  { original := ⟨34864, by norm_num⟩, p := 414109, hp := Block34816.hp414109, r := 268523, t := 103059, hrt := by decide, hc1 := Block34816.hc1414109, hpExp := Block34816.hpExp414109, ht := by decide },
  { original := ⟨34865, by norm_num⟩, p := 414109, hp := Block34816.hp414109, r := 384924, t := 174663, hrt := by decide, hc1 := Block34816.hc1414109, hpExp := Block34816.hpExp414109, ht := by decide },
  { original := ⟨34866, by norm_num⟩, p := 414131, hp := Block34816.hp414131, r := 380773, t := 295669, hrt := by decide, hc1 := Block34816.hc1414131, hpExp := Block34816.hpExp414131, ht := by decide },
  { original := ⟨34867, by norm_num⟩, p := 414157, hp := Block34816.hp414157, r := 171684, t := 230647, hrt := by decide, hc1 := Block34816.hc1414157, hpExp := Block34816.hpExp414157, ht := by decide },
  { original := ⟨34868, by norm_num⟩, p := 414157, hp := Block34816.hp414157, r := 181601, t := 77009, hrt := by decide, hc1 := Block34816.hc1414157, hpExp := Block34816.hpExp414157, ht := by decide },
  { original := ⟨34869, by norm_num⟩, p := 414157, hp := Block34816.hp414157, r := 329005, t := 106501, hrt := by decide, hc1 := Block34816.hc1414157, hpExp := Block34816.hpExp414157, ht := by decide },
  { original := ⟨34870, by norm_num⟩, p := 414179, hp := Block34816.hp414179, r := 58127, t := 55906, hrt := by decide, hc1 := Block34816.hc1414179, hpExp := Block34816.hpExp414179, ht := by decide },
  { original := ⟨34871, by norm_num⟩, p := 414199, hp := Block34816.hp414199, r := 61200, t := 283436, hrt := by decide, hc1 := Block34816.hc1414199, hpExp := Block34816.hpExp414199, ht := by decide },
  { original := ⟨34872, by norm_num⟩, p := 414199, hp := Block34816.hp414199, r := 207293, t := 256551, hrt := by decide, hc1 := Block34816.hc1414199, hpExp := Block34816.hpExp414199, ht := by decide },
  { original := ⟨34873, by norm_num⟩, p := 414199, hp := Block34816.hp414199, r := 397524, t := 288411, hrt := by decide, hc1 := Block34816.hc1414199, hpExp := Block34816.hpExp414199, ht := by decide },
  { original := ⟨34874, by norm_num⟩, p := 414203, hp := Block34816.hp414203, r := 326466, t := 104463, hrt := by decide, hc1 := Block34816.hc1414203, hpExp := Block34816.hpExp414203, ht := by decide },
  { original := ⟨34875, by norm_num⟩, p := 414217, hp := Block34816.hp414217, r := 14770, t := 242264, hrt := by decide, hc1 := Block34816.hc1414217, hpExp := Block34816.hpExp414217, ht := by decide },
  { original := ⟨34876, by norm_num⟩, p := 414259, hp := Block34816.hp414259, r := 150592, t := 409196, hrt := by decide, hc1 := Block34816.hc1414259, hpExp := Block34816.hpExp414259, ht := by decide },
  { original := ⟨34877, by norm_num⟩, p := 414259, hp := Block34816.hp414259, r := 166021, t := 43954, hrt := by decide, hc1 := Block34816.hc1414259, hpExp := Block34816.hpExp414259, ht := by decide },
  { original := ⟨34878, by norm_num⟩, p := 414259, hp := Block34816.hp414259, r := 167732, t := 375368, hrt := by decide, hc1 := Block34816.hc1414259, hpExp := Block34816.hpExp414259, ht := by decide },
  { original := ⟨34879, by norm_num⟩, p := 414269, hp := Block34816.hp414269, r := 187877, t := 65426, hrt := by decide, hc1 := Block34816.hc1414269, hpExp := Block34816.hpExp414269, ht := by decide },
  { original := ⟨34880, by norm_num⟩, p := 414283, hp := Block34816.hp414283, r := 113883, t := 40618, hrt := by decide, hc1 := Block34816.hc1414283, hpExp := Block34816.hpExp414283, ht := by decide },
  { original := ⟨34881, by norm_num⟩, p := 414311, hp := Block34816.hp414311, r := 386957, t := 161861, hrt := by decide, hc1 := Block34816.hc1414311, hpExp := Block34816.hpExp414311, ht := by decide },
  { original := ⟨34882, by norm_num⟩, p := 414313, hp := Block34816.hp414313, r := 265820, t := 39304, hrt := by decide, hc1 := Block34816.hc1414313, hpExp := Block34816.hpExp414313, ht := by decide },
  { original := ⟨34883, by norm_num⟩, p := 414331, hp := Block34816.hp414331, r := 84287, t := 49934, hrt := by decide, hc1 := Block34816.hc1414331, hpExp := Block34816.hpExp414331, ht := by decide },
  { original := ⟨34884, by norm_num⟩, p := 414347, hp := Block34816.hp414347, r := 18857, t := 386465, hrt := by decide, hc1 := Block34816.hc1414347, hpExp := Block34816.hpExp414347, ht := by decide },
  { original := ⟨34885, by norm_num⟩, p := 414389, hp := Block34816.hp414389, r := 25043, t := 412827, hrt := by decide, hc1 := Block34816.hc1414389, hpExp := Block34816.hpExp414389, ht := by decide },
  { original := ⟨34886, by norm_num⟩, p := 414397, hp := Block34816.hp414397, r := 380061, t := 174604, hrt := by decide, hc1 := Block34816.hc1414397, hpExp := Block34816.hpExp414397, ht := by decide },
  { original := ⟨34887, by norm_num⟩, p := 414431, hp := Block34816.hp414431, r := 325321, t := 275048, hrt := by decide, hc1 := Block34816.hc1414431, hpExp := Block34816.hpExp414431, ht := by decide },
  { original := ⟨34888, by norm_num⟩, p := 414451, hp := Block34816.hp414451, r := 276061, t := 34772, hrt := by decide, hc1 := Block34816.hc1414451, hpExp := Block34816.hpExp414451, ht := by decide },
  { original := ⟨34889, by norm_num⟩, p := 414467, hp := Block34816.hp414467, r := 55179, t := 332592, hrt := by decide, hc1 := Block34816.hc1414467, hpExp := Block34816.hpExp414467, ht := by decide },
  { original := ⟨34890, by norm_num⟩, p := 414487, hp := Block34816.hp414487, r := 114839, t := 190249, hrt := by decide, hc1 := Block34816.hc1414487, hpExp := Block34816.hpExp414487, ht := by decide },
  { original := ⟨34891, by norm_num⟩, p := 414487, hp := Block34816.hp414487, r := 154455, t := 409418, hrt := by decide, hc1 := Block34816.hc1414487, hpExp := Block34816.hpExp414487, ht := by decide },
  { original := ⟨34892, by norm_num⟩, p := 414487, hp := Block34816.hp414487, r := 209067, t := 229307, hrt := by decide, hc1 := Block34816.hc1414487, hpExp := Block34816.hpExp414487, ht := by decide },
  { original := ⟨34893, by norm_num⟩, p := 414553, hp := Block34816.hp414553, r := 286144, t := 44818, hrt := by decide, hc1 := Block34816.hc1414553, hpExp := Block34816.hpExp414553, ht := by decide },
  { original := ⟨34894, by norm_num⟩, p := 414559, hp := Block34816.hp414559, r := 3990, t := 154265, hrt := by decide, hc1 := Block34816.hc1414559, hpExp := Block34816.hpExp414559, ht := by decide },
  { original := ⟨34895, by norm_num⟩, p := 414559, hp := Block34816.hp414559, r := 141701, t := 242301, hrt := by decide, hc1 := Block34816.hc1414559, hpExp := Block34816.hpExp414559, ht := by decide },
  { original := ⟨34896, by norm_num⟩, p := 414559, hp := Block34816.hp414559, r := 227818, t := 17993, hrt := by decide, hc1 := Block34816.hc1414559, hpExp := Block34816.hpExp414559, ht := by decide },
  { original := ⟨34897, by norm_num⟩, p := 414607, hp := Block34816.hp414607, r := 227502, t := 250000, hrt := by decide, hc1 := Block34816.hc1414607, hpExp := Block34816.hpExp414607, ht := by decide },
  { original := ⟨34898, by norm_num⟩, p := 414611, hp := Block34816.hp414611, r := 373041, t := 109136, hrt := by decide, hc1 := Block34816.hc1414611, hpExp := Block34816.hpExp414611, ht := by decide },
  { original := ⟨34899, by norm_num⟩, p := 414629, hp := Block34816.hp414629, r := 11913, t := 314700, hrt := by decide, hc1 := Block34816.hc1414629, hpExp := Block34816.hpExp414629, ht := by decide },
  { original := ⟨34900, by norm_num⟩, p := 414643, hp := Block34816.hp414643, r := 222594, t := 322173, hrt := by decide, hc1 := Block34816.hc1414643, hpExp := Block34816.hpExp414643, ht := by decide },
  { original := ⟨34901, by norm_num⟩, p := 414679, hp := Block34816.hp414679, r := 49166, t := 274677, hrt := by decide, hc1 := Block34816.hc1414679, hpExp := Block34816.hpExp414679, ht := by decide },
  { original := ⟨34902, by norm_num⟩, p := 414683, hp := Block34816.hp414683, r := 306134, t := 268492, hrt := by decide, hc1 := Block34816.hc1414683, hpExp := Block34816.hpExp414683, ht := by decide },
  { original := ⟨34903, by norm_num⟩, p := 414691, hp := Block34816.hp414691, r := 2899, t := 378428, hrt := by decide, hc1 := Block34816.hc1414691, hpExp := Block34816.hpExp414691, ht := by decide },
  { original := ⟨34904, by norm_num⟩, p := 414691, hp := Block34816.hp414691, r := 185898, t := 163341, hrt := by decide, hc1 := Block34816.hc1414691, hpExp := Block34816.hpExp414691, ht := by decide },
  { original := ⟨34905, by norm_num⟩, p := 414691, hp := Block34816.hp414691, r := 306264, t := 287613, hrt := by decide, hc1 := Block34816.hc1414691, hpExp := Block34816.hpExp414691, ht := by decide },
  { original := ⟨34906, by norm_num⟩, p := 414703, hp := Block34816.hp414703, r := 237445, t := 351256, hrt := by decide, hc1 := Block34816.hc1414703, hpExp := Block34816.hpExp414703, ht := by decide },
  { original := ⟨34907, by norm_num⟩, p := 414707, hp := Block34816.hp414707, r := 94821, t := 236724, hrt := by decide, hc1 := Block34816.hc1414707, hpExp := Block34816.hpExp414707, ht := by decide },
  { original := ⟨34908, by norm_num⟩, p := 414709, hp := Block34816.hp414709, r := 6673, t := 219055, hrt := by decide, hc1 := Block34816.hc1414709, hpExp := Block34816.hpExp414709, ht := by decide },
  { original := ⟨34909, by norm_num⟩, p := 414721, hp := Block34816.hp414721, r := 247504, t := 8400, hrt := by decide, hc1 := Block34816.hc1414721, hpExp := Block34816.hpExp414721, ht := by decide },
  { original := ⟨34910, by norm_num⟩, p := 414721, hp := Block34816.hp414721, r := 283353, t := 155861, hrt := by decide, hc1 := Block34816.hc1414721, hpExp := Block34816.hpExp414721, ht := by decide },
  { original := ⟨34911, by norm_num⟩, p := 414721, hp := Block34816.hp414721, r := 314099, t := 250460, hrt := by decide, hc1 := Block34816.hc1414721, hpExp := Block34816.hpExp414721, ht := by decide },
  { original := ⟨34912, by norm_num⟩, p := 414731, hp := Block34816.hp414731, r := 264468, t := 366023, hrt := by decide, hc1 := Block34816.hc1414731, hpExp := Block34816.hpExp414731, ht := by decide },
  { original := ⟨34913, by norm_num⟩, p := 414763, hp := Block34816.hp414763, r := 238216, t := 291967, hrt := by decide, hc1 := Block34816.hc1414763, hpExp := Block34816.hpExp414763, ht := by decide },
  { original := ⟨34914, by norm_num⟩, p := 414767, hp := Block34816.hp414767, r := 293963, t := 200412, hrt := by decide, hc1 := Block34816.hc1414767, hpExp := Block34816.hpExp414767, ht := by decide },
  { original := ⟨34915, by norm_num⟩, p := 414779, hp := Block34816.hp414779, r := 85157, t := 257681, hrt := by decide, hc1 := Block34816.hc1414779, hpExp := Block34816.hpExp414779, ht := by decide },
  { original := ⟨34916, by norm_num⟩, p := 414793, hp := Block34816.hp414793, r := 29702, t := 206291, hrt := by decide, hc1 := Block34816.hc1414793, hpExp := Block34816.hpExp414793, ht := by decide },
  { original := ⟨34917, by norm_num⟩, p := 414803, hp := Block34816.hp414803, r := 368445, t := 24962, hrt := by decide, hc1 := Block34816.hc1414803, hpExp := Block34816.hpExp414803, ht := by decide },
  { original := ⟨34918, by norm_num⟩, p := 414809, hp := Block34816.hp414809, r := 315188, t := 117451, hrt := by decide, hc1 := Block34816.hc1414809, hpExp := Block34816.hpExp414809, ht := by decide },
  { original := ⟨34919, by norm_num⟩, p := 414833, hp := Block34816.hp414833, r := 332851, t := 232766, hrt := by decide, hc1 := Block34816.hc1414833, hpExp := Block34816.hpExp414833, ht := by decide },
  { original := ⟨34920, by norm_num⟩, p := 414857, hp := Block34816.hp414857, r := 16216, t := 155270, hrt := by decide, hc1 := Block34816.hc1414857, hpExp := Block34816.hpExp414857, ht := by decide },
  { original := ⟨34921, by norm_num⟩, p := 414871, hp := Block34816.hp414871, r := 20157, t := 309321, hrt := by decide, hc1 := Block34816.hc1414871, hpExp := Block34816.hpExp414871, ht := by decide },
  { original := ⟨34922, by norm_num⟩, p := 414871, hp := Block34816.hp414871, r := 237338, t := 160556, hrt := by decide, hc1 := Block34816.hc1414871, hpExp := Block34816.hpExp414871, ht := by decide },
  { original := ⟨34923, by norm_num⟩, p := 414871, hp := Block34816.hp414871, r := 268970, t := 359865, hrt := by decide, hc1 := Block34816.hc1414871, hpExp := Block34816.hpExp414871, ht := by decide },
  { original := ⟨34924, by norm_num⟩, p := 414893, hp := Block34816.hp414893, r := 323902, t := 66282, hrt := by decide, hc1 := Block34816.hc1414893, hpExp := Block34816.hpExp414893, ht := by decide },
  { original := ⟨34925, by norm_num⟩, p := 414899, hp := Block34816.hp414899, r := 309094, t := 45711, hrt := by decide, hc1 := Block34816.hc1414899, hpExp := Block34816.hpExp414899, ht := by decide },
  { original := ⟨34926, by norm_num⟩, p := 414913, hp := Block34816.hp414913, r := 318740, t := 370721, hrt := by decide, hc1 := Block34816.hc1414913, hpExp := Block34816.hpExp414913, ht := by decide },
  { original := ⟨34927, by norm_num⟩, p := 414929, hp := Block34816.hp414929, r := 134225, t := 340959, hrt := by decide, hc1 := Block34816.hc1414929, hpExp := Block34816.hpExp414929, ht := by decide },
  { original := ⟨34928, by norm_num⟩, p := 414959, hp := Block34816.hp414959, r := 143433, t := 32725, hrt := by decide, hc1 := Block34816.hc1414959, hpExp := Block34816.hpExp414959, ht := by decide },
  { original := ⟨34929, by norm_num⟩, p := 414971, hp := Block34816.hp414971, r := 361378, t := 325, hrt := by decide, hc1 := Block34816.hc1414971, hpExp := Block34816.hpExp414971, ht := by decide },
  { original := ⟨34930, by norm_num⟩, p := 414977, hp := Block34816.hp414977, r := 65210, t := 162335, hrt := by decide, hc1 := Block34816.hc1414977, hpExp := Block34816.hpExp414977, ht := by decide },
  { original := ⟨34931, by norm_num⟩, p := 415013, hp := Block34816.hp415013, r := 277414, t := 264968, hrt := by decide, hc1 := Block34816.hc1415013, hpExp := Block34816.hpExp415013, ht := by decide },
  { original := ⟨34932, by norm_num⟩, p := 415013, hp := Block34816.hp415013, r := 368771, t := 136470, hrt := by decide, hc1 := Block34816.hc1415013, hpExp := Block34816.hpExp415013, ht := by decide },
  { original := ⟨34933, by norm_num⟩, p := 415013, hp := Block34816.hp415013, r := 408716, t := 13575, hrt := by decide, hc1 := Block34816.hc1415013, hpExp := Block34816.hpExp415013, ht := by decide },
  { original := ⟨34934, by norm_num⟩, p := 415031, hp := Block34816.hp415031, r := 168280, t := 398793, hrt := by decide, hc1 := Block34816.hc1415031, hpExp := Block34816.hpExp415031, ht := by decide },
  { original := ⟨34935, by norm_num⟩, p := 415031, hp := Block34816.hp415031, r := 272723, t := 158972, hrt := by decide, hc1 := Block34816.hc1415031, hpExp := Block34816.hpExp415031, ht := by decide },
  { original := ⟨34936, by norm_num⟩, p := 415031, hp := Block34816.hp415031, r := 370324, t := 272297, hrt := by decide, hc1 := Block34816.hc1415031, hpExp := Block34816.hpExp415031, ht := by decide },
  { original := ⟨34937, by norm_num⟩, p := 415039, hp := Block34816.hp415039, r := 191951, t := 22989, hrt := by decide, hc1 := Block34816.hc1415039, hpExp := Block34816.hpExp415039, ht := by decide },
  { original := ⟨34938, by norm_num⟩, p := 415073, hp := Block34816.hp415073, r := 18381, t := 361232, hrt := by decide, hc1 := Block34816.hc1415073, hpExp := Block34816.hpExp415073, ht := by decide },
  { original := ⟨34939, by norm_num⟩, p := 415097, hp := Block34816.hp415097, r := 63034, t := 120246, hrt := by decide, hc1 := Block34816.hc1415097, hpExp := Block34816.hpExp415097, ht := by decide },
  { original := ⟨34940, by norm_num⟩, p := 415097, hp := Block34816.hp415097, r := 298814, t := 17023, hrt := by decide, hc1 := Block34816.hc1415097, hpExp := Block34816.hpExp415097, ht := by decide },
  { original := ⟨34941, by norm_num⟩, p := 415097, hp := Block34816.hp415097, r := 364003, t := 277828, hrt := by decide, hc1 := Block34816.hc1415097, hpExp := Block34816.hpExp415097, ht := by decide },
  { original := ⟨34942, by norm_num⟩, p := 415109, hp := Block34816.hp415109, r := 192808, t := 362344, hrt := by decide, hc1 := Block34816.hc1415109, hpExp := Block34816.hpExp415109, ht := by decide },
  { original := ⟨34943, by norm_num⟩, p := 415133, hp := Block34816.hp415133, r := 94200, t := 16342, hrt := by decide, hc1 := Block34816.hc1415133, hpExp := Block34816.hpExp415133, ht := by decide },
  { original := ⟨34944, by norm_num⟩, p := 415141, hp := Block34816.hp415141, r := 215620, t := 124944, hrt := by decide, hc1 := Block34816.hc1415141, hpExp := Block34816.hpExp415141, ht := by decide },
  { original := ⟨34945, by norm_num⟩, p := 415153, hp := Block34816.hp415153, r := 90014, t := 249185, hrt := by decide, hc1 := Block34816.hc1415153, hpExp := Block34816.hpExp415153, ht := by decide },
  { original := ⟨34946, by norm_num⟩, p := 415153, hp := Block34816.hp415153, r := 128806, t := 308083, hrt := by decide, hc1 := Block34816.hc1415153, hpExp := Block34816.hpExp415153, ht := by decide },
  { original := ⟨34947, by norm_num⟩, p := 415153, hp := Block34816.hp415153, r := 358363, t := 273038, hrt := by decide, hc1 := Block34816.hc1415153, hpExp := Block34816.hpExp415153, ht := by decide },
  { original := ⟨34948, by norm_num⟩, p := 415187, hp := Block34816.hp415187, r := 26416, t := 48643, hrt := by decide, hc1 := Block34816.hc1415187, hpExp := Block34816.hpExp415187, ht := by decide },
  { original := ⟨34949, by norm_num⟩, p := 415187, hp := Block34816.hp415187, r := 288720, t := 18597, hrt := by decide, hc1 := Block34816.hc1415187, hpExp := Block34816.hpExp415187, ht := by decide },
  { original := ⟨34950, by norm_num⟩, p := 415187, hp := Block34816.hp415187, r := 302504, t := 347947, hrt := by decide, hc1 := Block34816.hc1415187, hpExp := Block34816.hpExp415187, ht := by decide },
  { original := ⟨34951, by norm_num⟩, p := 415201, hp := Block34816.hp415201, r := 60029, t := 403696, hrt := by decide, hc1 := Block34816.hc1415201, hpExp := Block34816.hpExp415201, ht := by decide },
  { original := ⟨34952, by norm_num⟩, p := 415201, hp := Block34816.hp415201, r := 227398, t := 111212, hrt := by decide, hc1 := Block34816.hc1415201, hpExp := Block34816.hpExp415201, ht := by decide },
  { original := ⟨34953, by norm_num⟩, p := 415201, hp := Block34816.hp415201, r := 336238, t := 315494, hrt := by decide, hc1 := Block34816.hc1415201, hpExp := Block34816.hpExp415201, ht := by decide },
  { original := ⟨34954, by norm_num⟩, p := 415271, hp := Block34816.hp415271, r := 2255, t := 340321, hrt := by decide, hc1 := Block34816.hc1415271, hpExp := Block34816.hpExp415271, ht := by decide },
  { original := ⟨34955, by norm_num⟩, p := 415273, hp := Block34816.hp415273, r := 9645, t := 199227, hrt := by decide, hc1 := Block34816.hc1415273, hpExp := Block34816.hpExp415273, ht := by decide },
  { original := ⟨34956, by norm_num⟩, p := 415273, hp := Block34816.hp415273, r := 241574, t := 297100, hrt := by decide, hc1 := Block34816.hc1415273, hpExp := Block34816.hpExp415273, ht := by decide },
  { original := ⟨34957, by norm_num⟩, p := 415273, hp := Block34816.hp415273, r := 245180, t := 334219, hrt := by decide, hc1 := Block34816.hc1415273, hpExp := Block34816.hpExp415273, ht := by decide },
  { original := ⟨34958, by norm_num⟩, p := 415319, hp := Block34816.hp415319, r := 339325, t := 25806, hrt := by decide, hc1 := Block34816.hc1415319, hpExp := Block34816.hpExp415319, ht := by decide },
  { original := ⟨34959, by norm_num⟩, p := 415409, hp := Block34816.hp415409, r := 23382, t := 355797, hrt := by decide, hc1 := Block34816.hc1415409, hpExp := Block34816.hpExp415409, ht := by decide },
  { original := ⟨34960, by norm_num⟩, p := 415409, hp := Block34816.hp415409, r := 172441, t := 322035, hrt := by decide, hc1 := Block34816.hc1415409, hpExp := Block34816.hpExp415409, ht := by decide },
  { original := ⟨34961, by norm_num⟩, p := 415409, hp := Block34816.hp415409, r := 314306, t := 152986, hrt := by decide, hc1 := Block34816.hc1415409, hpExp := Block34816.hpExp415409, ht := by decide },
  { original := ⟨34962, by norm_num⟩, p := 415427, hp := Block34816.hp415427, r := 320660, t := 186386, hrt := by decide, hc1 := Block34816.hc1415427, hpExp := Block34816.hpExp415427, ht := by decide },
  { original := ⟨34963, by norm_num⟩, p := 415447, hp := Block34816.hp415447, r := 152522, t := 303960, hrt := by decide, hc1 := Block34816.hc1415447, hpExp := Block34816.hpExp415447, ht := by decide },
  { original := ⟨34964, by norm_num⟩, p := 415469, hp := Block34816.hp415469, r := 18806, t := 291839, hrt := by decide, hc1 := Block34816.hc1415469, hpExp := Block34816.hpExp415469, ht := by decide },
  { original := ⟨34965, by norm_num⟩, p := 415477, hp := Block34816.hp415477, r := 378408, t := 400088, hrt := by decide, hc1 := Block34816.hc1415477, hpExp := Block34816.hpExp415477, ht := by decide },
  { original := ⟨34966, by norm_num⟩, p := 415489, hp := Block34816.hp415489, r := 73254, t := 324979, hrt := by decide, hc1 := Block34816.hc1415489, hpExp := Block34816.hpExp415489, ht := by decide },
  { original := ⟨34967, by norm_num⟩, p := 415507, hp := Block34816.hp415507, r := 200373, t := 369874, hrt := by decide, hc1 := Block34816.hc1415507, hpExp := Block34816.hpExp415507, ht := by decide },
  { original := ⟨34968, by norm_num⟩, p := 415517, hp := Block34816.hp415517, r := 357247, t := 390404, hrt := by decide, hc1 := Block34816.hc1415517, hpExp := Block34816.hpExp415517, ht := by decide },
  { original := ⟨34969, by norm_num⟩, p := 415523, hp := Block34816.hp415523, r := 278430, t := 405861, hrt := by decide, hc1 := Block34816.hc1415523, hpExp := Block34816.hpExp415523, ht := by decide },
  { original := ⟨34970, by norm_num⟩, p := 415523, hp := Block34816.hp415523, r := 325390, t := 259835, hrt := by decide, hc1 := Block34816.hc1415523, hpExp := Block34816.hpExp415523, ht := by decide },
  { original := ⟨34971, by norm_num⟩, p := 415523, hp := Block34816.hp415523, r := 333762, t := 165350, hrt := by decide, hc1 := Block34816.hc1415523, hpExp := Block34816.hpExp415523, ht := by decide },
  { original := ⟨34972, by norm_num⟩, p := 415553, hp := Block34816.hp415553, r := 19182, t := 210557, hrt := by decide, hc1 := Block34816.hc1415553, hpExp := Block34816.hpExp415553, ht := by decide },
  { original := ⟨34973, by norm_num⟩, p := 415553, hp := Block34816.hp415553, r := 207583, t := 320714, hrt := by decide, hc1 := Block34816.hc1415553, hpExp := Block34816.hpExp415553, ht := by decide },
  { original := ⟨34974, by norm_num⟩, p := 415553, hp := Block34816.hp415553, r := 301764, t := 299835, hrt := by decide, hc1 := Block34816.hc1415553, hpExp := Block34816.hpExp415553, ht := by decide },
  { original := ⟨34975, by norm_num⟩, p := 415559, hp := Block34816.hp415559, r := 67736, t := 149254, hrt := by decide, hc1 := Block34816.hc1415559, hpExp := Block34816.hpExp415559, ht := by decide },
  { original := ⟨34976, by norm_num⟩, p := 415559, hp := Block34816.hp415559, r := 113563, t := 370211, hrt := by decide, hc1 := Block34816.hc1415559, hpExp := Block34816.hpExp415559, ht := by decide },
  { original := ⟨34977, by norm_num⟩, p := 415559, hp := Block34816.hp415559, r := 366047, t := 311653, hrt := by decide, hc1 := Block34816.hc1415559, hpExp := Block34816.hpExp415559, ht := by decide },
  { original := ⟨34978, by norm_num⟩, p := 415567, hp := Block34816.hp415567, r := 169325, t := 321740, hrt := by decide, hc1 := Block34816.hc1415567, hpExp := Block34816.hpExp415567, ht := by decide },
  { original := ⟨34979, by norm_num⟩, p := 415567, hp := Block34816.hp415567, r := 228938, t := 248773, hrt := by decide, hc1 := Block34816.hc1415567, hpExp := Block34816.hpExp415567, ht := by decide },
  { original := ⟨34980, by norm_num⟩, p := 415567, hp := Block34816.hp415567, r := 245468, t := 260621, hrt := by decide, hc1 := Block34816.hc1415567, hpExp := Block34816.hpExp415567, ht := by decide },
  { original := ⟨34981, by norm_num⟩, p := 415603, hp := Block34816.hp415603, r := 412462, t := 318493, hrt := by decide, hc1 := Block34816.hc1415603, hpExp := Block34816.hpExp415603, ht := by decide },
  { original := ⟨34982, by norm_num⟩, p := 415607, hp := Block34816.hp415607, r := 203026, t := 389232, hrt := by decide, hc1 := Block34816.hc1415607, hpExp := Block34816.hpExp415607, ht := by decide },
  { original := ⟨34983, by norm_num⟩, p := 415609, hp := Block34816.hp415609, r := 221158, t := 226812, hrt := by decide, hc1 := Block34816.hc1415609, hpExp := Block34816.hpExp415609, ht := by decide },
  { original := ⟨34984, by norm_num⟩, p := 415609, hp := Block34816.hp415609, r := 363931, t := 267651, hrt := by decide, hc1 := Block34816.hc1415609, hpExp := Block34816.hpExp415609, ht := by decide },
  { original := ⟨34985, by norm_num⟩, p := 415609, hp := Block34816.hp415609, r := 382006, t := 336755, hrt := by decide, hc1 := Block34816.hc1415609, hpExp := Block34816.hpExp415609, ht := by decide },
  { original := ⟨34986, by norm_num⟩, p := 415627, hp := Block34816.hp415627, r := 181917, t := 287327, hrt := by decide, hc1 := Block34816.hc1415627, hpExp := Block34816.hpExp415627, ht := by decide },
  { original := ⟨34987, by norm_num⟩, p := 415631, hp := Block34816.hp415631, r := 13026, t := 290720, hrt := by decide, hc1 := Block34816.hc1415631, hpExp := Block34816.hpExp415631, ht := by decide },
  { original := ⟨34988, by norm_num⟩, p := 415631, hp := Block34816.hp415631, r := 202769, t := 359248, hrt := by decide, hc1 := Block34816.hc1415631, hpExp := Block34816.hpExp415631, ht := by decide },
  { original := ⟨34989, by norm_num⟩, p := 415631, hp := Block34816.hp415631, r := 365477, t := 181294, hrt := by decide, hc1 := Block34816.hc1415631, hpExp := Block34816.hpExp415631, ht := by decide },
  { original := ⟨34990, by norm_num⟩, p := 415643, hp := Block34816.hp415643, r := 251213, t := 344289, hrt := by decide, hc1 := Block34816.hc1415643, hpExp := Block34816.hpExp415643, ht := by decide },
  { original := ⟨34991, by norm_num⟩, p := 415661, hp := Block34816.hp415661, r := 407811, t := 90120, hrt := by decide, hc1 := Block34816.hc1415661, hpExp := Block34816.hpExp415661, ht := by decide },
  { original := ⟨34992, by norm_num⟩, p := 415669, hp := Block34816.hp415669, r := 134660, t := 328820, hrt := by decide, hc1 := Block34816.hc1415669, hpExp := Block34816.hpExp415669, ht := by decide },
  { original := ⟨34993, by norm_num⟩, p := 415687, hp := Block34816.hp415687, r := 182309, t := 300006, hrt := by decide, hc1 := Block34816.hc1415687, hpExp := Block34816.hpExp415687, ht := by decide },
  { original := ⟨34994, by norm_num⟩, p := 415697, hp := Block34816.hp415697, r := 121488, t := 26462, hrt := by decide, hc1 := Block34816.hc1415697, hpExp := Block34816.hpExp415697, ht := by decide },
  { original := ⟨34995, by norm_num⟩, p := 415717, hp := Block34816.hp415717, r := 367218, t := 140655, hrt := by decide, hc1 := Block34816.hc1415717, hpExp := Block34816.hpExp415717, ht := by decide },
  { original := ⟨34996, by norm_num⟩, p := 415729, hp := Block34816.hp415729, r := 90167, t := 382379, hrt := by decide, hc1 := Block34816.hc1415729, hpExp := Block34816.hpExp415729, ht := by decide },
  { original := ⟨34997, by norm_num⟩, p := 415759, hp := Block34816.hp415759, r := 161200, t := 229447, hrt := by decide, hc1 := Block34816.hc1415759, hpExp := Block34816.hpExp415759, ht := by decide },
  { original := ⟨34998, by norm_num⟩, p := 415783, hp := Block34816.hp415783, r := 81874, t := 252869, hrt := by decide, hc1 := Block34816.hc1415783, hpExp := Block34816.hpExp415783, ht := by decide },
  { original := ⟨34999, by norm_num⟩, p := 415787, hp := Block34816.hp415787, r := 121053, t := 226425, hrt := by decide, hc1 := Block34816.hc1415787, hpExp := Block34816.hpExp415787, ht := by decide },
  { original := ⟨35000, by norm_num⟩, p := 415787, hp := Block34816.hp415787, r := 155395, t := 183778, hrt := by decide, hc1 := Block34816.hc1415787, hpExp := Block34816.hpExp415787, ht := by decide },
  { original := ⟨35001, by norm_num⟩, p := 415787, hp := Block34816.hp415787, r := 300282, t := 5584, hrt := by decide, hc1 := Block34816.hc1415787, hpExp := Block34816.hpExp415787, ht := by decide },
  { original := ⟨35002, by norm_num⟩, p := 415799, hp := Block34816.hp415799, r := 76374, t := 182619, hrt := by decide, hc1 := Block34816.hc1415799, hpExp := Block34816.hpExp415799, ht := by decide },
  { original := ⟨35003, by norm_num⟩, p := 415799, hp := Block34816.hp415799, r := 121083, t := 414099, hrt := by decide, hc1 := Block34816.hc1415799, hpExp := Block34816.hpExp415799, ht := by decide },
  { original := ⟨35004, by norm_num⟩, p := 415799, hp := Block34816.hp415799, r := 349457, t := 234880, hrt := by decide, hc1 := Block34816.hc1415799, hpExp := Block34816.hpExp415799, ht := by decide },
  { original := ⟨35005, by norm_num⟩, p := 415819, hp := Block34816.hp415819, r := 187490, t := 405517, hrt := by decide, hc1 := Block34816.hc1415819, hpExp := Block34816.hpExp415819, ht := by decide },
  { original := ⟨35006, by norm_num⟩, p := 415823, hp := Block34816.hp415823, r := 312713, t := 146238, hrt := by decide, hc1 := Block34816.hc1415823, hpExp := Block34816.hpExp415823, ht := by decide },
  { original := ⟨35007, by norm_num⟩, p := 415823, hp := Block34816.hp415823, r := 346098, t := 113106, hrt := by decide, hc1 := Block34816.hc1415823, hpExp := Block34816.hpExp415823, ht := by decide },
  { original := ⟨35008, by norm_num⟩, p := 415823, hp := Block34816.hp415823, r := 397514, t := 156479, hrt := by decide, hc1 := Block34816.hc1415823, hpExp := Block34816.hpExp415823, ht := by decide },
  { original := ⟨35009, by norm_num⟩, p := 415879, hp := Block34816.hp415879, r := 60380, t := 159029, hrt := by decide, hc1 := Block34816.hc1415879, hpExp := Block34816.hpExp415879, ht := by decide },
  { original := ⟨35010, by norm_num⟩, p := 415949, hp := Block34816.hp415949, r := 240877, t := 59008, hrt := by decide, hc1 := Block34816.hc1415949, hpExp := Block34816.hpExp415949, ht := by decide },
  { original := ⟨35011, by norm_num⟩, p := 415951, hp := Block34816.hp415951, r := 240170, t := 175978, hrt := by decide, hc1 := Block34816.hc1415951, hpExp := Block34816.hpExp415951, ht := by decide },
  { original := ⟨35012, by norm_num⟩, p := 415969, hp := Block34816.hp415969, r := 4139, t := 189847, hrt := by decide, hc1 := Block34816.hc1415969, hpExp := Block34816.hpExp415969, ht := by decide },
  { original := ⟨35013, by norm_num⟩, p := 415979, hp := Block34816.hp415979, r := 28517, t := 364645, hrt := by decide, hc1 := Block34816.hc1415979, hpExp := Block34816.hpExp415979, ht := by decide },
  { original := ⟨35014, by norm_num⟩, p := 415979, hp := Block34816.hp415979, r := 160164, t := 4523, hrt := by decide, hc1 := Block34816.hc1415979, hpExp := Block34816.hpExp415979, ht := by decide },
  { original := ⟨35015, by norm_num⟩, p := 415979, hp := Block34816.hp415979, r := 180585, t := 46811, hrt := by decide, hc1 := Block34816.hc1415979, hpExp := Block34816.hpExp415979, ht := by decide },
  { original := ⟨35016, by norm_num⟩, p := 416011, hp := Block34816.hp416011, r := 293293, t := 350605, hrt := by decide, hc1 := Block34816.hc1416011, hpExp := Block34816.hpExp416011, ht := by decide },
  { original := ⟨35017, by norm_num⟩, p := 416023, hp := Block34816.hp416023, r := 87426, t := 370627, hrt := by decide, hc1 := Block34816.hc1416023, hpExp := Block34816.hpExp416023, ht := by decide },
  { original := ⟨35018, by norm_num⟩, p := 416071, hp := Block34816.hp416071, r := 242105, t := 171379, hrt := by decide, hc1 := Block34816.hc1416071, hpExp := Block34816.hpExp416071, ht := by decide },
  { original := ⟨35019, by norm_num⟩, p := 416089, hp := Block34816.hp416089, r := 363075, t := 253012, hrt := by decide, hc1 := Block34816.hc1416089, hpExp := Block34816.hpExp416089, ht := by decide },
  { original := ⟨35020, by norm_num⟩, p := 416149, hp := Block34816.hp416149, r := 186875, t := 85981, hrt := by decide, hc1 := Block34816.hc1416149, hpExp := Block34816.hpExp416149, ht := by decide },
  { original := ⟨35021, by norm_num⟩, p := 416149, hp := Block34816.hp416149, r := 318065, t := 42469, hrt := by decide, hc1 := Block34816.hc1416149, hpExp := Block34816.hpExp416149, ht := by decide },
  { original := ⟨35022, by norm_num⟩, p := 416149, hp := Block34816.hp416149, r := 399166, t := 287699, hrt := by decide, hc1 := Block34816.hc1416149, hpExp := Block34816.hpExp416149, ht := by decide },
  { original := ⟨35023, by norm_num⟩, p := 416159, hp := Block34816.hp416159, r := 34642, t := 6571, hrt := by decide, hc1 := Block34816.hc1416159, hpExp := Block34816.hpExp416159, ht := by decide },
  { original := ⟨35024, by norm_num⟩, p := 416167, hp := Block34816.hp416167, r := 157750, t := 390300, hrt := by decide, hc1 := Block34816.hc1416167, hpExp := Block34816.hpExp416167, ht := by decide },
  { original := ⟨35025, by norm_num⟩, p := 416167, hp := Block34816.hp416167, r := 297731, t := 19932, hrt := by decide, hc1 := Block34816.hc1416167, hpExp := Block34816.hpExp416167, ht := by decide },
  { original := ⟨35026, by norm_num⟩, p := 416167, hp := Block34816.hp416167, r := 345146, t := 5935, hrt := by decide, hc1 := Block34816.hc1416167, hpExp := Block34816.hpExp416167, ht := by decide },
  { original := ⟨35027, by norm_num⟩, p := 416201, hp := Block34816.hp416201, r := 208451, t := 204009, hrt := by decide, hc1 := Block34816.hc1416201, hpExp := Block34816.hpExp416201, ht := by decide },
  { original := ⟨35028, by norm_num⟩, p := 416201, hp := Block34816.hp416201, r := 215929, t := 99390, hrt := by decide, hc1 := Block34816.hc1416201, hpExp := Block34816.hpExp416201, ht := by decide },
  { original := ⟨35029, by norm_num⟩, p := 416201, hp := Block34816.hp416201, r := 285465, t := 112802, hrt := by decide, hc1 := Block34816.hc1416201, hpExp := Block34816.hpExp416201, ht := by decide },
  { original := ⟨35030, by norm_num⟩, p := 416239, hp := Block34816.hp416239, r := 343441, t := 113384, hrt := by decide, hc1 := Block34816.hc1416239, hpExp := Block34816.hpExp416239, ht := by decide },
  { original := ⟨35031, by norm_num⟩, p := 416257, hp := Block34816.hp416257, r := 177948, t := 185989, hrt := by decide, hc1 := Block34816.hc1416257, hpExp := Block34816.hpExp416257, ht := by decide },
  { original := ⟨35032, by norm_num⟩, p := 416263, hp := Block34816.hp416263, r := 394307, t := 40059, hrt := by decide, hc1 := Block34816.hc1416263, hpExp := Block34816.hpExp416263, ht := by decide },
  { original := ⟨35033, by norm_num⟩, p := 416291, hp := Block34816.hp416291, r := 100933, t := 281460, hrt := by decide, hc1 := Block34816.hc1416291, hpExp := Block34816.hpExp416291, ht := by decide },
  { original := ⟨35034, by norm_num⟩, p := 416291, hp := Block34816.hp416291, r := 161090, t := 343193, hrt := by decide, hc1 := Block34816.hc1416291, hpExp := Block34816.hpExp416291, ht := by decide },
  { original := ⟨35035, by norm_num⟩, p := 416291, hp := Block34816.hp416291, r := 389991, t := 207929, hrt := by decide, hc1 := Block34816.hc1416291, hpExp := Block34816.hpExp416291, ht := by decide },
  { original := ⟨35036, by norm_num⟩, p := 416387, hp := Block34816.hp416387, r := 60163, t := 170657, hrt := by decide, hc1 := Block34816.hc1416387, hpExp := Block34816.hpExp416387, ht := by decide },
  { original := ⟨35037, by norm_num⟩, p := 416389, hp := Block34816.hp416389, r := 313974, t := 246932, hrt := by decide, hc1 := Block34816.hc1416389, hpExp := Block34816.hpExp416389, ht := by decide },
  { original := ⟨35038, by norm_num⟩, p := 416393, hp := Block34816.hp416393, r := 113622, t := 116463, hrt := by decide, hc1 := Block34816.hc1416393, hpExp := Block34816.hpExp416393, ht := by decide },
  { original := ⟨35039, by norm_num⟩, p := 416393, hp := Block34816.hp416393, r := 160142, t := 159761, hrt := by decide, hc1 := Block34816.hc1416393, hpExp := Block34816.hpExp416393, ht := by decide },
  { original := ⟨35040, by norm_num⟩, p := 416393, hp := Block34816.hp416393, r := 395075, t := 140169, hrt := by decide, hc1 := Block34816.hc1416393, hpExp := Block34816.hpExp416393, ht := by decide },
  { original := ⟨35041, by norm_num⟩, p := 416399, hp := Block34816.hp416399, r := 291037, t := 154829, hrt := by decide, hc1 := Block34816.hc1416399, hpExp := Block34816.hpExp416399, ht := by decide },
  { original := ⟨35042, by norm_num⟩, p := 416413, hp := Block34816.hp416413, r := 54290, t := 137329, hrt := by decide, hc1 := Block34816.hc1416413, hpExp := Block34816.hpExp416413, ht := by decide },
  { original := ⟨35043, by norm_num⟩, p := 416417, hp := Block34816.hp416417, r := 332536, t := 346901, hrt := by decide, hc1 := Block34816.hc1416417, hpExp := Block34816.hpExp416417, ht := by decide },
  { original := ⟨35044, by norm_num⟩, p := 416419, hp := Block34816.hp416419, r := 174526, t := 318162, hrt := by decide, hc1 := Block34816.hc1416419, hpExp := Block34816.hpExp416419, ht := by decide },
  { original := ⟨35045, by norm_num⟩, p := 416443, hp := Block34816.hp416443, r := 121854, t := 60673, hrt := by decide, hc1 := Block34816.hc1416443, hpExp := Block34816.hpExp416443, ht := by decide },
  { original := ⟨35046, by norm_num⟩, p := 416459, hp := Block34816.hp416459, r := 266181, t := 1210, hrt := by decide, hc1 := Block34816.hc1416459, hpExp := Block34816.hpExp416459, ht := by decide },
  { original := ⟨35047, by norm_num⟩, p := 416473, hp := Block34816.hp416473, r := 196175, t := 396241, hrt := by decide, hc1 := Block34816.hc1416473, hpExp := Block34816.hpExp416473, ht := by decide },
  { original := ⟨35048, by norm_num⟩, p := 416477, hp := Block34816.hp416477, r := 344845, t := 179793, hrt := by decide, hc1 := Block34816.hc1416477, hpExp := Block34816.hpExp416477, ht := by decide },
  { original := ⟨35049, by norm_num⟩, p := 416491, hp := Block34816.hp416491, r := 216405, t := 117566, hrt := by decide, hc1 := Block34816.hc1416491, hpExp := Block34816.hpExp416491, ht := by decide },
  { original := ⟨35050, by norm_num⟩, p := 416501, hp := Block34816.hp416501, r := 85844, t := 96150, hrt := by decide, hc1 := Block34816.hc1416501, hpExp := Block34816.hpExp416501, ht := by decide },
  { original := ⟨35051, by norm_num⟩, p := 416501, hp := Block34816.hp416501, r := 177959, t := 10075, hrt := by decide, hc1 := Block34816.hc1416501, hpExp := Block34816.hpExp416501, ht := by decide },
  { original := ⟨35052, by norm_num⟩, p := 416501, hp := Block34816.hp416501, r := 412382, t := 310276, hrt := by decide, hc1 := Block34816.hc1416501, hpExp := Block34816.hpExp416501, ht := by decide },
  { original := ⟨35053, by norm_num⟩, p := 416503, hp := Block34816.hp416503, r := 45090, t := 388664, hrt := by decide, hc1 := Block34816.hc1416503, hpExp := Block34816.hpExp416503, ht := by decide },
  { original := ⟨35054, by norm_num⟩, p := 416503, hp := Block34816.hp416503, r := 200343, t := 211007, hrt := by decide, hc1 := Block34816.hc1416503, hpExp := Block34816.hpExp416503, ht := by decide },
  { original := ⟨35055, by norm_num⟩, p := 416503, hp := Block34816.hp416503, r := 328881, t := 233335, hrt := by decide, hc1 := Block34816.hc1416503, hpExp := Block34816.hpExp416503, ht := by decide },
  { original := ⟨35056, by norm_num⟩, p := 416531, hp := Block34816.hp416531, r := 23857, t := 51058, hrt := by decide, hc1 := Block34816.hc1416531, hpExp := Block34816.hpExp416531, ht := by decide },
  { original := ⟨35057, by norm_num⟩, p := 416531, hp := Block34816.hp416531, r := 129688, t := 90595, hrt := by decide, hc1 := Block34816.hc1416531, hpExp := Block34816.hpExp416531, ht := by decide },
  { original := ⟨35058, by norm_num⟩, p := 416531, hp := Block34816.hp416531, r := 241710, t := 274878, hrt := by decide, hc1 := Block34816.hc1416531, hpExp := Block34816.hpExp416531, ht := by decide },
  { original := ⟨35059, by norm_num⟩, p := 416543, hp := Block34816.hp416543, r := 173653, t := 301698, hrt := by decide, hc1 := Block34816.hc1416543, hpExp := Block34816.hpExp416543, ht := by decide },
  { original := ⟨35060, by norm_num⟩, p := 416593, hp := Block34816.hp416593, r := 223051, t := 208386, hrt := by decide, hc1 := Block34816.hc1416593, hpExp := Block34816.hpExp416593, ht := by decide },
  { original := ⟨35061, by norm_num⟩, p := 416621, hp := Block34816.hp416621, r := 173269, t := 214165, hrt := by decide, hc1 := Block34816.hc1416621, hpExp := Block34816.hpExp416621, ht := by decide },
  { original := ⟨35062, by norm_num⟩, p := 416623, hp := Block34816.hp416623, r := 102200, t := 313307, hrt := by decide, hc1 := Block34816.hc1416623, hpExp := Block34816.hpExp416623, ht := by decide },
  { original := ⟨35063, by norm_num⟩, p := 416629, hp := Block34816.hp416629, r := 261251, t := 235340, hrt := by decide, hc1 := Block34816.hc1416629, hpExp := Block34816.hpExp416629, ht := by decide },
  { original := ⟨35064, by norm_num⟩, p := 416659, hp := Block34816.hp416659, r := 356848, t := 174575, hrt := by decide, hc1 := Block34816.hc1416659, hpExp := Block34816.hpExp416659, ht := by decide },
  { original := ⟨35065, by norm_num⟩, p := 416677, hp := Block34816.hp416677, r := 46068, t := 377763, hrt := by decide, hc1 := Block34816.hc1416677, hpExp := Block34816.hpExp416677, ht := by decide },
  { original := ⟨35066, by norm_num⟩, p := 416677, hp := Block34816.hp416677, r := 63930, t := 115123, hrt := by decide, hc1 := Block34816.hc1416677, hpExp := Block34816.hpExp416677, ht := by decide },
  { original := ⟨35067, by norm_num⟩, p := 416677, hp := Block34816.hp416677, r := 381689, t := 340468, hrt := by decide, hc1 := Block34816.hc1416677, hpExp := Block34816.hpExp416677, ht := by decide },
  { original := ⟨35068, by norm_num⟩, p := 416693, hp := Block34816.hp416693, r := 268533, t := 13834, hrt := by decide, hc1 := Block34816.hc1416693, hpExp := Block34816.hpExp416693, ht := by decide },
  { original := ⟨35069, by norm_num⟩, p := 416797, hp := Block34816.hp416797, r := 353908, t := 16570, hrt := by decide, hc1 := Block34816.hc1416797, hpExp := Block34816.hpExp416797, ht := by decide },
  { original := ⟨35070, by norm_num⟩, p := 416821, hp := Block34816.hp416821, r := 42520, t := 89268, hrt := by decide, hc1 := Block34816.hc1416821, hpExp := Block34816.hpExp416821, ht := by decide },
  { original := ⟨35071, by norm_num⟩, p := 416821, hp := Block34816.hp416821, r := 193908, t := 235551, hrt := by decide, hc1 := Block34816.hc1416821, hpExp := Block34816.hpExp416821, ht := by decide },
  { original := ⟨35072, by norm_num⟩, p := 416821, hp := Block34816.hp416821, r := 242244, t := 92002, hrt := by decide, hc1 := Block34816.hc1416821, hpExp := Block34816.hpExp416821, ht := by decide },
  { original := ⟨35073, by norm_num⟩, p := 416833, hp := Block34816.hp416833, r := 41881, t := 335452, hrt := by decide, hc1 := Block34816.hc1416833, hpExp := Block34816.hpExp416833, ht := by decide },
  { original := ⟨35074, by norm_num⟩, p := 416833, hp := Block34816.hp416833, r := 98940, t := 315062, hrt := by decide, hc1 := Block34816.hc1416833, hpExp := Block34816.hpExp416833, ht := by decide },
  { original := ⟨35075, by norm_num⟩, p := 416833, hp := Block34816.hp416833, r := 229709, t := 183152, hrt := by decide, hc1 := Block34816.hc1416833, hpExp := Block34816.hpExp416833, ht := by decide },
  { original := ⟨35076, by norm_num⟩, p := 416849, hp := Block34816.hp416849, r := 277247, t := 325587, hrt := by decide, hc1 := Block34816.hc1416849, hpExp := Block34816.hpExp416849, ht := by decide },
  { original := ⟨35077, by norm_num⟩, p := 416851, hp := Block34816.hp416851, r := 165456, t := 162326, hrt := by decide, hc1 := Block34816.hc1416851, hpExp := Block34816.hpExp416851, ht := by decide },
  { original := ⟨35078, by norm_num⟩, p := 416873, hp := Block34816.hp416873, r := 10749, t := 384651, hrt := by decide, hc1 := Block34816.hc1416873, hpExp := Block34816.hpExp416873, ht := by decide },
  { original := ⟨35079, by norm_num⟩, p := 416881, hp := Block34816.hp416881, r := 276368, t := 264301, hrt := by decide, hc1 := Block34816.hc1416881, hpExp := Block34816.hpExp416881, ht := by decide },
  { original := ⟨35080, by norm_num⟩, p := 416947, hp := Block34816.hp416947, r := 197880, t := 121385, hrt := by decide, hc1 := Block34816.hc1416947, hpExp := Block34816.hpExp416947, ht := by decide },
  { original := ⟨35081, by norm_num⟩, p := 416957, hp := Block34816.hp416957, r := 333459, t := 385958, hrt := by decide, hc1 := Block34816.hc1416957, hpExp := Block34816.hpExp416957, ht := by decide },
  { original := ⟨35082, by norm_num⟩, p := 416963, hp := Block34816.hp416963, r := 139294, t := 116307, hrt := by decide, hc1 := Block34816.hc1416963, hpExp := Block34816.hpExp416963, ht := by decide },
  { original := ⟨35083, by norm_num⟩, p := 417007, hp := Block34816.hp417007, r := 86929, t := 292455, hrt := by decide, hc1 := Block34816.hc1417007, hpExp := Block34816.hpExp417007, ht := by decide },
  { original := ⟨35084, by norm_num⟩, p := 417019, hp := Block34816.hp417019, r := 92409, t := 127594, hrt := by decide, hc1 := Block34816.hc1417019, hpExp := Block34816.hpExp417019, ht := by decide },
  { original := ⟨35085, by norm_num⟩, p := 417019, hp := Block34816.hp417019, r := 165086, t := 385970, hrt := by decide, hc1 := Block34816.hc1417019, hpExp := Block34816.hpExp417019, ht := by decide },
  { original := ⟨35086, by norm_num⟩, p := 417019, hp := Block34816.hp417019, r := 293989, t := 320474, hrt := by decide, hc1 := Block34816.hc1417019, hpExp := Block34816.hpExp417019, ht := by decide },
  { original := ⟨35087, by norm_num⟩, p := 417037, hp := Block34816.hp417037, r := 20129, t := 88181, hrt := by decide, hc1 := Block34816.hc1417037, hpExp := Block34816.hpExp417037, ht := by decide },
  { original := ⟨35088, by norm_num⟩, p := 417037, hp := Block34816.hp417037, r := 31395, t := 151981, hrt := by decide, hc1 := Block34816.hc1417037, hpExp := Block34816.hpExp417037, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime34816 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert34816 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert34816_original : CertSeq 34816 cert34816 := by intro i; fin_cases i <;> rfl

theorem cert34816_rawRoot (i : Fin 256) : rawEval (cert34816 i).p (cert34816 i).r = 0 := by
  exact cert_rawRoot (cert34816 i)

@[simp] theorem prime34816_absNorm (i : Fin 256) :
    (prime34816 i).asIdeal.absNorm = (cert34816 i).p := by
  simp [prime34816]

@[simp] theorem prime34816_inertiaDeg (i : Fin 256) :
    (prime34816 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime34816]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert34816_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert34816_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime34816_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime34816_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
