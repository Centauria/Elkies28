import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block57600
theorem hp716693 : Nat.Prime 716693 := by norm_num
theorem hc1716693 : (K28Cubic.c1 : ZMod 716693) ≠ 0 := by decide
theorem hpExp716693 : ¬ 716693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716713 : Nat.Prime 716713 := by norm_num
theorem hc1716713 : (K28Cubic.c1 : ZMod 716713) ≠ 0 := by decide
theorem hpExp716713 : ¬ 716713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716731 : Nat.Prime 716731 := by norm_num
theorem hc1716731 : (K28Cubic.c1 : ZMod 716731) ≠ 0 := by decide
theorem hpExp716731 : ¬ 716731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716741 : Nat.Prime 716741 := by norm_num
theorem hc1716741 : (K28Cubic.c1 : ZMod 716741) ≠ 0 := by decide
theorem hpExp716741 : ¬ 716741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716743 : Nat.Prime 716743 := by norm_num
theorem hc1716743 : (K28Cubic.c1 : ZMod 716743) ≠ 0 := by decide
theorem hpExp716743 : ¬ 716743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716809 : Nat.Prime 716809 := by norm_num
theorem hc1716809 : (K28Cubic.c1 : ZMod 716809) ≠ 0 := by decide
theorem hpExp716809 : ¬ 716809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716819 : Nat.Prime 716819 := by norm_num
theorem hc1716819 : (K28Cubic.c1 : ZMod 716819) ≠ 0 := by decide
theorem hpExp716819 : ¬ 716819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716857 : Nat.Prime 716857 := by norm_num
theorem hc1716857 : (K28Cubic.c1 : ZMod 716857) ≠ 0 := by decide
theorem hpExp716857 : ¬ 716857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716861 : Nat.Prime 716861 := by norm_num
theorem hc1716861 : (K28Cubic.c1 : ZMod 716861) ≠ 0 := by decide
theorem hpExp716861 : ¬ 716861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716897 : Nat.Prime 716897 := by norm_num
theorem hc1716897 : (K28Cubic.c1 : ZMod 716897) ≠ 0 := by decide
theorem hpExp716897 : ¬ 716897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716917 : Nat.Prime 716917 := by norm_num
theorem hc1716917 : (K28Cubic.c1 : ZMod 716917) ≠ 0 := by decide
theorem hpExp716917 : ¬ 716917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716929 : Nat.Prime 716929 := by norm_num
theorem hc1716929 : (K28Cubic.c1 : ZMod 716929) ≠ 0 := by decide
theorem hpExp716929 : ¬ 716929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716951 : Nat.Prime 716951 := by norm_num
theorem hc1716951 : (K28Cubic.c1 : ZMod 716951) ≠ 0 := by decide
theorem hpExp716951 : ¬ 716951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716981 : Nat.Prime 716981 := by norm_num
theorem hc1716981 : (K28Cubic.c1 : ZMod 716981) ≠ 0 := by decide
theorem hpExp716981 : ¬ 716981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp716987 : Nat.Prime 716987 := by norm_num
theorem hc1716987 : (K28Cubic.c1 : ZMod 716987) ≠ 0 := by decide
theorem hpExp716987 : ¬ 716987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 716987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717047 : Nat.Prime 717047 := by norm_num
theorem hc1717047 : (K28Cubic.c1 : ZMod 717047) ≠ 0 := by decide
theorem hpExp717047 : ¬ 717047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717089 : Nat.Prime 717089 := by norm_num
theorem hc1717089 : (K28Cubic.c1 : ZMod 717089) ≠ 0 := by decide
theorem hpExp717089 : ¬ 717089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717103 : Nat.Prime 717103 := by norm_num
theorem hc1717103 : (K28Cubic.c1 : ZMod 717103) ≠ 0 := by decide
theorem hpExp717103 : ¬ 717103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717109 : Nat.Prime 717109 := by norm_num
theorem hc1717109 : (K28Cubic.c1 : ZMod 717109) ≠ 0 := by decide
theorem hpExp717109 : ¬ 717109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717113 : Nat.Prime 717113 := by norm_num
theorem hc1717113 : (K28Cubic.c1 : ZMod 717113) ≠ 0 := by decide
theorem hpExp717113 : ¬ 717113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717127 : Nat.Prime 717127 := by norm_num
theorem hc1717127 : (K28Cubic.c1 : ZMod 717127) ≠ 0 := by decide
theorem hpExp717127 : ¬ 717127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717139 : Nat.Prime 717139 := by norm_num
theorem hc1717139 : (K28Cubic.c1 : ZMod 717139) ≠ 0 := by decide
theorem hpExp717139 : ¬ 717139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717161 : Nat.Prime 717161 := by norm_num
theorem hc1717161 : (K28Cubic.c1 : ZMod 717161) ≠ 0 := by decide
theorem hpExp717161 : ¬ 717161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717229 : Nat.Prime 717229 := by norm_num
theorem hc1717229 : (K28Cubic.c1 : ZMod 717229) ≠ 0 := by decide
theorem hpExp717229 : ¬ 717229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717259 : Nat.Prime 717259 := by norm_num
theorem hc1717259 : (K28Cubic.c1 : ZMod 717259) ≠ 0 := by decide
theorem hpExp717259 : ¬ 717259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717271 : Nat.Prime 717271 := by norm_num
theorem hc1717271 : (K28Cubic.c1 : ZMod 717271) ≠ 0 := by decide
theorem hpExp717271 : ¬ 717271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717323 : Nat.Prime 717323 := by norm_num
theorem hc1717323 : (K28Cubic.c1 : ZMod 717323) ≠ 0 := by decide
theorem hpExp717323 : ¬ 717323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717331 : Nat.Prime 717331 := by norm_num
theorem hc1717331 : (K28Cubic.c1 : ZMod 717331) ≠ 0 := by decide
theorem hpExp717331 : ¬ 717331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717341 : Nat.Prime 717341 := by norm_num
theorem hc1717341 : (K28Cubic.c1 : ZMod 717341) ≠ 0 := by decide
theorem hpExp717341 : ¬ 717341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717413 : Nat.Prime 717413 := by norm_num
theorem hc1717413 : (K28Cubic.c1 : ZMod 717413) ≠ 0 := by decide
theorem hpExp717413 : ¬ 717413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717419 : Nat.Prime 717419 := by norm_num
theorem hc1717419 : (K28Cubic.c1 : ZMod 717419) ≠ 0 := by decide
theorem hpExp717419 : ¬ 717419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717427 : Nat.Prime 717427 := by norm_num
theorem hc1717427 : (K28Cubic.c1 : ZMod 717427) ≠ 0 := by decide
theorem hpExp717427 : ¬ 717427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717443 : Nat.Prime 717443 := by norm_num
theorem hc1717443 : (K28Cubic.c1 : ZMod 717443) ≠ 0 := by decide
theorem hpExp717443 : ¬ 717443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717449 : Nat.Prime 717449 := by norm_num
theorem hc1717449 : (K28Cubic.c1 : ZMod 717449) ≠ 0 := by decide
theorem hpExp717449 : ¬ 717449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717463 : Nat.Prime 717463 := by norm_num
theorem hc1717463 : (K28Cubic.c1 : ZMod 717463) ≠ 0 := by decide
theorem hpExp717463 : ¬ 717463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717511 : Nat.Prime 717511 := by norm_num
theorem hc1717511 : (K28Cubic.c1 : ZMod 717511) ≠ 0 := by decide
theorem hpExp717511 : ¬ 717511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717529 : Nat.Prime 717529 := by norm_num
theorem hc1717529 : (K28Cubic.c1 : ZMod 717529) ≠ 0 := by decide
theorem hpExp717529 : ¬ 717529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717533 : Nat.Prime 717533 := by norm_num
theorem hc1717533 : (K28Cubic.c1 : ZMod 717533) ≠ 0 := by decide
theorem hpExp717533 : ¬ 717533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717551 : Nat.Prime 717551 := by norm_num
theorem hc1717551 : (K28Cubic.c1 : ZMod 717551) ≠ 0 := by decide
theorem hpExp717551 : ¬ 717551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717559 : Nat.Prime 717559 := by norm_num
theorem hc1717559 : (K28Cubic.c1 : ZMod 717559) ≠ 0 := by decide
theorem hpExp717559 : ¬ 717559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717581 : Nat.Prime 717581 := by norm_num
theorem hc1717581 : (K28Cubic.c1 : ZMod 717581) ≠ 0 := by decide
theorem hpExp717581 : ¬ 717581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717631 : Nat.Prime 717631 := by norm_num
theorem hc1717631 : (K28Cubic.c1 : ZMod 717631) ≠ 0 := by decide
theorem hpExp717631 : ¬ 717631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717653 : Nat.Prime 717653 := by norm_num
theorem hc1717653 : (K28Cubic.c1 : ZMod 717653) ≠ 0 := by decide
theorem hpExp717653 : ¬ 717653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717659 : Nat.Prime 717659 := by norm_num
theorem hc1717659 : (K28Cubic.c1 : ZMod 717659) ≠ 0 := by decide
theorem hpExp717659 : ¬ 717659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717667 : Nat.Prime 717667 := by norm_num
theorem hc1717667 : (K28Cubic.c1 : ZMod 717667) ≠ 0 := by decide
theorem hpExp717667 : ¬ 717667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717679 : Nat.Prime 717679 := by norm_num
theorem hc1717679 : (K28Cubic.c1 : ZMod 717679) ≠ 0 := by decide
theorem hpExp717679 : ¬ 717679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717697 : Nat.Prime 717697 := by norm_num
theorem hc1717697 : (K28Cubic.c1 : ZMod 717697) ≠ 0 := by decide
theorem hpExp717697 : ¬ 717697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717719 : Nat.Prime 717719 := by norm_num
theorem hc1717719 : (K28Cubic.c1 : ZMod 717719) ≠ 0 := by decide
theorem hpExp717719 : ¬ 717719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717803 : Nat.Prime 717803 := by norm_num
theorem hc1717803 : (K28Cubic.c1 : ZMod 717803) ≠ 0 := by decide
theorem hpExp717803 : ¬ 717803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717817 : Nat.Prime 717817 := by norm_num
theorem hc1717817 : (K28Cubic.c1 : ZMod 717817) ≠ 0 := by decide
theorem hpExp717817 : ¬ 717817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717841 : Nat.Prime 717841 := by norm_num
theorem hc1717841 : (K28Cubic.c1 : ZMod 717841) ≠ 0 := by decide
theorem hpExp717841 : ¬ 717841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717883 : Nat.Prime 717883 := by norm_num
theorem hc1717883 : (K28Cubic.c1 : ZMod 717883) ≠ 0 := by decide
theorem hpExp717883 : ¬ 717883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717887 : Nat.Prime 717887 := by norm_num
theorem hc1717887 : (K28Cubic.c1 : ZMod 717887) ≠ 0 := by decide
theorem hpExp717887 : ¬ 717887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717919 : Nat.Prime 717919 := by norm_num
theorem hc1717919 : (K28Cubic.c1 : ZMod 717919) ≠ 0 := by decide
theorem hpExp717919 : ¬ 717919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717967 : Nat.Prime 717967 := by norm_num
theorem hc1717967 : (K28Cubic.c1 : ZMod 717967) ≠ 0 := by decide
theorem hpExp717967 : ¬ 717967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717979 : Nat.Prime 717979 := by norm_num
theorem hc1717979 : (K28Cubic.c1 : ZMod 717979) ≠ 0 := by decide
theorem hpExp717979 : ¬ 717979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp717989 : Nat.Prime 717989 := by norm_num
theorem hc1717989 : (K28Cubic.c1 : ZMod 717989) ≠ 0 := by decide
theorem hpExp717989 : ¬ 717989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 717989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718007 : Nat.Prime 718007 := by norm_num
theorem hc1718007 : (K28Cubic.c1 : ZMod 718007) ≠ 0 := by decide
theorem hpExp718007 : ¬ 718007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718051 : Nat.Prime 718051 := by norm_num
theorem hc1718051 : (K28Cubic.c1 : ZMod 718051) ≠ 0 := by decide
theorem hpExp718051 : ¬ 718051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718093 : Nat.Prime 718093 := by norm_num
theorem hc1718093 : (K28Cubic.c1 : ZMod 718093) ≠ 0 := by decide
theorem hpExp718093 : ¬ 718093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718121 : Nat.Prime 718121 := by norm_num
theorem hc1718121 : (K28Cubic.c1 : ZMod 718121) ≠ 0 := by decide
theorem hpExp718121 : ¬ 718121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718139 : Nat.Prime 718139 := by norm_num
theorem hc1718139 : (K28Cubic.c1 : ZMod 718139) ≠ 0 := by decide
theorem hpExp718139 : ¬ 718139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718163 : Nat.Prime 718163 := by norm_num
theorem hc1718163 : (K28Cubic.c1 : ZMod 718163) ≠ 0 := by decide
theorem hpExp718163 : ¬ 718163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718169 : Nat.Prime 718169 := by norm_num
theorem hc1718169 : (K28Cubic.c1 : ZMod 718169) ≠ 0 := by decide
theorem hpExp718169 : ¬ 718169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718171 : Nat.Prime 718171 := by norm_num
theorem hc1718171 : (K28Cubic.c1 : ZMod 718171) ≠ 0 := by decide
theorem hpExp718171 : ¬ 718171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718241 : Nat.Prime 718241 := by norm_num
theorem hc1718241 : (K28Cubic.c1 : ZMod 718241) ≠ 0 := by decide
theorem hpExp718241 : ¬ 718241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718271 : Nat.Prime 718271 := by norm_num
theorem hc1718271 : (K28Cubic.c1 : ZMod 718271) ≠ 0 := by decide
theorem hpExp718271 : ¬ 718271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718303 : Nat.Prime 718303 := by norm_num
theorem hc1718303 : (K28Cubic.c1 : ZMod 718303) ≠ 0 := by decide
theorem hpExp718303 : ¬ 718303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718321 : Nat.Prime 718321 := by norm_num
theorem hc1718321 : (K28Cubic.c1 : ZMod 718321) ≠ 0 := by decide
theorem hpExp718321 : ¬ 718321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718331 : Nat.Prime 718331 := by norm_num
theorem hc1718331 : (K28Cubic.c1 : ZMod 718331) ≠ 0 := by decide
theorem hpExp718331 : ¬ 718331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718337 : Nat.Prime 718337 := by norm_num
theorem hc1718337 : (K28Cubic.c1 : ZMod 718337) ≠ 0 := by decide
theorem hpExp718337 : ¬ 718337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718357 : Nat.Prime 718357 := by norm_num
theorem hc1718357 : (K28Cubic.c1 : ZMod 718357) ≠ 0 := by decide
theorem hpExp718357 : ¬ 718357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718381 : Nat.Prime 718381 := by norm_num
theorem hc1718381 : (K28Cubic.c1 : ZMod 718381) ≠ 0 := by decide
theorem hpExp718381 : ¬ 718381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718391 : Nat.Prime 718391 := by norm_num
theorem hc1718391 : (K28Cubic.c1 : ZMod 718391) ≠ 0 := by decide
theorem hpExp718391 : ¬ 718391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718411 : Nat.Prime 718411 := by norm_num
theorem hc1718411 : (K28Cubic.c1 : ZMod 718411) ≠ 0 := by decide
theorem hpExp718411 : ¬ 718411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718423 : Nat.Prime 718423 := by norm_num
theorem hc1718423 : (K28Cubic.c1 : ZMod 718423) ≠ 0 := by decide
theorem hpExp718423 : ¬ 718423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718427 : Nat.Prime 718427 := by norm_num
theorem hc1718427 : (K28Cubic.c1 : ZMod 718427) ≠ 0 := by decide
theorem hpExp718427 : ¬ 718427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718433 : Nat.Prime 718433 := by norm_num
theorem hc1718433 : (K28Cubic.c1 : ZMod 718433) ≠ 0 := by decide
theorem hpExp718433 : ¬ 718433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718453 : Nat.Prime 718453 := by norm_num
theorem hc1718453 : (K28Cubic.c1 : ZMod 718453) ≠ 0 := by decide
theorem hpExp718453 : ¬ 718453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718457 : Nat.Prime 718457 := by norm_num
theorem hc1718457 : (K28Cubic.c1 : ZMod 718457) ≠ 0 := by decide
theorem hpExp718457 : ¬ 718457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718541 : Nat.Prime 718541 := by norm_num
theorem hc1718541 : (K28Cubic.c1 : ZMod 718541) ≠ 0 := by decide
theorem hpExp718541 : ¬ 718541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718547 : Nat.Prime 718547 := by norm_num
theorem hc1718547 : (K28Cubic.c1 : ZMod 718547) ≠ 0 := by decide
theorem hpExp718547 : ¬ 718547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718559 : Nat.Prime 718559 := by norm_num
theorem hc1718559 : (K28Cubic.c1 : ZMod 718559) ≠ 0 := by decide
theorem hpExp718559 : ¬ 718559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718579 : Nat.Prime 718579 := by norm_num
theorem hc1718579 : (K28Cubic.c1 : ZMod 718579) ≠ 0 := by decide
theorem hpExp718579 : ¬ 718579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718603 : Nat.Prime 718603 := by norm_num
theorem hc1718603 : (K28Cubic.c1 : ZMod 718603) ≠ 0 := by decide
theorem hpExp718603 : ¬ 718603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718621 : Nat.Prime 718621 := by norm_num
theorem hc1718621 : (K28Cubic.c1 : ZMod 718621) ≠ 0 := by decide
theorem hpExp718621 : ¬ 718621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718633 : Nat.Prime 718633 := by norm_num
theorem hc1718633 : (K28Cubic.c1 : ZMod 718633) ≠ 0 := by decide
theorem hpExp718633 : ¬ 718633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718657 : Nat.Prime 718657 := by norm_num
theorem hc1718657 : (K28Cubic.c1 : ZMod 718657) ≠ 0 := by decide
theorem hpExp718657 : ¬ 718657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718661 : Nat.Prime 718661 := by norm_num
theorem hc1718661 : (K28Cubic.c1 : ZMod 718661) ≠ 0 := by decide
theorem hpExp718661 : ¬ 718661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718723 : Nat.Prime 718723 := by norm_num
theorem hc1718723 : (K28Cubic.c1 : ZMod 718723) ≠ 0 := by decide
theorem hpExp718723 : ¬ 718723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718747 : Nat.Prime 718747 := by norm_num
theorem hc1718747 : (K28Cubic.c1 : ZMod 718747) ≠ 0 := by decide
theorem hpExp718747 : ¬ 718747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718759 : Nat.Prime 718759 := by norm_num
theorem hc1718759 : (K28Cubic.c1 : ZMod 718759) ≠ 0 := by decide
theorem hpExp718759 : ¬ 718759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718801 : Nat.Prime 718801 := by norm_num
theorem hc1718801 : (K28Cubic.c1 : ZMod 718801) ≠ 0 := by decide
theorem hpExp718801 : ¬ 718801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718813 : Nat.Prime 718813 := by norm_num
theorem hc1718813 : (K28Cubic.c1 : ZMod 718813) ≠ 0 := by decide
theorem hpExp718813 : ¬ 718813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718871 : Nat.Prime 718871 := by norm_num
theorem hc1718871 : (K28Cubic.c1 : ZMod 718871) ≠ 0 := by decide
theorem hpExp718871 : ¬ 718871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718897 : Nat.Prime 718897 := by norm_num
theorem hc1718897 : (K28Cubic.c1 : ZMod 718897) ≠ 0 := by decide
theorem hpExp718897 : ¬ 718897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718901 : Nat.Prime 718901 := by norm_num
theorem hc1718901 : (K28Cubic.c1 : ZMod 718901) ≠ 0 := by decide
theorem hpExp718901 : ¬ 718901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718931 : Nat.Prime 718931 := by norm_num
theorem hc1718931 : (K28Cubic.c1 : ZMod 718931) ≠ 0 := by decide
theorem hpExp718931 : ¬ 718931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718973 : Nat.Prime 718973 := by norm_num
theorem hc1718973 : (K28Cubic.c1 : ZMod 718973) ≠ 0 := by decide
theorem hpExp718973 : ¬ 718973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp718999 : Nat.Prime 718999 := by norm_num
theorem hc1718999 : (K28Cubic.c1 : ZMod 718999) ≠ 0 := by decide
theorem hpExp718999 : ¬ 718999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 718999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719011 : Nat.Prime 719011 := by norm_num
theorem hc1719011 : (K28Cubic.c1 : ZMod 719011) ≠ 0 := by decide
theorem hpExp719011 : ¬ 719011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719041 : Nat.Prime 719041 := by norm_num
theorem hc1719041 : (K28Cubic.c1 : ZMod 719041) ≠ 0 := by decide
theorem hpExp719041 : ¬ 719041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719057 : Nat.Prime 719057 := by norm_num
theorem hc1719057 : (K28Cubic.c1 : ZMod 719057) ≠ 0 := by decide
theorem hpExp719057 : ¬ 719057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719063 : Nat.Prime 719063 := by norm_num
theorem hc1719063 : (K28Cubic.c1 : ZMod 719063) ≠ 0 := by decide
theorem hpExp719063 : ¬ 719063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719101 : Nat.Prime 719101 := by norm_num
theorem hc1719101 : (K28Cubic.c1 : ZMod 719101) ≠ 0 := by decide
theorem hpExp719101 : ¬ 719101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719119 : Nat.Prime 719119 := by norm_num
theorem hc1719119 : (K28Cubic.c1 : ZMod 719119) ≠ 0 := by decide
theorem hpExp719119 : ¬ 719119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719143 : Nat.Prime 719143 := by norm_num
theorem hc1719143 : (K28Cubic.c1 : ZMod 719143) ≠ 0 := by decide
theorem hpExp719143 : ¬ 719143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719149 : Nat.Prime 719149 := by norm_num
theorem hc1719149 : (K28Cubic.c1 : ZMod 719149) ≠ 0 := by decide
theorem hpExp719149 : ¬ 719149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719153 : Nat.Prime 719153 := by norm_num
theorem hc1719153 : (K28Cubic.c1 : ZMod 719153) ≠ 0 := by decide
theorem hpExp719153 : ¬ 719153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719177 : Nat.Prime 719177 := by norm_num
theorem hc1719177 : (K28Cubic.c1 : ZMod 719177) ≠ 0 := by decide
theorem hpExp719177 : ¬ 719177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719197 : Nat.Prime 719197 := by norm_num
theorem hc1719197 : (K28Cubic.c1 : ZMod 719197) ≠ 0 := by decide
theorem hpExp719197 : ¬ 719197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719203 : Nat.Prime 719203 := by norm_num
theorem hc1719203 : (K28Cubic.c1 : ZMod 719203) ≠ 0 := by decide
theorem hpExp719203 : ¬ 719203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719239 : Nat.Prime 719239 := by norm_num
theorem hc1719239 : (K28Cubic.c1 : ZMod 719239) ≠ 0 := by decide
theorem hpExp719239 : ¬ 719239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719267 : Nat.Prime 719267 := by norm_num
theorem hc1719267 : (K28Cubic.c1 : ZMod 719267) ≠ 0 := by decide
theorem hpExp719267 : ¬ 719267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719281 : Nat.Prime 719281 := by norm_num
theorem hc1719281 : (K28Cubic.c1 : ZMod 719281) ≠ 0 := by decide
theorem hpExp719281 : ¬ 719281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719297 : Nat.Prime 719297 := by norm_num
theorem hc1719297 : (K28Cubic.c1 : ZMod 719297) ≠ 0 := by decide
theorem hpExp719297 : ¬ 719297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719333 : Nat.Prime 719333 := by norm_num
theorem hc1719333 : (K28Cubic.c1 : ZMod 719333) ≠ 0 := by decide
theorem hpExp719333 : ¬ 719333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719351 : Nat.Prime 719351 := by norm_num
theorem hc1719351 : (K28Cubic.c1 : ZMod 719351) ≠ 0 := by decide
theorem hpExp719351 : ¬ 719351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719353 : Nat.Prime 719353 := by norm_num
theorem hc1719353 : (K28Cubic.c1 : ZMod 719353) ≠ 0 := by decide
theorem hpExp719353 : ¬ 719353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719413 : Nat.Prime 719413 := by norm_num
theorem hc1719413 : (K28Cubic.c1 : ZMod 719413) ≠ 0 := by decide
theorem hpExp719413 : ¬ 719413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719419 : Nat.Prime 719419 := by norm_num
theorem hc1719419 : (K28Cubic.c1 : ZMod 719419) ≠ 0 := by decide
theorem hpExp719419 : ¬ 719419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719441 : Nat.Prime 719441 := by norm_num
theorem hc1719441 : (K28Cubic.c1 : ZMod 719441) ≠ 0 := by decide
theorem hpExp719441 : ¬ 719441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719447 : Nat.Prime 719447 := by norm_num
theorem hc1719447 : (K28Cubic.c1 : ZMod 719447) ≠ 0 := by decide
theorem hpExp719447 : ¬ 719447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719503 : Nat.Prime 719503 := by norm_num
theorem hc1719503 : (K28Cubic.c1 : ZMod 719503) ≠ 0 := by decide
theorem hpExp719503 : ¬ 719503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719533 : Nat.Prime 719533 := by norm_num
theorem hc1719533 : (K28Cubic.c1 : ZMod 719533) ≠ 0 := by decide
theorem hpExp719533 : ¬ 719533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719567 : Nat.Prime 719567 := by norm_num
theorem hc1719567 : (K28Cubic.c1 : ZMod 719567) ≠ 0 := by decide
theorem hpExp719567 : ¬ 719567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719573 : Nat.Prime 719573 := by norm_num
theorem hc1719573 : (K28Cubic.c1 : ZMod 719573) ≠ 0 := by decide
theorem hpExp719573 : ¬ 719573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719633 : Nat.Prime 719633 := by norm_num
theorem hc1719633 : (K28Cubic.c1 : ZMod 719633) ≠ 0 := by decide
theorem hpExp719633 : ¬ 719633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719659 : Nat.Prime 719659 := by norm_num
theorem hc1719659 : (K28Cubic.c1 : ZMod 719659) ≠ 0 := by decide
theorem hpExp719659 : ¬ 719659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719681 : Nat.Prime 719681 := by norm_num
theorem hc1719681 : (K28Cubic.c1 : ZMod 719681) ≠ 0 := by decide
theorem hpExp719681 : ¬ 719681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719683 : Nat.Prime 719683 := by norm_num
theorem hc1719683 : (K28Cubic.c1 : ZMod 719683) ≠ 0 := by decide
theorem hpExp719683 : ¬ 719683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719699 : Nat.Prime 719699 := by norm_num
theorem hc1719699 : (K28Cubic.c1 : ZMod 719699) ≠ 0 := by decide
theorem hpExp719699 : ¬ 719699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719713 : Nat.Prime 719713 := by norm_num
theorem hc1719713 : (K28Cubic.c1 : ZMod 719713) ≠ 0 := by decide
theorem hpExp719713 : ¬ 719713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719717 : Nat.Prime 719717 := by norm_num
theorem hc1719717 : (K28Cubic.c1 : ZMod 719717) ≠ 0 := by decide
theorem hpExp719717 : ¬ 719717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719723 : Nat.Prime 719723 := by norm_num
theorem hc1719723 : (K28Cubic.c1 : ZMod 719723) ≠ 0 := by decide
theorem hpExp719723 : ¬ 719723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719731 : Nat.Prime 719731 := by norm_num
theorem hc1719731 : (K28Cubic.c1 : ZMod 719731) ≠ 0 := by decide
theorem hpExp719731 : ¬ 719731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719749 : Nat.Prime 719749 := by norm_num
theorem hc1719749 : (K28Cubic.c1 : ZMod 719749) ≠ 0 := by decide
theorem hpExp719749 : ¬ 719749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719773 : Nat.Prime 719773 := by norm_num
theorem hc1719773 : (K28Cubic.c1 : ZMod 719773) ≠ 0 := by decide
theorem hpExp719773 : ¬ 719773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719791 : Nat.Prime 719791 := by norm_num
theorem hc1719791 : (K28Cubic.c1 : ZMod 719791) ≠ 0 := by decide
theorem hpExp719791 : ¬ 719791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719839 : Nat.Prime 719839 := by norm_num
theorem hc1719839 : (K28Cubic.c1 : ZMod 719839) ≠ 0 := by decide
theorem hpExp719839 : ¬ 719839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719893 : Nat.Prime 719893 := by norm_num
theorem hc1719893 : (K28Cubic.c1 : ZMod 719893) ≠ 0 := by decide
theorem hpExp719893 : ¬ 719893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719903 : Nat.Prime 719903 := by norm_num
theorem hc1719903 : (K28Cubic.c1 : ZMod 719903) ≠ 0 := by decide
theorem hpExp719903 : ¬ 719903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719911 : Nat.Prime 719911 := by norm_num
theorem hc1719911 : (K28Cubic.c1 : ZMod 719911) ≠ 0 := by decide
theorem hpExp719911 : ¬ 719911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719947 : Nat.Prime 719947 := by norm_num
theorem hc1719947 : (K28Cubic.c1 : ZMod 719947) ≠ 0 := by decide
theorem hpExp719947 : ¬ 719947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719951 : Nat.Prime 719951 := by norm_num
theorem hc1719951 : (K28Cubic.c1 : ZMod 719951) ≠ 0 := by decide
theorem hpExp719951 : ¬ 719951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719959 : Nat.Prime 719959 := by norm_num
theorem hc1719959 : (K28Cubic.c1 : ZMod 719959) ≠ 0 := by decide
theorem hpExp719959 : ¬ 719959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp719981 : Nat.Prime 719981 := by norm_num
theorem hc1719981 : (K28Cubic.c1 : ZMod 719981) ≠ 0 := by decide
theorem hpExp719981 : ¬ 719981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 719981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720007 : Nat.Prime 720007 := by norm_num
theorem hc1720007 : (K28Cubic.c1 : ZMod 720007) ≠ 0 := by decide
theorem hpExp720007 : ¬ 720007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720019 : Nat.Prime 720019 := by norm_num
theorem hc1720019 : (K28Cubic.c1 : ZMod 720019) ≠ 0 := by decide
theorem hpExp720019 : ¬ 720019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720023 : Nat.Prime 720023 := by norm_num
theorem hc1720023 : (K28Cubic.c1 : ZMod 720023) ≠ 0 := by decide
theorem hpExp720023 : ¬ 720023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720053 : Nat.Prime 720053 := by norm_num
theorem hc1720053 : (K28Cubic.c1 : ZMod 720053) ≠ 0 := by decide
theorem hpExp720053 : ¬ 720053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720089 : Nat.Prime 720089 := by norm_num
theorem hc1720089 : (K28Cubic.c1 : ZMod 720089) ≠ 0 := by decide
theorem hpExp720089 : ¬ 720089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720091 : Nat.Prime 720091 := by norm_num
theorem hc1720091 : (K28Cubic.c1 : ZMod 720091) ≠ 0 := by decide
theorem hpExp720091 : ¬ 720091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720101 : Nat.Prime 720101 := by norm_num
theorem hc1720101 : (K28Cubic.c1 : ZMod 720101) ≠ 0 := by decide
theorem hpExp720101 : ¬ 720101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720127 : Nat.Prime 720127 := by norm_num
theorem hc1720127 : (K28Cubic.c1 : ZMod 720127) ≠ 0 := by decide
theorem hpExp720127 : ¬ 720127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720151 : Nat.Prime 720151 := by norm_num
theorem hc1720151 : (K28Cubic.c1 : ZMod 720151) ≠ 0 := by decide
theorem hpExp720151 : ¬ 720151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720179 : Nat.Prime 720179 := by norm_num
theorem hc1720179 : (K28Cubic.c1 : ZMod 720179) ≠ 0 := by decide
theorem hpExp720179 : ¬ 720179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720197 : Nat.Prime 720197 := by norm_num
theorem hc1720197 : (K28Cubic.c1 : ZMod 720197) ≠ 0 := by decide
theorem hpExp720197 : ¬ 720197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720211 : Nat.Prime 720211 := by norm_num
theorem hc1720211 : (K28Cubic.c1 : ZMod 720211) ≠ 0 := by decide
theorem hpExp720211 : ¬ 720211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720221 : Nat.Prime 720221 := by norm_num
theorem hc1720221 : (K28Cubic.c1 : ZMod 720221) ≠ 0 := by decide
theorem hpExp720221 : ¬ 720221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720229 : Nat.Prime 720229 := by norm_num
theorem hc1720229 : (K28Cubic.c1 : ZMod 720229) ≠ 0 := by decide
theorem hpExp720229 : ¬ 720229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720241 : Nat.Prime 720241 := by norm_num
theorem hc1720241 : (K28Cubic.c1 : ZMod 720241) ≠ 0 := by decide
theorem hpExp720241 : ¬ 720241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720253 : Nat.Prime 720253 := by norm_num
theorem hc1720253 : (K28Cubic.c1 : ZMod 720253) ≠ 0 := by decide
theorem hpExp720253 : ¬ 720253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720257 : Nat.Prime 720257 := by norm_num
theorem hc1720257 : (K28Cubic.c1 : ZMod 720257) ≠ 0 := by decide
theorem hpExp720257 : ¬ 720257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp720283 : Nat.Prime 720283 := by norm_num
theorem hc1720283 : (K28Cubic.c1 : ZMod 720283) ≠ 0 := by decide
theorem hpExp720283 : ¬ 720283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 720283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block57600

/-- Raw-root certificates 57600 through 57855; original columns are stored explicitly. -/
def cert57600 : Fin 256 → RootCert := ![
  { original := ⟨57617, by norm_num⟩, p := 716693, hp := Block57600.hp716693, r := 251450, t := 109771, hrt := by decide, hc1 := Block57600.hc1716693, hpExp := Block57600.hpExp716693, ht := by decide },
  { original := ⟨57618, by norm_num⟩, p := 716693, hp := Block57600.hp716693, r := 591584, t := 300899, hrt := by decide, hc1 := Block57600.hc1716693, hpExp := Block57600.hpExp716693, ht := by decide },
  { original := ⟨57619, by norm_num⟩, p := 716713, hp := Block57600.hp716713, r := 23885, t := 478042, hrt := by decide, hc1 := Block57600.hc1716713, hpExp := Block57600.hpExp716713, ht := by decide },
  { original := ⟨57620, by norm_num⟩, p := 716713, hp := Block57600.hp716713, r := 521822, t := 475958, hrt := by decide, hc1 := Block57600.hc1716713, hpExp := Block57600.hpExp716713, ht := by decide },
  { original := ⟨57621, by norm_num⟩, p := 716713, hp := Block57600.hp716713, r := 587373, t := 479426, hrt := by decide, hc1 := Block57600.hc1716713, hpExp := Block57600.hpExp716713, ht := by decide },
  { original := ⟨57622, by norm_num⟩, p := 716731, hp := Block57600.hp716731, r := 517459, t := 270354, hrt := by decide, hc1 := Block57600.hc1716731, hpExp := Block57600.hpExp716731, ht := by decide },
  { original := ⟨57623, by norm_num⟩, p := 716741, hp := Block57600.hp716741, r := 343351, t := 258012, hrt := by decide, hc1 := Block57600.hc1716741, hpExp := Block57600.hpExp716741, ht := by decide },
  { original := ⟨57624, by norm_num⟩, p := 716741, hp := Block57600.hp716741, r := 398837, t := 58093, hrt := by decide, hc1 := Block57600.hc1716741, hpExp := Block57600.hpExp716741, ht := by decide },
  { original := ⟨57625, by norm_num⟩, p := 716741, hp := Block57600.hp716741, r := 641822, t := 400636, hrt := by decide, hc1 := Block57600.hc1716741, hpExp := Block57600.hpExp716741, ht := by decide },
  { original := ⟨57626, by norm_num⟩, p := 716743, hp := Block57600.hp716743, r := 300529, t := 325821, hrt := by decide, hc1 := Block57600.hc1716743, hpExp := Block57600.hpExp716743, ht := by decide },
  { original := ⟨57627, by norm_num⟩, p := 716809, hp := Block57600.hp716809, r := 308465, t := 478089, hrt := by decide, hc1 := Block57600.hc1716809, hpExp := Block57600.hpExp716809, ht := by decide },
  { original := ⟨57628, by norm_num⟩, p := 716819, hp := Block57600.hp716819, r := 17869, t := 512818, hrt := by decide, hc1 := Block57600.hc1716819, hpExp := Block57600.hpExp716819, ht := by decide },
  { original := ⟨57629, by norm_num⟩, p := 716819, hp := Block57600.hp716819, r := 379334, t := 433147, hrt := by decide, hc1 := Block57600.hc1716819, hpExp := Block57600.hpExp716819, ht := by decide },
  { original := ⟨57630, by norm_num⟩, p := 716819, hp := Block57600.hp716819, r := 611342, t := 487673, hrt := by decide, hc1 := Block57600.hc1716819, hpExp := Block57600.hpExp716819, ht := by decide },
  { original := ⟨57631, by norm_num⟩, p := 716857, hp := Block57600.hp716857, r := 467716, t := 705561, hrt := by decide, hc1 := Block57600.hc1716857, hpExp := Block57600.hpExp716857, ht := by decide },
  { original := ⟨57632, by norm_num⟩, p := 716861, hp := Block57600.hp716861, r := 460903, t := 367187, hrt := by decide, hc1 := Block57600.hc1716861, hpExp := Block57600.hpExp716861, ht := by decide },
  { original := ⟨57633, by norm_num⟩, p := 716897, hp := Block57600.hp716897, r := 61447, t := 313473, hrt := by decide, hc1 := Block57600.hc1716897, hpExp := Block57600.hpExp716897, ht := by decide },
  { original := ⟨57634, by norm_num⟩, p := 716897, hp := Block57600.hp716897, r := 419358, t := 234122, hrt := by decide, hc1 := Block57600.hc1716897, hpExp := Block57600.hpExp716897, ht := by decide },
  { original := ⟨57635, by norm_num⟩, p := 716897, hp := Block57600.hp716897, r := 448001, t := 169302, hrt := by decide, hc1 := Block57600.hc1716897, hpExp := Block57600.hpExp716897, ht := by decide },
  { original := ⟨57636, by norm_num⟩, p := 716917, hp := Block57600.hp716917, r := 148412, t := 665077, hrt := by decide, hc1 := Block57600.hc1716917, hpExp := Block57600.hpExp716917, ht := by decide },
  { original := ⟨57637, by norm_num⟩, p := 716929, hp := Block57600.hp716929, r := 247387, t := 396137, hrt := by decide, hc1 := Block57600.hc1716929, hpExp := Block57600.hpExp716929, ht := by decide },
  { original := ⟨57638, by norm_num⟩, p := 716951, hp := Block57600.hp716951, r := 259063, t := 92392, hrt := by decide, hc1 := Block57600.hc1716951, hpExp := Block57600.hpExp716951, ht := by decide },
  { original := ⟨57639, by norm_num⟩, p := 716981, hp := Block57600.hp716981, r := 504879, t := 278569, hrt := by decide, hc1 := Block57600.hc1716981, hpExp := Block57600.hpExp716981, ht := by decide },
  { original := ⟨57640, by norm_num⟩, p := 716987, hp := Block57600.hp716987, r := 633113, t := 175387, hrt := by decide, hc1 := Block57600.hc1716987, hpExp := Block57600.hpExp716987, ht := by decide },
  { original := ⟨57641, by norm_num⟩, p := 717047, hp := Block57600.hp717047, r := 22621, t := 159721, hrt := by decide, hc1 := Block57600.hc1717047, hpExp := Block57600.hpExp717047, ht := by decide },
  { original := ⟨57642, by norm_num⟩, p := 717047, hp := Block57600.hp717047, r := 339894, t := 222929, hrt := by decide, hc1 := Block57600.hc1717047, hpExp := Block57600.hpExp717047, ht := by decide },
  { original := ⟨57643, by norm_num⟩, p := 717047, hp := Block57600.hp717047, r := 680646, t := 334397, hrt := by decide, hc1 := Block57600.hc1717047, hpExp := Block57600.hpExp717047, ht := by decide },
  { original := ⟨57644, by norm_num⟩, p := 717089, hp := Block57600.hp717089, r := 405217, t := 236609, hrt := by decide, hc1 := Block57600.hc1717089, hpExp := Block57600.hpExp717089, ht := by decide },
  { original := ⟨57645, by norm_num⟩, p := 717103, hp := Block57600.hp717103, r := 382261, t := 696965, hrt := by decide, hc1 := Block57600.hc1717103, hpExp := Block57600.hpExp717103, ht := by decide },
  { original := ⟨57646, by norm_num⟩, p := 717109, hp := Block57600.hp717109, r := 329308, t := 594240, hrt := by decide, hc1 := Block57600.hc1717109, hpExp := Block57600.hpExp717109, ht := by decide },
  { original := ⟨57647, by norm_num⟩, p := 717113, hp := Block57600.hp717113, r := 599796, t := 622678, hrt := by decide, hc1 := Block57600.hc1717113, hpExp := Block57600.hpExp717113, ht := by decide },
  { original := ⟨57648, by norm_num⟩, p := 717127, hp := Block57600.hp717127, r := 176201, t := 486656, hrt := by decide, hc1 := Block57600.hc1717127, hpExp := Block57600.hpExp717127, ht := by decide },
  { original := ⟨57649, by norm_num⟩, p := 717127, hp := Block57600.hp717127, r := 376913, t := 62925, hrt := by decide, hc1 := Block57600.hc1717127, hpExp := Block57600.hpExp717127, ht := by decide },
  { original := ⟨57650, by norm_num⟩, p := 717127, hp := Block57600.hp717127, r := 437622, t := 167546, hrt := by decide, hc1 := Block57600.hc1717127, hpExp := Block57600.hpExp717127, ht := by decide },
  { original := ⟨57651, by norm_num⟩, p := 717139, hp := Block57600.hp717139, r := 388337, t := 577468, hrt := by decide, hc1 := Block57600.hc1717139, hpExp := Block57600.hpExp717139, ht := by decide },
  { original := ⟨57652, by norm_num⟩, p := 717161, hp := Block57600.hp717161, r := 154293, t := 609020, hrt := by decide, hc1 := Block57600.hc1717161, hpExp := Block57600.hpExp717161, ht := by decide },
  { original := ⟨57653, by norm_num⟩, p := 717229, hp := Block57600.hp717229, r := 127874, t := 207517, hrt := by decide, hc1 := Block57600.hc1717229, hpExp := Block57600.hpExp717229, ht := by decide },
  { original := ⟨57654, by norm_num⟩, p := 717229, hp := Block57600.hp717229, r := 492608, t := 609461, hrt := by decide, hc1 := Block57600.hc1717229, hpExp := Block57600.hpExp717229, ht := by decide },
  { original := ⟨57655, by norm_num⟩, p := 717229, hp := Block57600.hp717229, r := 611142, t := 617480, hrt := by decide, hc1 := Block57600.hc1717229, hpExp := Block57600.hpExp717229, ht := by decide },
  { original := ⟨57656, by norm_num⟩, p := 717259, hp := Block57600.hp717259, r := 620146, t := 534091, hrt := by decide, hc1 := Block57600.hc1717259, hpExp := Block57600.hpExp717259, ht := by decide },
  { original := ⟨57657, by norm_num⟩, p := 717271, hp := Block57600.hp717271, r := 357159, t := 47465, hrt := by decide, hc1 := Block57600.hc1717271, hpExp := Block57600.hpExp717271, ht := by decide },
  { original := ⟨57658, by norm_num⟩, p := 717323, hp := Block57600.hp717323, r := 382062, t := 428070, hrt := by decide, hc1 := Block57600.hc1717323, hpExp := Block57600.hpExp717323, ht := by decide },
  { original := ⟨57659, by norm_num⟩, p := 717331, hp := Block57600.hp717331, r := 2951, t := 601727, hrt := by decide, hc1 := Block57600.hc1717331, hpExp := Block57600.hpExp717331, ht := by decide },
  { original := ⟨57660, by norm_num⟩, p := 717331, hp := Block57600.hp717331, r := 293034, t := 621206, hrt := by decide, hc1 := Block57600.hc1717331, hpExp := Block57600.hpExp717331, ht := by decide },
  { original := ⟨57661, by norm_num⟩, p := 717331, hp := Block57600.hp717331, r := 690191, t := 211729, hrt := by decide, hc1 := Block57600.hc1717331, hpExp := Block57600.hpExp717331, ht := by decide },
  { original := ⟨57662, by norm_num⟩, p := 717341, hp := Block57600.hp717341, r := 39333, t := 549674, hrt := by decide, hc1 := Block57600.hc1717341, hpExp := Block57600.hpExp717341, ht := by decide },
  { original := ⟨57663, by norm_num⟩, p := 717341, hp := Block57600.hp717341, r := 276491, t := 261612, hrt := by decide, hc1 := Block57600.hc1717341, hpExp := Block57600.hpExp717341, ht := by decide },
  { original := ⟨57664, by norm_num⟩, p := 717341, hp := Block57600.hp717341, r := 505188, t := 623396, hrt := by decide, hc1 := Block57600.hc1717341, hpExp := Block57600.hpExp717341, ht := by decide },
  { original := ⟨57665, by norm_num⟩, p := 717413, hp := Block57600.hp717413, r := 199912, t := 387742, hrt := by decide, hc1 := Block57600.hc1717413, hpExp := Block57600.hpExp717413, ht := by decide },
  { original := ⟨57666, by norm_num⟩, p := 717419, hp := Block57600.hp717419, r := 1134, t := 232074, hrt := by decide, hc1 := Block57600.hc1717419, hpExp := Block57600.hpExp717419, ht := by decide },
  { original := ⟨57667, by norm_num⟩, p := 717427, hp := Block57600.hp717427, r := 343146, t := 602381, hrt := by decide, hc1 := Block57600.hc1717427, hpExp := Block57600.hpExp717427, ht := by decide },
  { original := ⟨57668, by norm_num⟩, p := 717427, hp := Block57600.hp717427, r := 406321, t := 541960, hrt := by decide, hc1 := Block57600.hc1717427, hpExp := Block57600.hpExp717427, ht := by decide },
  { original := ⟨57669, by norm_num⟩, p := 717427, hp := Block57600.hp717427, r := 545314, t := 290513, hrt := by decide, hc1 := Block57600.hc1717427, hpExp := Block57600.hpExp717427, ht := by decide },
  { original := ⟨57670, by norm_num⟩, p := 717443, hp := Block57600.hp717443, r := 674303, t := 566552, hrt := by decide, hc1 := Block57600.hc1717443, hpExp := Block57600.hpExp717443, ht := by decide },
  { original := ⟨57671, by norm_num⟩, p := 717449, hp := Block57600.hp717449, r := 236258, t := 540718, hrt := by decide, hc1 := Block57600.hc1717449, hpExp := Block57600.hpExp717449, ht := by decide },
  { original := ⟨57672, by norm_num⟩, p := 717449, hp := Block57600.hp717449, r := 302611, t := 664041, hrt := by decide, hc1 := Block57600.hc1717449, hpExp := Block57600.hpExp717449, ht := by decide },
  { original := ⟨57673, by norm_num⟩, p := 717449, hp := Block57600.hp717449, r := 444717, t := 230139, hrt := by decide, hc1 := Block57600.hc1717449, hpExp := Block57600.hpExp717449, ht := by decide },
  { original := ⟨57674, by norm_num⟩, p := 717463, hp := Block57600.hp717463, r := 266341, t := 447050, hrt := by decide, hc1 := Block57600.hc1717463, hpExp := Block57600.hpExp717463, ht := by decide },
  { original := ⟨57675, by norm_num⟩, p := 717463, hp := Block57600.hp717463, r := 472617, t := 374744, hrt := by decide, hc1 := Block57600.hc1717463, hpExp := Block57600.hpExp717463, ht := by decide },
  { original := ⟨57676, by norm_num⟩, p := 717463, hp := Block57600.hp717463, r := 619468, t := 613132, hrt := by decide, hc1 := Block57600.hc1717463, hpExp := Block57600.hpExp717463, ht := by decide },
  { original := ⟨57677, by norm_num⟩, p := 717511, hp := Block57600.hp717511, r := 582622, t := 54731, hrt := by decide, hc1 := Block57600.hc1717511, hpExp := Block57600.hpExp717511, ht := by decide },
  { original := ⟨57678, by norm_num⟩, p := 717529, hp := Block57600.hp717529, r := 140819, t := 519350, hrt := by decide, hc1 := Block57600.hc1717529, hpExp := Block57600.hpExp717529, ht := by decide },
  { original := ⟨57679, by norm_num⟩, p := 717533, hp := Block57600.hp717533, r := 26965, t := 339703, hrt := by decide, hc1 := Block57600.hc1717533, hpExp := Block57600.hpExp717533, ht := by decide },
  { original := ⟨57680, by norm_num⟩, p := 717533, hp := Block57600.hp717533, r := 320229, t := 372785, hrt := by decide, hc1 := Block57600.hc1717533, hpExp := Block57600.hpExp717533, ht := by decide },
  { original := ⟨57681, by norm_num⟩, p := 717533, hp := Block57600.hp717533, r := 401574, t := 5045, hrt := by decide, hc1 := Block57600.hc1717533, hpExp := Block57600.hpExp717533, ht := by decide },
  { original := ⟨57682, by norm_num⟩, p := 717551, hp := Block57600.hp717551, r := 624857, t := 692755, hrt := by decide, hc1 := Block57600.hc1717551, hpExp := Block57600.hpExp717551, ht := by decide },
  { original := ⟨57683, by norm_num⟩, p := 717559, hp := Block57600.hp717559, r := 146346, t := 53681, hrt := by decide, hc1 := Block57600.hc1717559, hpExp := Block57600.hpExp717559, ht := by decide },
  { original := ⟨57684, by norm_num⟩, p := 717581, hp := Block57600.hp717581, r := 96241, t := 448569, hrt := by decide, hc1 := Block57600.hc1717581, hpExp := Block57600.hpExp717581, ht := by decide },
  { original := ⟨57685, by norm_num⟩, p := 717631, hp := Block57600.hp717631, r := 90283, t := 570861, hrt := by decide, hc1 := Block57600.hc1717631, hpExp := Block57600.hpExp717631, ht := by decide },
  { original := ⟨57686, by norm_num⟩, p := 717653, hp := Block57600.hp717653, r := 381323, t := 656294, hrt := by decide, hc1 := Block57600.hc1717653, hpExp := Block57600.hpExp717653, ht := by decide },
  { original := ⟨57687, by norm_num⟩, p := 717659, hp := Block57600.hp717659, r := 691854, t := 430392, hrt := by decide, hc1 := Block57600.hc1717659, hpExp := Block57600.hpExp717659, ht := by decide },
  { original := ⟨57688, by norm_num⟩, p := 717667, hp := Block57600.hp717667, r := 175700, t := 88028, hrt := by decide, hc1 := Block57600.hc1717667, hpExp := Block57600.hpExp717667, ht := by decide },
  { original := ⟨57689, by norm_num⟩, p := 717679, hp := Block57600.hp717679, r := 346931, t := 391051, hrt := by decide, hc1 := Block57600.hc1717679, hpExp := Block57600.hpExp717679, ht := by decide },
  { original := ⟨57690, by norm_num⟩, p := 717697, hp := Block57600.hp717697, r := 306146, t := 664212, hrt := by decide, hc1 := Block57600.hc1717697, hpExp := Block57600.hpExp717697, ht := by decide },
  { original := ⟨57691, by norm_num⟩, p := 717719, hp := Block57600.hp717719, r := 198467, t := 224868, hrt := by decide, hc1 := Block57600.hc1717719, hpExp := Block57600.hpExp717719, ht := by decide },
  { original := ⟨57692, by norm_num⟩, p := 717719, hp := Block57600.hp717719, r := 418317, t := 267545, hrt := by decide, hc1 := Block57600.hc1717719, hpExp := Block57600.hpExp717719, ht := by decide },
  { original := ⟨57693, by norm_num⟩, p := 717719, hp := Block57600.hp717719, r := 542202, t := 225306, hrt := by decide, hc1 := Block57600.hc1717719, hpExp := Block57600.hpExp717719, ht := by decide },
  { original := ⟨57694, by norm_num⟩, p := 717803, hp := Block57600.hp717803, r := 564894, t := 454107, hrt := by decide, hc1 := Block57600.hc1717803, hpExp := Block57600.hpExp717803, ht := by decide },
  { original := ⟨57695, by norm_num⟩, p := 717817, hp := Block57600.hp717817, r := 273686, t := 437566, hrt := by decide, hc1 := Block57600.hc1717817, hpExp := Block57600.hpExp717817, ht := by decide },
  { original := ⟨57696, by norm_num⟩, p := 717817, hp := Block57600.hp717817, r := 288232, t := 657374, hrt := by decide, hc1 := Block57600.hc1717817, hpExp := Block57600.hpExp717817, ht := by decide },
  { original := ⟨57697, by norm_num⟩, p := 717817, hp := Block57600.hp717817, r := 691915, t := 340694, hrt := by decide, hc1 := Block57600.hc1717817, hpExp := Block57600.hpExp717817, ht := by decide },
  { original := ⟨57698, by norm_num⟩, p := 717841, hp := Block57600.hp717841, r := 330092, t := 275366, hrt := by decide, hc1 := Block57600.hc1717841, hpExp := Block57600.hpExp717841, ht := by decide },
  { original := ⟨57699, by norm_num⟩, p := 717883, hp := Block57600.hp717883, r := 488724, t := 420331, hrt := by decide, hc1 := Block57600.hc1717883, hpExp := Block57600.hpExp717883, ht := by decide },
  { original := ⟨57700, by norm_num⟩, p := 717887, hp := Block57600.hp717887, r := 303075, t := 3542, hrt := by decide, hc1 := Block57600.hc1717887, hpExp := Block57600.hpExp717887, ht := by decide },
  { original := ⟨57701, by norm_num⟩, p := 717919, hp := Block57600.hp717919, r := 337751, t := 382646, hrt := by decide, hc1 := Block57600.hc1717919, hpExp := Block57600.hpExp717919, ht := by decide },
  { original := ⟨57702, by norm_num⟩, p := 717967, hp := Block57600.hp717967, r := 479968, t := 320982, hrt := by decide, hc1 := Block57600.hc1717967, hpExp := Block57600.hpExp717967, ht := by decide },
  { original := ⟨57703, by norm_num⟩, p := 717979, hp := Block57600.hp717979, r := 170489, t := 476781, hrt := by decide, hc1 := Block57600.hc1717979, hpExp := Block57600.hpExp717979, ht := by decide },
  { original := ⟨57704, by norm_num⟩, p := 717989, hp := Block57600.hp717989, r := 342177, t := 716391, hrt := by decide, hc1 := Block57600.hc1717989, hpExp := Block57600.hpExp717989, ht := by decide },
  { original := ⟨57705, by norm_num⟩, p := 718007, hp := Block57600.hp718007, r := 422836, t := 108510, hrt := by decide, hc1 := Block57600.hc1718007, hpExp := Block57600.hpExp718007, ht := by decide },
  { original := ⟨57706, by norm_num⟩, p := 718051, hp := Block57600.hp718051, r := 107009, t := 189408, hrt := by decide, hc1 := Block57600.hc1718051, hpExp := Block57600.hpExp718051, ht := by decide },
  { original := ⟨57707, by norm_num⟩, p := 718093, hp := Block57600.hp718093, r := 121438, t := 258901, hrt := by decide, hc1 := Block57600.hc1718093, hpExp := Block57600.hpExp718093, ht := by decide },
  { original := ⟨57708, by norm_num⟩, p := 718121, hp := Block57600.hp718121, r := 666289, t := 383459, hrt := by decide, hc1 := Block57600.hc1718121, hpExp := Block57600.hpExp718121, ht := by decide },
  { original := ⟨57709, by norm_num⟩, p := 718139, hp := Block57600.hp718139, r := 42441, t := 579752, hrt := by decide, hc1 := Block57600.hc1718139, hpExp := Block57600.hpExp718139, ht := by decide },
  { original := ⟨57710, by norm_num⟩, p := 718139, hp := Block57600.hp718139, r := 218677, t := 35535, hrt := by decide, hc1 := Block57600.hc1718139, hpExp := Block57600.hpExp718139, ht := by decide },
  { original := ⟨57711, by norm_num⟩, p := 718139, hp := Block57600.hp718139, r := 328932, t := 102852, hrt := by decide, hc1 := Block57600.hc1718139, hpExp := Block57600.hpExp718139, ht := by decide },
  { original := ⟨57712, by norm_num⟩, p := 718163, hp := Block57600.hp718163, r := 195508, t := 208225, hrt := by decide, hc1 := Block57600.hc1718163, hpExp := Block57600.hpExp718163, ht := by decide },
  { original := ⟨57713, by norm_num⟩, p := 718163, hp := Block57600.hp718163, r := 443590, t := 541750, hrt := by decide, hc1 := Block57600.hc1718163, hpExp := Block57600.hpExp718163, ht := by decide },
  { original := ⟨57714, by norm_num⟩, p := 718163, hp := Block57600.hp718163, r := 443831, t := 686351, hrt := by decide, hc1 := Block57600.hc1718163, hpExp := Block57600.hpExp718163, ht := by decide },
  { original := ⟨57715, by norm_num⟩, p := 718169, hp := Block57600.hp718169, r := 473508, t := 535667, hrt := by decide, hc1 := Block57600.hc1718169, hpExp := Block57600.hpExp718169, ht := by decide },
  { original := ⟨57716, by norm_num⟩, p := 718171, hp := Block57600.hp718171, r := 142837, t := 198207, hrt := by decide, hc1 := Block57600.hc1718171, hpExp := Block57600.hpExp718171, ht := by decide },
  { original := ⟨57717, by norm_num⟩, p := 718171, hp := Block57600.hp718171, r := 400605, t := 589463, hrt := by decide, hc1 := Block57600.hc1718171, hpExp := Block57600.hpExp718171, ht := by decide },
  { original := ⟨57718, by norm_num⟩, p := 718171, hp := Block57600.hp718171, r := 635753, t := 648672, hrt := by decide, hc1 := Block57600.hc1718171, hpExp := Block57600.hpExp718171, ht := by decide },
  { original := ⟨57719, by norm_num⟩, p := 718241, hp := Block57600.hp718241, r := 587034, t := 263224, hrt := by decide, hc1 := Block57600.hc1718241, hpExp := Block57600.hpExp718241, ht := by decide },
  { original := ⟨57720, by norm_num⟩, p := 718271, hp := Block57600.hp718271, r := 75366, t := 632486, hrt := by decide, hc1 := Block57600.hc1718271, hpExp := Block57600.hpExp718271, ht := by decide },
  { original := ⟨57721, by norm_num⟩, p := 718271, hp := Block57600.hp718271, r := 557833, t := 594620, hrt := by decide, hc1 := Block57600.hc1718271, hpExp := Block57600.hpExp718271, ht := by decide },
  { original := ⟨57722, by norm_num⟩, p := 718271, hp := Block57600.hp718271, r := 658793, t := 209436, hrt := by decide, hc1 := Block57600.hc1718271, hpExp := Block57600.hpExp718271, ht := by decide },
  { original := ⟨57723, by norm_num⟩, p := 718303, hp := Block57600.hp718303, r := 408346, t := 77650, hrt := by decide, hc1 := Block57600.hc1718303, hpExp := Block57600.hpExp718303, ht := by decide },
  { original := ⟨57724, by norm_num⟩, p := 718321, hp := Block57600.hp718321, r := 149432, t := 27432, hrt := by decide, hc1 := Block57600.hc1718321, hpExp := Block57600.hpExp718321, ht := by decide },
  { original := ⟨57725, by norm_num⟩, p := 718331, hp := Block57600.hp718331, r := 347492, t := 584406, hrt := by decide, hc1 := Block57600.hc1718331, hpExp := Block57600.hpExp718331, ht := by decide },
  { original := ⟨57726, by norm_num⟩, p := 718331, hp := Block57600.hp718331, r := 461184, t := 419323, hrt := by decide, hc1 := Block57600.hc1718331, hpExp := Block57600.hpExp718331, ht := by decide },
  { original := ⟨57727, by norm_num⟩, p := 718331, hp := Block57600.hp718331, r := 584087, t := 432933, hrt := by decide, hc1 := Block57600.hc1718331, hpExp := Block57600.hpExp718331, ht := by decide },
  { original := ⟨57728, by norm_num⟩, p := 718337, hp := Block57600.hp718337, r := 128750, t := 374018, hrt := by decide, hc1 := Block57600.hc1718337, hpExp := Block57600.hpExp718337, ht := by decide },
  { original := ⟨57729, by norm_num⟩, p := 718337, hp := Block57600.hp718337, r := 329670, t := 391401, hrt := by decide, hc1 := Block57600.hc1718337, hpExp := Block57600.hpExp718337, ht := by decide },
  { original := ⟨57730, by norm_num⟩, p := 718337, hp := Block57600.hp718337, r := 575243, t := 671255, hrt := by decide, hc1 := Block57600.hc1718337, hpExp := Block57600.hpExp718337, ht := by decide },
  { original := ⟨57731, by norm_num⟩, p := 718357, hp := Block57600.hp718357, r := 191140, t := 507840, hrt := by decide, hc1 := Block57600.hc1718357, hpExp := Block57600.hpExp718357, ht := by decide },
  { original := ⟨57732, by norm_num⟩, p := 718381, hp := Block57600.hp718381, r := 23356, t := 419603, hrt := by decide, hc1 := Block57600.hc1718381, hpExp := Block57600.hpExp718381, ht := by decide },
  { original := ⟨57733, by norm_num⟩, p := 718381, hp := Block57600.hp718381, r := 481254, t := 224227, hrt := by decide, hc1 := Block57600.hc1718381, hpExp := Block57600.hpExp718381, ht := by decide },
  { original := ⟨57734, by norm_num⟩, p := 718381, hp := Block57600.hp718381, r := 520626, t := 74551, hrt := by decide, hc1 := Block57600.hc1718381, hpExp := Block57600.hpExp718381, ht := by decide },
  { original := ⟨57735, by norm_num⟩, p := 718391, hp := Block57600.hp718391, r := 357405, t := 498644, hrt := by decide, hc1 := Block57600.hc1718391, hpExp := Block57600.hpExp718391, ht := by decide },
  { original := ⟨57736, by norm_num⟩, p := 718411, hp := Block57600.hp718411, r := 166715, t := 259644, hrt := by decide, hc1 := Block57600.hc1718411, hpExp := Block57600.hpExp718411, ht := by decide },
  { original := ⟨57737, by norm_num⟩, p := 718423, hp := Block57600.hp718423, r := 487845, t := 578140, hrt := by decide, hc1 := Block57600.hc1718423, hpExp := Block57600.hpExp718423, ht := by decide },
  { original := ⟨57738, by norm_num⟩, p := 718427, hp := Block57600.hp718427, r := 104436, t := 451295, hrt := by decide, hc1 := Block57600.hc1718427, hpExp := Block57600.hpExp718427, ht := by decide },
  { original := ⟨57739, by norm_num⟩, p := 718433, hp := Block57600.hp718433, r := 46057, t := 183726, hrt := by decide, hc1 := Block57600.hc1718433, hpExp := Block57600.hpExp718433, ht := by decide },
  { original := ⟨57740, by norm_num⟩, p := 718453, hp := Block57600.hp718453, r := 222647, t := 203267, hrt := by decide, hc1 := Block57600.hc1718453, hpExp := Block57600.hpExp718453, ht := by decide },
  { original := ⟨57741, by norm_num⟩, p := 718457, hp := Block57600.hp718457, r := 15239, t := 136602, hrt := by decide, hc1 := Block57600.hc1718457, hpExp := Block57600.hpExp718457, ht := by decide },
  { original := ⟨57742, by norm_num⟩, p := 718457, hp := Block57600.hp718457, r := 121581, t := 682967, hrt := by decide, hc1 := Block57600.hc1718457, hpExp := Block57600.hpExp718457, ht := by decide },
  { original := ⟨57743, by norm_num⟩, p := 718457, hp := Block57600.hp718457, r := 354508, t := 617345, hrt := by decide, hc1 := Block57600.hc1718457, hpExp := Block57600.hpExp718457, ht := by decide },
  { original := ⟨57744, by norm_num⟩, p := 718541, hp := Block57600.hp718541, r := 422116, t := 393148, hrt := by decide, hc1 := Block57600.hc1718541, hpExp := Block57600.hpExp718541, ht := by decide },
  { original := ⟨57745, by norm_num⟩, p := 718547, hp := Block57600.hp718547, r := 446139, t := 543163, hrt := by decide, hc1 := Block57600.hc1718547, hpExp := Block57600.hpExp718547, ht := by decide },
  { original := ⟨57746, by norm_num⟩, p := 718559, hp := Block57600.hp718559, r := 139991, t := 268236, hrt := by decide, hc1 := Block57600.hc1718559, hpExp := Block57600.hpExp718559, ht := by decide },
  { original := ⟨57747, by norm_num⟩, p := 718579, hp := Block57600.hp718579, r := 391663, t := 227125, hrt := by decide, hc1 := Block57600.hc1718579, hpExp := Block57600.hpExp718579, ht := by decide },
  { original := ⟨57748, by norm_num⟩, p := 718603, hp := Block57600.hp718603, r := 465712, t := 58146, hrt := by decide, hc1 := Block57600.hc1718603, hpExp := Block57600.hpExp718603, ht := by decide },
  { original := ⟨57749, by norm_num⟩, p := 718621, hp := Block57600.hp718621, r := 233368, t := 466930, hrt := by decide, hc1 := Block57600.hc1718621, hpExp := Block57600.hpExp718621, ht := by decide },
  { original := ⟨57750, by norm_num⟩, p := 718633, hp := Block57600.hp718633, r := 706983, t := 555202, hrt := by decide, hc1 := Block57600.hc1718633, hpExp := Block57600.hpExp718633, ht := by decide },
  { original := ⟨57751, by norm_num⟩, p := 718657, hp := Block57600.hp718657, r := 11943, t := 463531, hrt := by decide, hc1 := Block57600.hc1718657, hpExp := Block57600.hpExp718657, ht := by decide },
  { original := ⟨57752, by norm_num⟩, p := 718661, hp := Block57600.hp718661, r := 578901, t := 637006, hrt := by decide, hc1 := Block57600.hc1718661, hpExp := Block57600.hpExp718661, ht := by decide },
  { original := ⟨57753, by norm_num⟩, p := 718723, hp := Block57600.hp718723, r := 78610, t := 602527, hrt := by decide, hc1 := Block57600.hc1718723, hpExp := Block57600.hpExp718723, ht := by decide },
  { original := ⟨57754, by norm_num⟩, p := 718723, hp := Block57600.hp718723, r := 313585, t := 131388, hrt := by decide, hc1 := Block57600.hc1718723, hpExp := Block57600.hpExp718723, ht := by decide },
  { original := ⟨57755, by norm_num⟩, p := 718723, hp := Block57600.hp718723, r := 360456, t := 703531, hrt := by decide, hc1 := Block57600.hc1718723, hpExp := Block57600.hpExp718723, ht := by decide },
  { original := ⟨57756, by norm_num⟩, p := 718747, hp := Block57600.hp718747, r := 662335, t := 587727, hrt := by decide, hc1 := Block57600.hc1718747, hpExp := Block57600.hpExp718747, ht := by decide },
  { original := ⟨57757, by norm_num⟩, p := 718759, hp := Block57600.hp718759, r := 131854, t := 614743, hrt := by decide, hc1 := Block57600.hc1718759, hpExp := Block57600.hpExp718759, ht := by decide },
  { original := ⟨57758, by norm_num⟩, p := 718801, hp := Block57600.hp718801, r := 233018, t := 27297, hrt := by decide, hc1 := Block57600.hc1718801, hpExp := Block57600.hpExp718801, ht := by decide },
  { original := ⟨57759, by norm_num⟩, p := 718813, hp := Block57600.hp718813, r := 29825, t := 284346, hrt := by decide, hc1 := Block57600.hc1718813, hpExp := Block57600.hpExp718813, ht := by decide },
  { original := ⟨57760, by norm_num⟩, p := 718813, hp := Block57600.hp718813, r := 269225, t := 389980, hrt := by decide, hc1 := Block57600.hc1718813, hpExp := Block57600.hpExp718813, ht := by decide },
  { original := ⟨57761, by norm_num⟩, p := 718813, hp := Block57600.hp718813, r := 516223, t := 44487, hrt := by decide, hc1 := Block57600.hc1718813, hpExp := Block57600.hpExp718813, ht := by decide },
  { original := ⟨57762, by norm_num⟩, p := 718871, hp := Block57600.hp718871, r := 411327, t := 275213, hrt := by decide, hc1 := Block57600.hc1718871, hpExp := Block57600.hpExp718871, ht := by decide },
  { original := ⟨57763, by norm_num⟩, p := 718897, hp := Block57600.hp718897, r := 158019, t := 225860, hrt := by decide, hc1 := Block57600.hc1718897, hpExp := Block57600.hpExp718897, ht := by decide },
  { original := ⟨57764, by norm_num⟩, p := 718901, hp := Block57600.hp718901, r := 650777, t := 296253, hrt := by decide, hc1 := Block57600.hc1718901, hpExp := Block57600.hpExp718901, ht := by decide },
  { original := ⟨57765, by norm_num⟩, p := 718931, hp := Block57600.hp718931, r := 217642, t := 661501, hrt := by decide, hc1 := Block57600.hc1718931, hpExp := Block57600.hpExp718931, ht := by decide },
  { original := ⟨57766, by norm_num⟩, p := 718931, hp := Block57600.hp718931, r := 236214, t := 596022, hrt := by decide, hc1 := Block57600.hc1718931, hpExp := Block57600.hpExp718931, ht := by decide },
  { original := ⟨57767, by norm_num⟩, p := 718931, hp := Block57600.hp718931, r := 274261, t := 180339, hrt := by decide, hc1 := Block57600.hc1718931, hpExp := Block57600.hpExp718931, ht := by decide },
  { original := ⟨57768, by norm_num⟩, p := 718973, hp := Block57600.hp718973, r := 629637, t := 425888, hrt := by decide, hc1 := Block57600.hc1718973, hpExp := Block57600.hpExp718973, ht := by decide },
  { original := ⟨57769, by norm_num⟩, p := 718999, hp := Block57600.hp718999, r := 412923, t := 301419, hrt := by decide, hc1 := Block57600.hc1718999, hpExp := Block57600.hpExp718999, ht := by decide },
  { original := ⟨57770, by norm_num⟩, p := 719011, hp := Block57600.hp719011, r := 457142, t := 279625, hrt := by decide, hc1 := Block57600.hc1719011, hpExp := Block57600.hpExp719011, ht := by decide },
  { original := ⟨57771, by norm_num⟩, p := 719041, hp := Block57600.hp719041, r := 341465, t := 208823, hrt := by decide, hc1 := Block57600.hc1719041, hpExp := Block57600.hpExp719041, ht := by decide },
  { original := ⟨57772, by norm_num⟩, p := 719041, hp := Block57600.hp719041, r := 597445, t := 573838, hrt := by decide, hc1 := Block57600.hc1719041, hpExp := Block57600.hpExp719041, ht := by decide },
  { original := ⟨57773, by norm_num⟩, p := 719041, hp := Block57600.hp719041, r := 661858, t := 655421, hrt := by decide, hc1 := Block57600.hc1719041, hpExp := Block57600.hpExp719041, ht := by decide },
  { original := ⟨57774, by norm_num⟩, p := 719057, hp := Block57600.hp719057, r := 631111, t := 626906, hrt := by decide, hc1 := Block57600.hc1719057, hpExp := Block57600.hpExp719057, ht := by decide },
  { original := ⟨57775, by norm_num⟩, p := 719063, hp := Block57600.hp719063, r := 179101, t := 202765, hrt := by decide, hc1 := Block57600.hc1719063, hpExp := Block57600.hpExp719063, ht := by decide },
  { original := ⟨57776, by norm_num⟩, p := 719063, hp := Block57600.hp719063, r := 244364, t := 646706, hrt := by decide, hc1 := Block57600.hc1719063, hpExp := Block57600.hpExp719063, ht := by decide },
  { original := ⟨57777, by norm_num⟩, p := 719063, hp := Block57600.hp719063, r := 462663, t := 588655, hrt := by decide, hc1 := Block57600.hc1719063, hpExp := Block57600.hpExp719063, ht := by decide },
  { original := ⟨57778, by norm_num⟩, p := 719101, hp := Block57600.hp719101, r := 604500, t := 299542, hrt := by decide, hc1 := Block57600.hc1719101, hpExp := Block57600.hpExp719101, ht := by decide },
  { original := ⟨57779, by norm_num⟩, p := 719119, hp := Block57600.hp719119, r := 383324, t := 248914, hrt := by decide, hc1 := Block57600.hc1719119, hpExp := Block57600.hpExp719119, ht := by decide },
  { original := ⟨57780, by norm_num⟩, p := 719119, hp := Block57600.hp719119, r := 490137, t := 494030, hrt := by decide, hc1 := Block57600.hc1719119, hpExp := Block57600.hpExp719119, ht := by decide },
  { original := ⟨57781, by norm_num⟩, p := 719119, hp := Block57600.hp719119, r := 544290, t := 695294, hrt := by decide, hc1 := Block57600.hc1719119, hpExp := Block57600.hpExp719119, ht := by decide },
  { original := ⟨57782, by norm_num⟩, p := 719143, hp := Block57600.hp719143, r := 426926, t := 188925, hrt := by decide, hc1 := Block57600.hc1719143, hpExp := Block57600.hpExp719143, ht := by decide },
  { original := ⟨57783, by norm_num⟩, p := 719149, hp := Block57600.hp719149, r := 345230, t := 314481, hrt := by decide, hc1 := Block57600.hc1719149, hpExp := Block57600.hpExp719149, ht := by decide },
  { original := ⟨57784, by norm_num⟩, p := 719149, hp := Block57600.hp719149, r := 514896, t := 563988, hrt := by decide, hc1 := Block57600.hc1719149, hpExp := Block57600.hpExp719149, ht := by decide },
  { original := ⟨57785, by norm_num⟩, p := 719149, hp := Block57600.hp719149, r := 594674, t := 559829, hrt := by decide, hc1 := Block57600.hc1719149, hpExp := Block57600.hpExp719149, ht := by decide },
  { original := ⟨57786, by norm_num⟩, p := 719153, hp := Block57600.hp719153, r := 541526, t := 56581, hrt := by decide, hc1 := Block57600.hc1719153, hpExp := Block57600.hpExp719153, ht := by decide },
  { original := ⟨57787, by norm_num⟩, p := 719177, hp := Block57600.hp719177, r := 266042, t := 588240, hrt := by decide, hc1 := Block57600.hc1719177, hpExp := Block57600.hpExp719177, ht := by decide },
  { original := ⟨57788, by norm_num⟩, p := 719177, hp := Block57600.hp719177, r := 402135, t := 260649, hrt := by decide, hc1 := Block57600.hc1719177, hpExp := Block57600.hpExp719177, ht := by decide },
  { original := ⟨57789, by norm_num⟩, p := 719177, hp := Block57600.hp719177, r := 708074, t := 589465, hrt := by decide, hc1 := Block57600.hc1719177, hpExp := Block57600.hpExp719177, ht := by decide },
  { original := ⟨57790, by norm_num⟩, p := 719197, hp := Block57600.hp719197, r := 81056, t := 466479, hrt := by decide, hc1 := Block57600.hc1719197, hpExp := Block57600.hpExp719197, ht := by decide },
  { original := ⟨57791, by norm_num⟩, p := 719203, hp := Block57600.hp719203, r := 298645, t := 128731, hrt := by decide, hc1 := Block57600.hc1719203, hpExp := Block57600.hpExp719203, ht := by decide },
  { original := ⟨57792, by norm_num⟩, p := 719239, hp := Block57600.hp719239, r := 82252, t := 677192, hrt := by decide, hc1 := Block57600.hc1719239, hpExp := Block57600.hpExp719239, ht := by decide },
  { original := ⟨57793, by norm_num⟩, p := 719267, hp := Block57600.hp719267, r := 136698, t := 256178, hrt := by decide, hc1 := Block57600.hc1719267, hpExp := Block57600.hpExp719267, ht := by decide },
  { original := ⟨57794, by norm_num⟩, p := 719267, hp := Block57600.hp719267, r := 203543, t := 588591, hrt := by decide, hc1 := Block57600.hc1719267, hpExp := Block57600.hpExp719267, ht := by decide },
  { original := ⟨57795, by norm_num⟩, p := 719267, hp := Block57600.hp719267, r := 308806, t := 593765, hrt := by decide, hc1 := Block57600.hc1719267, hpExp := Block57600.hpExp719267, ht := by decide },
  { original := ⟨57796, by norm_num⟩, p := 719281, hp := Block57600.hp719281, r := 706468, t := 666952, hrt := by decide, hc1 := Block57600.hc1719281, hpExp := Block57600.hpExp719281, ht := by decide },
  { original := ⟨57797, by norm_num⟩, p := 719297, hp := Block57600.hp719297, r := 34463, t := 576621, hrt := by decide, hc1 := Block57600.hc1719297, hpExp := Block57600.hpExp719297, ht := by decide },
  { original := ⟨57798, by norm_num⟩, p := 719333, hp := Block57600.hp719333, r := 534468, t := 58707, hrt := by decide, hc1 := Block57600.hc1719333, hpExp := Block57600.hpExp719333, ht := by decide },
  { original := ⟨57799, by norm_num⟩, p := 719351, hp := Block57600.hp719351, r := 257608, t := 700186, hrt := by decide, hc1 := Block57600.hc1719351, hpExp := Block57600.hpExp719351, ht := by decide },
  { original := ⟨57800, by norm_num⟩, p := 719353, hp := Block57600.hp719353, r := 356618, t := 401060, hrt := by decide, hc1 := Block57600.hc1719353, hpExp := Block57600.hpExp719353, ht := by decide },
  { original := ⟨57801, by norm_num⟩, p := 719413, hp := Block57600.hp719413, r := 619514, t := 584969, hrt := by decide, hc1 := Block57600.hc1719413, hpExp := Block57600.hpExp719413, ht := by decide },
  { original := ⟨57802, by norm_num⟩, p := 719419, hp := Block57600.hp719419, r := 18458, t := 42924, hrt := by decide, hc1 := Block57600.hc1719419, hpExp := Block57600.hpExp719419, ht := by decide },
  { original := ⟨57803, by norm_num⟩, p := 719441, hp := Block57600.hp719441, r := 35436, t := 257056, hrt := by decide, hc1 := Block57600.hc1719441, hpExp := Block57600.hpExp719441, ht := by decide },
  { original := ⟨57804, by norm_num⟩, p := 719447, hp := Block57600.hp719447, r := 213699, t := 192688, hrt := by decide, hc1 := Block57600.hc1719447, hpExp := Block57600.hpExp719447, ht := by decide },
  { original := ⟨57805, by norm_num⟩, p := 719447, hp := Block57600.hp719447, r := 297983, t := 211421, hrt := by decide, hc1 := Block57600.hc1719447, hpExp := Block57600.hpExp719447, ht := by decide },
  { original := ⟨57806, by norm_num⟩, p := 719447, hp := Block57600.hp719447, r := 664139, t := 315338, hrt := by decide, hc1 := Block57600.hc1719447, hpExp := Block57600.hpExp719447, ht := by decide },
  { original := ⟨57807, by norm_num⟩, p := 719503, hp := Block57600.hp719503, r := 478885, t := 687228, hrt := by decide, hc1 := Block57600.hc1719503, hpExp := Block57600.hpExp719503, ht := by decide },
  { original := ⟨57808, by norm_num⟩, p := 719533, hp := Block57600.hp719533, r := 280000, t := 400245, hrt := by decide, hc1 := Block57600.hc1719533, hpExp := Block57600.hpExp719533, ht := by decide },
  { original := ⟨57809, by norm_num⟩, p := 719533, hp := Block57600.hp719533, r := 580279, t := 666350, hrt := by decide, hc1 := Block57600.hc1719533, hpExp := Block57600.hpExp719533, ht := by decide },
  { original := ⟨57810, by norm_num⟩, p := 719533, hp := Block57600.hp719533, r := 597230, t := 372471, hrt := by decide, hc1 := Block57600.hc1719533, hpExp := Block57600.hpExp719533, ht := by decide },
  { original := ⟨57811, by norm_num⟩, p := 719567, hp := Block57600.hp719567, r := 546889, t := 199550, hrt := by decide, hc1 := Block57600.hc1719567, hpExp := Block57600.hpExp719567, ht := by decide },
  { original := ⟨57812, by norm_num⟩, p := 719573, hp := Block57600.hp719573, r := 185656, t := 334864, hrt := by decide, hc1 := Block57600.hc1719573, hpExp := Block57600.hpExp719573, ht := by decide },
  { original := ⟨57813, by norm_num⟩, p := 719573, hp := Block57600.hp719573, r := 377957, t := 426477, hrt := by decide, hc1 := Block57600.hc1719573, hpExp := Block57600.hpExp719573, ht := by decide },
  { original := ⟨57814, by norm_num⟩, p := 719573, hp := Block57600.hp719573, r := 534039, t := 677805, hrt := by decide, hc1 := Block57600.hc1719573, hpExp := Block57600.hpExp719573, ht := by decide },
  { original := ⟨57815, by norm_num⟩, p := 719633, hp := Block57600.hp719633, r := 670820, t := 626074, hrt := by decide, hc1 := Block57600.hc1719633, hpExp := Block57600.hpExp719633, ht := by decide },
  { original := ⟨57816, by norm_num⟩, p := 719659, hp := Block57600.hp719659, r := 288405, t := 394588, hrt := by decide, hc1 := Block57600.hc1719659, hpExp := Block57600.hpExp719659, ht := by decide },
  { original := ⟨57817, by norm_num⟩, p := 719681, hp := Block57600.hp719681, r := 541505, t := 54581, hrt := by decide, hc1 := Block57600.hc1719681, hpExp := Block57600.hpExp719681, ht := by decide },
  { original := ⟨57818, by norm_num⟩, p := 719681, hp := Block57600.hp719681, r := 656690, t := 671156, hrt := by decide, hc1 := Block57600.hc1719681, hpExp := Block57600.hpExp719681, ht := by decide },
  { original := ⟨57819, by norm_num⟩, p := 719681, hp := Block57600.hp719681, r := 684916, t := 713625, hrt := by decide, hc1 := Block57600.hc1719681, hpExp := Block57600.hpExp719681, ht := by decide },
  { original := ⟨57820, by norm_num⟩, p := 719683, hp := Block57600.hp719683, r := 113933, t := 3262, hrt := by decide, hc1 := Block57600.hc1719683, hpExp := Block57600.hpExp719683, ht := by decide },
  { original := ⟨57821, by norm_num⟩, p := 719683, hp := Block57600.hp719683, r := 554126, t := 643982, hrt := by decide, hc1 := Block57600.hc1719683, hpExp := Block57600.hpExp719683, ht := by decide },
  { original := ⟨57822, by norm_num⟩, p := 719683, hp := Block57600.hp719683, r := 555597, t := 72439, hrt := by decide, hc1 := Block57600.hc1719683, hpExp := Block57600.hpExp719683, ht := by decide },
  { original := ⟨57823, by norm_num⟩, p := 719699, hp := Block57600.hp719699, r := 335564, t := 243070, hrt := by decide, hc1 := Block57600.hc1719699, hpExp := Block57600.hpExp719699, ht := by decide },
  { original := ⟨57824, by norm_num⟩, p := 719713, hp := Block57600.hp719713, r := 713127, t := 88297, hrt := by decide, hc1 := Block57600.hc1719713, hpExp := Block57600.hpExp719713, ht := by decide },
  { original := ⟨57825, by norm_num⟩, p := 719717, hp := Block57600.hp719717, r := 14287, t := 175908, hrt := by decide, hc1 := Block57600.hc1719717, hpExp := Block57600.hpExp719717, ht := by decide },
  { original := ⟨57826, by norm_num⟩, p := 719717, hp := Block57600.hp719717, r := 379632, t := 466731, hrt := by decide, hc1 := Block57600.hc1719717, hpExp := Block57600.hpExp719717, ht := by decide },
  { original := ⟨57827, by norm_num⟩, p := 719717, hp := Block57600.hp719717, r := 392016, t := 77078, hrt := by decide, hc1 := Block57600.hc1719717, hpExp := Block57600.hpExp719717, ht := by decide },
  { original := ⟨57828, by norm_num⟩, p := 719723, hp := Block57600.hp719723, r := 409616, t := 24259, hrt := by decide, hc1 := Block57600.hc1719723, hpExp := Block57600.hpExp719723, ht := by decide },
  { original := ⟨57829, by norm_num⟩, p := 719723, hp := Block57600.hp719723, r := 522567, t := 412800, hrt := by decide, hc1 := Block57600.hc1719723, hpExp := Block57600.hpExp719723, ht := by decide },
  { original := ⟨57830, by norm_num⟩, p := 719723, hp := Block57600.hp719723, r := 683212, t := 282664, hrt := by decide, hc1 := Block57600.hc1719723, hpExp := Block57600.hpExp719723, ht := by decide },
  { original := ⟨57831, by norm_num⟩, p := 719731, hp := Block57600.hp719731, r := 460271, t := 569511, hrt := by decide, hc1 := Block57600.hc1719731, hpExp := Block57600.hpExp719731, ht := by decide },
  { original := ⟨57832, by norm_num⟩, p := 719749, hp := Block57600.hp719749, r := 326599, t := 121458, hrt := by decide, hc1 := Block57600.hc1719749, hpExp := Block57600.hpExp719749, ht := by decide },
  { original := ⟨57833, by norm_num⟩, p := 719773, hp := Block57600.hp719773, r := 45530, t := 557836, hrt := by decide, hc1 := Block57600.hc1719773, hpExp := Block57600.hpExp719773, ht := by decide },
  { original := ⟨57834, by norm_num⟩, p := 719791, hp := Block57600.hp719791, r := 450174, t := 583493, hrt := by decide, hc1 := Block57600.hc1719791, hpExp := Block57600.hpExp719791, ht := by decide },
  { original := ⟨57835, by norm_num⟩, p := 719839, hp := Block57600.hp719839, r := 228089, t := 373144, hrt := by decide, hc1 := Block57600.hc1719839, hpExp := Block57600.hpExp719839, ht := by decide },
  { original := ⟨57836, by norm_num⟩, p := 719893, hp := Block57600.hp719893, r := 384550, t := 689224, hrt := by decide, hc1 := Block57600.hc1719893, hpExp := Block57600.hpExp719893, ht := by decide },
  { original := ⟨57837, by norm_num⟩, p := 719903, hp := Block57600.hp719903, r := 297903, t := 459671, hrt := by decide, hc1 := Block57600.hc1719903, hpExp := Block57600.hpExp719903, ht := by decide },
  { original := ⟨57838, by norm_num⟩, p := 719903, hp := Block57600.hp719903, r := 434105, t := 547592, hrt := by decide, hc1 := Block57600.hc1719903, hpExp := Block57600.hpExp719903, ht := by decide },
  { original := ⟨57839, by norm_num⟩, p := 719903, hp := Block57600.hp719903, r := 643763, t := 432543, hrt := by decide, hc1 := Block57600.hc1719903, hpExp := Block57600.hpExp719903, ht := by decide },
  { original := ⟨57840, by norm_num⟩, p := 719911, hp := Block57600.hp719911, r := 87805, t := 632975, hrt := by decide, hc1 := Block57600.hc1719911, hpExp := Block57600.hpExp719911, ht := by decide },
  { original := ⟨57841, by norm_num⟩, p := 719947, hp := Block57600.hp719947, r := 47941, t := 172223, hrt := by decide, hc1 := Block57600.hc1719947, hpExp := Block57600.hpExp719947, ht := by decide },
  { original := ⟨57842, by norm_num⟩, p := 719947, hp := Block57600.hp719947, r := 615451, t := 143768, hrt := by decide, hc1 := Block57600.hc1719947, hpExp := Block57600.hpExp719947, ht := by decide },
  { original := ⟨57843, by norm_num⟩, p := 719947, hp := Block57600.hp719947, r := 674594, t := 403956, hrt := by decide, hc1 := Block57600.hc1719947, hpExp := Block57600.hpExp719947, ht := by decide },
  { original := ⟨57844, by norm_num⟩, p := 719951, hp := Block57600.hp719951, r := 427677, t := 408366, hrt := by decide, hc1 := Block57600.hc1719951, hpExp := Block57600.hpExp719951, ht := by decide },
  { original := ⟨57845, by norm_num⟩, p := 719959, hp := Block57600.hp719959, r := 667717, t := 364964, hrt := by decide, hc1 := Block57600.hc1719959, hpExp := Block57600.hpExp719959, ht := by decide },
  { original := ⟨57846, by norm_num⟩, p := 719981, hp := Block57600.hp719981, r := 432594, t := 368872, hrt := by decide, hc1 := Block57600.hc1719981, hpExp := Block57600.hpExp719981, ht := by decide },
  { original := ⟨57847, by norm_num⟩, p := 719981, hp := Block57600.hp719981, r := 515607, t := 405710, hrt := by decide, hc1 := Block57600.hc1719981, hpExp := Block57600.hpExp719981, ht := by decide },
  { original := ⟨57848, by norm_num⟩, p := 719981, hp := Block57600.hp719981, r := 648034, t := 665380, hrt := by decide, hc1 := Block57600.hc1719981, hpExp := Block57600.hpExp719981, ht := by decide },
  { original := ⟨57849, by norm_num⟩, p := 720007, hp := Block57600.hp720007, r := 214301, t := 184331, hrt := by decide, hc1 := Block57600.hc1720007, hpExp := Block57600.hpExp720007, ht := by decide },
  { original := ⟨57850, by norm_num⟩, p := 720007, hp := Block57600.hp720007, r := 305905, t := 61598, hrt := by decide, hc1 := Block57600.hc1720007, hpExp := Block57600.hpExp720007, ht := by decide },
  { original := ⟨57851, by norm_num⟩, p := 720007, hp := Block57600.hp720007, r := 523325, t := 474078, hrt := by decide, hc1 := Block57600.hc1720007, hpExp := Block57600.hpExp720007, ht := by decide },
  { original := ⟨57852, by norm_num⟩, p := 720019, hp := Block57600.hp720019, r := 609460, t := 547728, hrt := by decide, hc1 := Block57600.hc1720019, hpExp := Block57600.hpExp720019, ht := by decide },
  { original := ⟨57853, by norm_num⟩, p := 720023, hp := Block57600.hp720023, r := 448302, t := 237806, hrt := by decide, hc1 := Block57600.hc1720023, hpExp := Block57600.hpExp720023, ht := by decide },
  { original := ⟨57854, by norm_num⟩, p := 720053, hp := Block57600.hp720053, r := 146086, t := 437962, hrt := by decide, hc1 := Block57600.hc1720053, hpExp := Block57600.hpExp720053, ht := by decide },
  { original := ⟨57855, by norm_num⟩, p := 720053, hp := Block57600.hp720053, r := 186741, t := 155227, hrt := by decide, hc1 := Block57600.hc1720053, hpExp := Block57600.hpExp720053, ht := by decide },
  { original := ⟨57856, by norm_num⟩, p := 720053, hp := Block57600.hp720053, r := 465842, t := 126864, hrt := by decide, hc1 := Block57600.hc1720053, hpExp := Block57600.hpExp720053, ht := by decide },
  { original := ⟨57857, by norm_num⟩, p := 720089, hp := Block57600.hp720089, r := 551933, t := 691575, hrt := by decide, hc1 := Block57600.hc1720089, hpExp := Block57600.hpExp720089, ht := by decide },
  { original := ⟨57858, by norm_num⟩, p := 720091, hp := Block57600.hp720091, r := 549768, t := 12193, hrt := by decide, hc1 := Block57600.hc1720091, hpExp := Block57600.hpExp720091, ht := by decide },
  { original := ⟨57859, by norm_num⟩, p := 720101, hp := Block57600.hp720101, r := 367954, t := 691467, hrt := by decide, hc1 := Block57600.hc1720101, hpExp := Block57600.hpExp720101, ht := by decide },
  { original := ⟨57860, by norm_num⟩, p := 720127, hp := Block57600.hp720127, r := 366670, t := 172153, hrt := by decide, hc1 := Block57600.hc1720127, hpExp := Block57600.hpExp720127, ht := by decide },
  { original := ⟨57861, by norm_num⟩, p := 720151, hp := Block57600.hp720151, r := 9161, t := 266196, hrt := by decide, hc1 := Block57600.hc1720151, hpExp := Block57600.hpExp720151, ht := by decide },
  { original := ⟨57862, by norm_num⟩, p := 720179, hp := Block57600.hp720179, r := 614905, t := 371822, hrt := by decide, hc1 := Block57600.hc1720179, hpExp := Block57600.hpExp720179, ht := by decide },
  { original := ⟨57863, by norm_num⟩, p := 720197, hp := Block57600.hp720197, r := 119889, t := 388, hrt := by decide, hc1 := Block57600.hc1720197, hpExp := Block57600.hpExp720197, ht := by decide },
  { original := ⟨57864, by norm_num⟩, p := 720211, hp := Block57600.hp720211, r := 668826, t := 246164, hrt := by decide, hc1 := Block57600.hc1720211, hpExp := Block57600.hpExp720211, ht := by decide },
  { original := ⟨57865, by norm_num⟩, p := 720221, hp := Block57600.hp720221, r := 688019, t := 266857, hrt := by decide, hc1 := Block57600.hc1720221, hpExp := Block57600.hpExp720221, ht := by decide },
  { original := ⟨57866, by norm_num⟩, p := 720229, hp := Block57600.hp720229, r := 268228, t := 383441, hrt := by decide, hc1 := Block57600.hc1720229, hpExp := Block57600.hpExp720229, ht := by decide },
  { original := ⟨57867, by norm_num⟩, p := 720229, hp := Block57600.hp720229, r := 417109, t := 494936, hrt := by decide, hc1 := Block57600.hc1720229, hpExp := Block57600.hpExp720229, ht := by decide },
  { original := ⟨57868, by norm_num⟩, p := 720229, hp := Block57600.hp720229, r := 708991, t := 562081, hrt := by decide, hc1 := Block57600.hc1720229, hpExp := Block57600.hpExp720229, ht := by decide },
  { original := ⟨57869, by norm_num⟩, p := 720241, hp := Block57600.hp720241, r := 626370, t := 576330, hrt := by decide, hc1 := Block57600.hc1720241, hpExp := Block57600.hpExp720241, ht := by decide },
  { original := ⟨57870, by norm_num⟩, p := 720253, hp := Block57600.hp720253, r := 592186, t := 294063, hrt := by decide, hc1 := Block57600.hc1720253, hpExp := Block57600.hpExp720253, ht := by decide },
  { original := ⟨57871, by norm_num⟩, p := 720257, hp := Block57600.hp720257, r := 560892, t := 659755, hrt := by decide, hc1 := Block57600.hc1720257, hpExp := Block57600.hpExp720257, ht := by decide },
  { original := ⟨57872, by norm_num⟩, p := 720283, hp := Block57600.hp720283, r := 541794, t := 271366, hrt := by decide, hc1 := Block57600.hc1720283, hpExp := Block57600.hpExp720283, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime57600 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert57600 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert57600_original : CertSeq 57600 cert57600 := by intro i; fin_cases i <;> rfl

theorem cert57600_rawRoot (i : Fin 256) : rawEval (cert57600 i).p (cert57600 i).r = 0 := by
  exact cert_rawRoot (cert57600 i)

@[simp] theorem prime57600_absNorm (i : Fin 256) :
    (prime57600 i).asIdeal.absNorm = (cert57600 i).p := by
  simp [prime57600]

@[simp] theorem prime57600_inertiaDeg (i : Fin 256) :
    (prime57600 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime57600]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert57600_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert57600_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime57600_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime57600_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
