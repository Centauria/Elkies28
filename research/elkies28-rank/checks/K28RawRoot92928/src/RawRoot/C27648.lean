import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block27648
theorem hp320303 : Nat.Prime 320303 := by norm_num
theorem hc1320303 : (K28Cubic.c1 : ZMod 320303) ≠ 0 := by decide
theorem hpExp320303 : ¬ 320303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320317 : Nat.Prime 320317 := by norm_num
theorem hc1320317 : (K28Cubic.c1 : ZMod 320317) ≠ 0 := by decide
theorem hpExp320317 : ¬ 320317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320339 : Nat.Prime 320339 := by norm_num
theorem hc1320339 : (K28Cubic.c1 : ZMod 320339) ≠ 0 := by decide
theorem hpExp320339 : ¬ 320339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320377 : Nat.Prime 320377 := by norm_num
theorem hc1320377 : (K28Cubic.c1 : ZMod 320377) ≠ 0 := by decide
theorem hpExp320377 : ¬ 320377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320387 : Nat.Prime 320387 := by norm_num
theorem hc1320387 : (K28Cubic.c1 : ZMod 320387) ≠ 0 := by decide
theorem hpExp320387 : ¬ 320387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320389 : Nat.Prime 320389 := by norm_num
theorem hc1320389 : (K28Cubic.c1 : ZMod 320389) ≠ 0 := by decide
theorem hpExp320389 : ¬ 320389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320401 : Nat.Prime 320401 := by norm_num
theorem hc1320401 : (K28Cubic.c1 : ZMod 320401) ≠ 0 := by decide
theorem hpExp320401 : ¬ 320401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320417 : Nat.Prime 320417 := by norm_num
theorem hc1320417 : (K28Cubic.c1 : ZMod 320417) ≠ 0 := by decide
theorem hpExp320417 : ¬ 320417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320521 : Nat.Prime 320521 := by norm_num
theorem hc1320521 : (K28Cubic.c1 : ZMod 320521) ≠ 0 := by decide
theorem hpExp320521 : ¬ 320521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320533 : Nat.Prime 320533 := by norm_num
theorem hc1320533 : (K28Cubic.c1 : ZMod 320533) ≠ 0 := by decide
theorem hpExp320533 : ¬ 320533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320539 : Nat.Prime 320539 := by norm_num
theorem hc1320539 : (K28Cubic.c1 : ZMod 320539) ≠ 0 := by decide
theorem hpExp320539 : ¬ 320539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320561 : Nat.Prime 320561 := by norm_num
theorem hc1320561 : (K28Cubic.c1 : ZMod 320561) ≠ 0 := by decide
theorem hpExp320561 : ¬ 320561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320591 : Nat.Prime 320591 := by norm_num
theorem hc1320591 : (K28Cubic.c1 : ZMod 320591) ≠ 0 := by decide
theorem hpExp320591 : ¬ 320591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320609 : Nat.Prime 320609 := by norm_num
theorem hc1320609 : (K28Cubic.c1 : ZMod 320609) ≠ 0 := by decide
theorem hpExp320609 : ¬ 320609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320611 : Nat.Prime 320611 := by norm_num
theorem hc1320611 : (K28Cubic.c1 : ZMod 320611) ≠ 0 := by decide
theorem hpExp320611 : ¬ 320611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320647 : Nat.Prime 320647 := by norm_num
theorem hc1320647 : (K28Cubic.c1 : ZMod 320647) ≠ 0 := by decide
theorem hpExp320647 : ¬ 320647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320657 : Nat.Prime 320657 := by norm_num
theorem hc1320657 : (K28Cubic.c1 : ZMod 320657) ≠ 0 := by decide
theorem hpExp320657 : ¬ 320657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320659 : Nat.Prime 320659 := by norm_num
theorem hc1320659 : (K28Cubic.c1 : ZMod 320659) ≠ 0 := by decide
theorem hpExp320659 : ¬ 320659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320669 : Nat.Prime 320669 := by norm_num
theorem hc1320669 : (K28Cubic.c1 : ZMod 320669) ≠ 0 := by decide
theorem hpExp320669 : ¬ 320669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320687 : Nat.Prime 320687 := by norm_num
theorem hc1320687 : (K28Cubic.c1 : ZMod 320687) ≠ 0 := by decide
theorem hpExp320687 : ¬ 320687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320693 : Nat.Prime 320693 := by norm_num
theorem hc1320693 : (K28Cubic.c1 : ZMod 320693) ≠ 0 := by decide
theorem hpExp320693 : ¬ 320693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320699 : Nat.Prime 320699 := by norm_num
theorem hc1320699 : (K28Cubic.c1 : ZMod 320699) ≠ 0 := by decide
theorem hpExp320699 : ¬ 320699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320741 : Nat.Prime 320741 := by norm_num
theorem hc1320741 : (K28Cubic.c1 : ZMod 320741) ≠ 0 := by decide
theorem hpExp320741 : ¬ 320741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320759 : Nat.Prime 320759 := by norm_num
theorem hc1320759 : (K28Cubic.c1 : ZMod 320759) ≠ 0 := by decide
theorem hpExp320759 : ¬ 320759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320767 : Nat.Prime 320767 := by norm_num
theorem hc1320767 : (K28Cubic.c1 : ZMod 320767) ≠ 0 := by decide
theorem hpExp320767 : ¬ 320767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320833 : Nat.Prime 320833 := by norm_num
theorem hc1320833 : (K28Cubic.c1 : ZMod 320833) ≠ 0 := by decide
theorem hpExp320833 : ¬ 320833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320851 : Nat.Prime 320851 := by norm_num
theorem hc1320851 : (K28Cubic.c1 : ZMod 320851) ≠ 0 := by decide
theorem hpExp320851 : ¬ 320851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320861 : Nat.Prime 320861 := by norm_num
theorem hc1320861 : (K28Cubic.c1 : ZMod 320861) ≠ 0 := by decide
theorem hpExp320861 : ¬ 320861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320867 : Nat.Prime 320867 := by norm_num
theorem hc1320867 : (K28Cubic.c1 : ZMod 320867) ≠ 0 := by decide
theorem hpExp320867 : ¬ 320867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320899 : Nat.Prime 320899 := by norm_num
theorem hc1320899 : (K28Cubic.c1 : ZMod 320899) ≠ 0 := by decide
theorem hpExp320899 : ¬ 320899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320923 : Nat.Prime 320923 := by norm_num
theorem hc1320923 : (K28Cubic.c1 : ZMod 320923) ≠ 0 := by decide
theorem hpExp320923 : ¬ 320923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320927 : Nat.Prime 320927 := by norm_num
theorem hc1320927 : (K28Cubic.c1 : ZMod 320927) ≠ 0 := by decide
theorem hpExp320927 : ¬ 320927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp320939 : Nat.Prime 320939 := by norm_num
theorem hc1320939 : (K28Cubic.c1 : ZMod 320939) ≠ 0 := by decide
theorem hpExp320939 : ¬ 320939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 320939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321007 : Nat.Prime 321007 := by norm_num
theorem hc1321007 : (K28Cubic.c1 : ZMod 321007) ≠ 0 := by decide
theorem hpExp321007 : ¬ 321007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321017 : Nat.Prime 321017 := by norm_num
theorem hc1321017 : (K28Cubic.c1 : ZMod 321017) ≠ 0 := by decide
theorem hpExp321017 : ¬ 321017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321047 : Nat.Prime 321047 := by norm_num
theorem hc1321047 : (K28Cubic.c1 : ZMod 321047) ≠ 0 := by decide
theorem hpExp321047 : ¬ 321047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321053 : Nat.Prime 321053 := by norm_num
theorem hc1321053 : (K28Cubic.c1 : ZMod 321053) ≠ 0 := by decide
theorem hpExp321053 : ¬ 321053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321073 : Nat.Prime 321073 := by norm_num
theorem hc1321073 : (K28Cubic.c1 : ZMod 321073) ≠ 0 := by decide
theorem hpExp321073 : ¬ 321073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321109 : Nat.Prime 321109 := by norm_num
theorem hc1321109 : (K28Cubic.c1 : ZMod 321109) ≠ 0 := by decide
theorem hpExp321109 : ¬ 321109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321143 : Nat.Prime 321143 := by norm_num
theorem hc1321143 : (K28Cubic.c1 : ZMod 321143) ≠ 0 := by decide
theorem hpExp321143 : ¬ 321143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321163 : Nat.Prime 321163 := by norm_num
theorem hc1321163 : (K28Cubic.c1 : ZMod 321163) ≠ 0 := by decide
theorem hpExp321163 : ¬ 321163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321169 : Nat.Prime 321169 := by norm_num
theorem hc1321169 : (K28Cubic.c1 : ZMod 321169) ≠ 0 := by decide
theorem hpExp321169 : ¬ 321169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321193 : Nat.Prime 321193 := by norm_num
theorem hc1321193 : (K28Cubic.c1 : ZMod 321193) ≠ 0 := by decide
theorem hpExp321193 : ¬ 321193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321199 : Nat.Prime 321199 := by norm_num
theorem hc1321199 : (K28Cubic.c1 : ZMod 321199) ≠ 0 := by decide
theorem hpExp321199 : ¬ 321199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321203 : Nat.Prime 321203 := by norm_num
theorem hc1321203 : (K28Cubic.c1 : ZMod 321203) ≠ 0 := by decide
theorem hpExp321203 : ¬ 321203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321221 : Nat.Prime 321221 := by norm_num
theorem hc1321221 : (K28Cubic.c1 : ZMod 321221) ≠ 0 := by decide
theorem hpExp321221 : ¬ 321221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321227 : Nat.Prime 321227 := by norm_num
theorem hc1321227 : (K28Cubic.c1 : ZMod 321227) ≠ 0 := by decide
theorem hpExp321227 : ¬ 321227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321247 : Nat.Prime 321247 := by norm_num
theorem hc1321247 : (K28Cubic.c1 : ZMod 321247) ≠ 0 := by decide
theorem hpExp321247 : ¬ 321247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321289 : Nat.Prime 321289 := by norm_num
theorem hc1321289 : (K28Cubic.c1 : ZMod 321289) ≠ 0 := by decide
theorem hpExp321289 : ¬ 321289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321301 : Nat.Prime 321301 := by norm_num
theorem hc1321301 : (K28Cubic.c1 : ZMod 321301) ≠ 0 := by decide
theorem hpExp321301 : ¬ 321301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321311 : Nat.Prime 321311 := by norm_num
theorem hc1321311 : (K28Cubic.c1 : ZMod 321311) ≠ 0 := by decide
theorem hpExp321311 : ¬ 321311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321313 : Nat.Prime 321313 := by norm_num
theorem hc1321313 : (K28Cubic.c1 : ZMod 321313) ≠ 0 := by decide
theorem hpExp321313 : ¬ 321313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321319 : Nat.Prime 321319 := by norm_num
theorem hc1321319 : (K28Cubic.c1 : ZMod 321319) ≠ 0 := by decide
theorem hpExp321319 : ¬ 321319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321331 : Nat.Prime 321331 := by norm_num
theorem hc1321331 : (K28Cubic.c1 : ZMod 321331) ≠ 0 := by decide
theorem hpExp321331 : ¬ 321331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321341 : Nat.Prime 321341 := by norm_num
theorem hc1321341 : (K28Cubic.c1 : ZMod 321341) ≠ 0 := by decide
theorem hpExp321341 : ¬ 321341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321367 : Nat.Prime 321367 := by norm_num
theorem hc1321367 : (K28Cubic.c1 : ZMod 321367) ≠ 0 := by decide
theorem hpExp321367 : ¬ 321367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321371 : Nat.Prime 321371 := by norm_num
theorem hc1321371 : (K28Cubic.c1 : ZMod 321371) ≠ 0 := by decide
theorem hpExp321371 : ¬ 321371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321397 : Nat.Prime 321397 := by norm_num
theorem hc1321397 : (K28Cubic.c1 : ZMod 321397) ≠ 0 := by decide
theorem hpExp321397 : ¬ 321397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321427 : Nat.Prime 321427 := by norm_num
theorem hc1321427 : (K28Cubic.c1 : ZMod 321427) ≠ 0 := by decide
theorem hpExp321427 : ¬ 321427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321443 : Nat.Prime 321443 := by norm_num
theorem hc1321443 : (K28Cubic.c1 : ZMod 321443) ≠ 0 := by decide
theorem hpExp321443 : ¬ 321443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321449 : Nat.Prime 321449 := by norm_num
theorem hc1321449 : (K28Cubic.c1 : ZMod 321449) ≠ 0 := by decide
theorem hpExp321449 : ¬ 321449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321467 : Nat.Prime 321467 := by norm_num
theorem hc1321467 : (K28Cubic.c1 : ZMod 321467) ≠ 0 := by decide
theorem hpExp321467 : ¬ 321467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321469 : Nat.Prime 321469 := by norm_num
theorem hc1321469 : (K28Cubic.c1 : ZMod 321469) ≠ 0 := by decide
theorem hpExp321469 : ¬ 321469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321509 : Nat.Prime 321509 := by norm_num
theorem hc1321509 : (K28Cubic.c1 : ZMod 321509) ≠ 0 := by decide
theorem hpExp321509 : ¬ 321509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321547 : Nat.Prime 321547 := by norm_num
theorem hc1321547 : (K28Cubic.c1 : ZMod 321547) ≠ 0 := by decide
theorem hpExp321547 : ¬ 321547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321553 : Nat.Prime 321553 := by norm_num
theorem hc1321553 : (K28Cubic.c1 : ZMod 321553) ≠ 0 := by decide
theorem hpExp321553 : ¬ 321553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321569 : Nat.Prime 321569 := by norm_num
theorem hc1321569 : (K28Cubic.c1 : ZMod 321569) ≠ 0 := by decide
theorem hpExp321569 : ¬ 321569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321611 : Nat.Prime 321611 := by norm_num
theorem hc1321611 : (K28Cubic.c1 : ZMod 321611) ≠ 0 := by decide
theorem hpExp321611 : ¬ 321611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321617 : Nat.Prime 321617 := by norm_num
theorem hc1321617 : (K28Cubic.c1 : ZMod 321617) ≠ 0 := by decide
theorem hpExp321617 : ¬ 321617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321619 : Nat.Prime 321619 := by norm_num
theorem hc1321619 : (K28Cubic.c1 : ZMod 321619) ≠ 0 := by decide
theorem hpExp321619 : ¬ 321619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321631 : Nat.Prime 321631 := by norm_num
theorem hc1321631 : (K28Cubic.c1 : ZMod 321631) ≠ 0 := by decide
theorem hpExp321631 : ¬ 321631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321647 : Nat.Prime 321647 := by norm_num
theorem hc1321647 : (K28Cubic.c1 : ZMod 321647) ≠ 0 := by decide
theorem hpExp321647 : ¬ 321647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321709 : Nat.Prime 321709 := by norm_num
theorem hc1321709 : (K28Cubic.c1 : ZMod 321709) ≠ 0 := by decide
theorem hpExp321709 : ¬ 321709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321743 : Nat.Prime 321743 := by norm_num
theorem hc1321743 : (K28Cubic.c1 : ZMod 321743) ≠ 0 := by decide
theorem hpExp321743 : ¬ 321743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321751 : Nat.Prime 321751 := by norm_num
theorem hc1321751 : (K28Cubic.c1 : ZMod 321751) ≠ 0 := by decide
theorem hpExp321751 : ¬ 321751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321757 : Nat.Prime 321757 := by norm_num
theorem hc1321757 : (K28Cubic.c1 : ZMod 321757) ≠ 0 := by decide
theorem hpExp321757 : ¬ 321757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321779 : Nat.Prime 321779 := by norm_num
theorem hc1321779 : (K28Cubic.c1 : ZMod 321779) ≠ 0 := by decide
theorem hpExp321779 : ¬ 321779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321799 : Nat.Prime 321799 := by norm_num
theorem hc1321799 : (K28Cubic.c1 : ZMod 321799) ≠ 0 := by decide
theorem hpExp321799 : ¬ 321799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321817 : Nat.Prime 321817 := by norm_num
theorem hc1321817 : (K28Cubic.c1 : ZMod 321817) ≠ 0 := by decide
theorem hpExp321817 : ¬ 321817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321823 : Nat.Prime 321823 := by norm_num
theorem hc1321823 : (K28Cubic.c1 : ZMod 321823) ≠ 0 := by decide
theorem hpExp321823 : ¬ 321823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321829 : Nat.Prime 321829 := by norm_num
theorem hc1321829 : (K28Cubic.c1 : ZMod 321829) ≠ 0 := by decide
theorem hpExp321829 : ¬ 321829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321851 : Nat.Prime 321851 := by norm_num
theorem hc1321851 : (K28Cubic.c1 : ZMod 321851) ≠ 0 := by decide
theorem hpExp321851 : ¬ 321851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321889 : Nat.Prime 321889 := by norm_num
theorem hc1321889 : (K28Cubic.c1 : ZMod 321889) ≠ 0 := by decide
theorem hpExp321889 : ¬ 321889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321901 : Nat.Prime 321901 := by norm_num
theorem hc1321901 : (K28Cubic.c1 : ZMod 321901) ≠ 0 := by decide
theorem hpExp321901 : ¬ 321901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321947 : Nat.Prime 321947 := by norm_num
theorem hc1321947 : (K28Cubic.c1 : ZMod 321947) ≠ 0 := by decide
theorem hpExp321947 : ¬ 321947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp321949 : Nat.Prime 321949 := by norm_num
theorem hc1321949 : (K28Cubic.c1 : ZMod 321949) ≠ 0 := by decide
theorem hpExp321949 : ¬ 321949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 321949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322001 : Nat.Prime 322001 := by norm_num
theorem hc1322001 : (K28Cubic.c1 : ZMod 322001) ≠ 0 := by decide
theorem hpExp322001 : ¬ 322001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322013 : Nat.Prime 322013 := by norm_num
theorem hc1322013 : (K28Cubic.c1 : ZMod 322013) ≠ 0 := by decide
theorem hpExp322013 : ¬ 322013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322037 : Nat.Prime 322037 := by norm_num
theorem hc1322037 : (K28Cubic.c1 : ZMod 322037) ≠ 0 := by decide
theorem hpExp322037 : ¬ 322037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322051 : Nat.Prime 322051 := by norm_num
theorem hc1322051 : (K28Cubic.c1 : ZMod 322051) ≠ 0 := by decide
theorem hpExp322051 : ¬ 322051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322057 : Nat.Prime 322057 := by norm_num
theorem hc1322057 : (K28Cubic.c1 : ZMod 322057) ≠ 0 := by decide
theorem hpExp322057 : ¬ 322057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322073 : Nat.Prime 322073 := by norm_num
theorem hc1322073 : (K28Cubic.c1 : ZMod 322073) ≠ 0 := by decide
theorem hpExp322073 : ¬ 322073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322097 : Nat.Prime 322097 := by norm_num
theorem hc1322097 : (K28Cubic.c1 : ZMod 322097) ≠ 0 := by decide
theorem hpExp322097 : ¬ 322097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322109 : Nat.Prime 322109 := by norm_num
theorem hc1322109 : (K28Cubic.c1 : ZMod 322109) ≠ 0 := by decide
theorem hpExp322109 : ¬ 322109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322111 : Nat.Prime 322111 := by norm_num
theorem hc1322111 : (K28Cubic.c1 : ZMod 322111) ≠ 0 := by decide
theorem hpExp322111 : ¬ 322111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322139 : Nat.Prime 322139 := by norm_num
theorem hc1322139 : (K28Cubic.c1 : ZMod 322139) ≠ 0 := by decide
theorem hpExp322139 : ¬ 322139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322169 : Nat.Prime 322169 := by norm_num
theorem hc1322169 : (K28Cubic.c1 : ZMod 322169) ≠ 0 := by decide
theorem hpExp322169 : ¬ 322169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322193 : Nat.Prime 322193 := by norm_num
theorem hc1322193 : (K28Cubic.c1 : ZMod 322193) ≠ 0 := by decide
theorem hpExp322193 : ¬ 322193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322213 : Nat.Prime 322213 := by norm_num
theorem hc1322213 : (K28Cubic.c1 : ZMod 322213) ≠ 0 := by decide
theorem hpExp322213 : ¬ 322213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322229 : Nat.Prime 322229 := by norm_num
theorem hc1322229 : (K28Cubic.c1 : ZMod 322229) ≠ 0 := by decide
theorem hpExp322229 : ¬ 322229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322237 : Nat.Prime 322237 := by norm_num
theorem hc1322237 : (K28Cubic.c1 : ZMod 322237) ≠ 0 := by decide
theorem hpExp322237 : ¬ 322237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322243 : Nat.Prime 322243 := by norm_num
theorem hc1322243 : (K28Cubic.c1 : ZMod 322243) ≠ 0 := by decide
theorem hpExp322243 : ¬ 322243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322247 : Nat.Prime 322247 := by norm_num
theorem hc1322247 : (K28Cubic.c1 : ZMod 322247) ≠ 0 := by decide
theorem hpExp322247 : ¬ 322247 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322247 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322249 : Nat.Prime 322249 := by norm_num
theorem hc1322249 : (K28Cubic.c1 : ZMod 322249) ≠ 0 := by decide
theorem hpExp322249 : ¬ 322249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322261 : Nat.Prime 322261 := by norm_num
theorem hc1322261 : (K28Cubic.c1 : ZMod 322261) ≠ 0 := by decide
theorem hpExp322261 : ¬ 322261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322319 : Nat.Prime 322319 := by norm_num
theorem hc1322319 : (K28Cubic.c1 : ZMod 322319) ≠ 0 := by decide
theorem hpExp322319 : ¬ 322319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322327 : Nat.Prime 322327 := by norm_num
theorem hc1322327 : (K28Cubic.c1 : ZMod 322327) ≠ 0 := by decide
theorem hpExp322327 : ¬ 322327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322339 : Nat.Prime 322339 := by norm_num
theorem hc1322339 : (K28Cubic.c1 : ZMod 322339) ≠ 0 := by decide
theorem hpExp322339 : ¬ 322339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322349 : Nat.Prime 322349 := by norm_num
theorem hc1322349 : (K28Cubic.c1 : ZMod 322349) ≠ 0 := by decide
theorem hpExp322349 : ¬ 322349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322351 : Nat.Prime 322351 := by norm_num
theorem hc1322351 : (K28Cubic.c1 : ZMod 322351) ≠ 0 := by decide
theorem hpExp322351 : ¬ 322351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322409 : Nat.Prime 322409 := by norm_num
theorem hc1322409 : (K28Cubic.c1 : ZMod 322409) ≠ 0 := by decide
theorem hpExp322409 : ¬ 322409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322429 : Nat.Prime 322429 := by norm_num
theorem hc1322429 : (K28Cubic.c1 : ZMod 322429) ≠ 0 := by decide
theorem hpExp322429 : ¬ 322429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322433 : Nat.Prime 322433 := by norm_num
theorem hc1322433 : (K28Cubic.c1 : ZMod 322433) ≠ 0 := by decide
theorem hpExp322433 : ¬ 322433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322459 : Nat.Prime 322459 := by norm_num
theorem hc1322459 : (K28Cubic.c1 : ZMod 322459) ≠ 0 := by decide
theorem hpExp322459 : ¬ 322459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322463 : Nat.Prime 322463 := by norm_num
theorem hc1322463 : (K28Cubic.c1 : ZMod 322463) ≠ 0 := by decide
theorem hpExp322463 : ¬ 322463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322501 : Nat.Prime 322501 := by norm_num
theorem hc1322501 : (K28Cubic.c1 : ZMod 322501) ≠ 0 := by decide
theorem hpExp322501 : ¬ 322501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322513 : Nat.Prime 322513 := by norm_num
theorem hc1322513 : (K28Cubic.c1 : ZMod 322513) ≠ 0 := by decide
theorem hpExp322513 : ¬ 322513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322519 : Nat.Prime 322519 := by norm_num
theorem hc1322519 : (K28Cubic.c1 : ZMod 322519) ≠ 0 := by decide
theorem hpExp322519 : ¬ 322519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322537 : Nat.Prime 322537 := by norm_num
theorem hc1322537 : (K28Cubic.c1 : ZMod 322537) ≠ 0 := by decide
theorem hpExp322537 : ¬ 322537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322559 : Nat.Prime 322559 := by norm_num
theorem hc1322559 : (K28Cubic.c1 : ZMod 322559) ≠ 0 := by decide
theorem hpExp322559 : ¬ 322559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322571 : Nat.Prime 322571 := by norm_num
theorem hc1322571 : (K28Cubic.c1 : ZMod 322571) ≠ 0 := by decide
theorem hpExp322571 : ¬ 322571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322573 : Nat.Prime 322573 := by norm_num
theorem hc1322573 : (K28Cubic.c1 : ZMod 322573) ≠ 0 := by decide
theorem hpExp322573 : ¬ 322573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322583 : Nat.Prime 322583 := by norm_num
theorem hc1322583 : (K28Cubic.c1 : ZMod 322583) ≠ 0 := by decide
theorem hpExp322583 : ¬ 322583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322589 : Nat.Prime 322589 := by norm_num
theorem hc1322589 : (K28Cubic.c1 : ZMod 322589) ≠ 0 := by decide
theorem hpExp322589 : ¬ 322589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322613 : Nat.Prime 322613 := by norm_num
theorem hc1322613 : (K28Cubic.c1 : ZMod 322613) ≠ 0 := by decide
theorem hpExp322613 : ¬ 322613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322631 : Nat.Prime 322631 := by norm_num
theorem hc1322631 : (K28Cubic.c1 : ZMod 322631) ≠ 0 := by decide
theorem hpExp322631 : ¬ 322631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322633 : Nat.Prime 322633 := by norm_num
theorem hc1322633 : (K28Cubic.c1 : ZMod 322633) ≠ 0 := by decide
theorem hpExp322633 : ¬ 322633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322669 : Nat.Prime 322669 := by norm_num
theorem hc1322669 : (K28Cubic.c1 : ZMod 322669) ≠ 0 := by decide
theorem hpExp322669 : ¬ 322669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322709 : Nat.Prime 322709 := by norm_num
theorem hc1322709 : (K28Cubic.c1 : ZMod 322709) ≠ 0 := by decide
theorem hpExp322709 : ¬ 322709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322727 : Nat.Prime 322727 := by norm_num
theorem hc1322727 : (K28Cubic.c1 : ZMod 322727) ≠ 0 := by decide
theorem hpExp322727 : ¬ 322727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322747 : Nat.Prime 322747 := by norm_num
theorem hc1322747 : (K28Cubic.c1 : ZMod 322747) ≠ 0 := by decide
theorem hpExp322747 : ¬ 322747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322757 : Nat.Prime 322757 := by norm_num
theorem hc1322757 : (K28Cubic.c1 : ZMod 322757) ≠ 0 := by decide
theorem hpExp322757 : ¬ 322757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322769 : Nat.Prime 322769 := by norm_num
theorem hc1322769 : (K28Cubic.c1 : ZMod 322769) ≠ 0 := by decide
theorem hpExp322769 : ¬ 322769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322781 : Nat.Prime 322781 := by norm_num
theorem hc1322781 : (K28Cubic.c1 : ZMod 322781) ≠ 0 := by decide
theorem hpExp322781 : ¬ 322781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322783 : Nat.Prime 322783 := by norm_num
theorem hc1322783 : (K28Cubic.c1 : ZMod 322783) ≠ 0 := by decide
theorem hpExp322783 : ¬ 322783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322807 : Nat.Prime 322807 := by norm_num
theorem hc1322807 : (K28Cubic.c1 : ZMod 322807) ≠ 0 := by decide
theorem hpExp322807 : ¬ 322807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322849 : Nat.Prime 322849 := by norm_num
theorem hc1322849 : (K28Cubic.c1 : ZMod 322849) ≠ 0 := by decide
theorem hpExp322849 : ¬ 322849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322859 : Nat.Prime 322859 := by norm_num
theorem hc1322859 : (K28Cubic.c1 : ZMod 322859) ≠ 0 := by decide
theorem hpExp322859 : ¬ 322859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322921 : Nat.Prime 322921 := by norm_num
theorem hc1322921 : (K28Cubic.c1 : ZMod 322921) ≠ 0 := by decide
theorem hpExp322921 : ¬ 322921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322939 : Nat.Prime 322939 := by norm_num
theorem hc1322939 : (K28Cubic.c1 : ZMod 322939) ≠ 0 := by decide
theorem hpExp322939 : ¬ 322939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322951 : Nat.Prime 322951 := by norm_num
theorem hc1322951 : (K28Cubic.c1 : ZMod 322951) ≠ 0 := by decide
theorem hpExp322951 : ¬ 322951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322969 : Nat.Prime 322969 := by norm_num
theorem hc1322969 : (K28Cubic.c1 : ZMod 322969) ≠ 0 := by decide
theorem hpExp322969 : ¬ 322969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp322997 : Nat.Prime 322997 := by norm_num
theorem hc1322997 : (K28Cubic.c1 : ZMod 322997) ≠ 0 := by decide
theorem hpExp322997 : ¬ 322997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 322997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323003 : Nat.Prime 323003 := by norm_num
theorem hc1323003 : (K28Cubic.c1 : ZMod 323003) ≠ 0 := by decide
theorem hpExp323003 : ¬ 323003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323009 : Nat.Prime 323009 := by norm_num
theorem hc1323009 : (K28Cubic.c1 : ZMod 323009) ≠ 0 := by decide
theorem hpExp323009 : ¬ 323009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323027 : Nat.Prime 323027 := by norm_num
theorem hc1323027 : (K28Cubic.c1 : ZMod 323027) ≠ 0 := by decide
theorem hpExp323027 : ¬ 323027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323053 : Nat.Prime 323053 := by norm_num
theorem hc1323053 : (K28Cubic.c1 : ZMod 323053) ≠ 0 := by decide
theorem hpExp323053 : ¬ 323053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323083 : Nat.Prime 323083 := by norm_num
theorem hc1323083 : (K28Cubic.c1 : ZMod 323083) ≠ 0 := by decide
theorem hpExp323083 : ¬ 323083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323087 : Nat.Prime 323087 := by norm_num
theorem hc1323087 : (K28Cubic.c1 : ZMod 323087) ≠ 0 := by decide
theorem hpExp323087 : ¬ 323087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323093 : Nat.Prime 323093 := by norm_num
theorem hc1323093 : (K28Cubic.c1 : ZMod 323093) ≠ 0 := by decide
theorem hpExp323093 : ¬ 323093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323131 : Nat.Prime 323131 := by norm_num
theorem hc1323131 : (K28Cubic.c1 : ZMod 323131) ≠ 0 := by decide
theorem hpExp323131 : ¬ 323131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323149 : Nat.Prime 323149 := by norm_num
theorem hc1323149 : (K28Cubic.c1 : ZMod 323149) ≠ 0 := by decide
theorem hpExp323149 : ¬ 323149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323201 : Nat.Prime 323201 := by norm_num
theorem hc1323201 : (K28Cubic.c1 : ZMod 323201) ≠ 0 := by decide
theorem hpExp323201 : ¬ 323201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323207 : Nat.Prime 323207 := by norm_num
theorem hc1323207 : (K28Cubic.c1 : ZMod 323207) ≠ 0 := by decide
theorem hpExp323207 : ¬ 323207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323243 : Nat.Prime 323243 := by norm_num
theorem hc1323243 : (K28Cubic.c1 : ZMod 323243) ≠ 0 := by decide
theorem hpExp323243 : ¬ 323243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323273 : Nat.Prime 323273 := by norm_num
theorem hc1323273 : (K28Cubic.c1 : ZMod 323273) ≠ 0 := by decide
theorem hpExp323273 : ¬ 323273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323333 : Nat.Prime 323333 := by norm_num
theorem hc1323333 : (K28Cubic.c1 : ZMod 323333) ≠ 0 := by decide
theorem hpExp323333 : ¬ 323333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323339 : Nat.Prime 323339 := by norm_num
theorem hc1323339 : (K28Cubic.c1 : ZMod 323339) ≠ 0 := by decide
theorem hpExp323339 : ¬ 323339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323369 : Nat.Prime 323369 := by norm_num
theorem hc1323369 : (K28Cubic.c1 : ZMod 323369) ≠ 0 := by decide
theorem hpExp323369 : ¬ 323369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323371 : Nat.Prime 323371 := by norm_num
theorem hc1323371 : (K28Cubic.c1 : ZMod 323371) ≠ 0 := by decide
theorem hpExp323371 : ¬ 323371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323377 : Nat.Prime 323377 := by norm_num
theorem hc1323377 : (K28Cubic.c1 : ZMod 323377) ≠ 0 := by decide
theorem hpExp323377 : ¬ 323377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323381 : Nat.Prime 323381 := by norm_num
theorem hc1323381 : (K28Cubic.c1 : ZMod 323381) ≠ 0 := by decide
theorem hpExp323381 : ¬ 323381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323383 : Nat.Prime 323383 := by norm_num
theorem hc1323383 : (K28Cubic.c1 : ZMod 323383) ≠ 0 := by decide
theorem hpExp323383 : ¬ 323383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323413 : Nat.Prime 323413 := by norm_num
theorem hc1323413 : (K28Cubic.c1 : ZMod 323413) ≠ 0 := by decide
theorem hpExp323413 : ¬ 323413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323419 : Nat.Prime 323419 := by norm_num
theorem hc1323419 : (K28Cubic.c1 : ZMod 323419) ≠ 0 := by decide
theorem hpExp323419 : ¬ 323419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323441 : Nat.Prime 323441 := by norm_num
theorem hc1323441 : (K28Cubic.c1 : ZMod 323441) ≠ 0 := by decide
theorem hpExp323441 : ¬ 323441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323467 : Nat.Prime 323467 := by norm_num
theorem hc1323467 : (K28Cubic.c1 : ZMod 323467) ≠ 0 := by decide
theorem hpExp323467 : ¬ 323467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323473 : Nat.Prime 323473 := by norm_num
theorem hc1323473 : (K28Cubic.c1 : ZMod 323473) ≠ 0 := by decide
theorem hpExp323473 : ¬ 323473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323507 : Nat.Prime 323507 := by norm_num
theorem hc1323507 : (K28Cubic.c1 : ZMod 323507) ≠ 0 := by decide
theorem hpExp323507 : ¬ 323507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323537 : Nat.Prime 323537 := by norm_num
theorem hc1323537 : (K28Cubic.c1 : ZMod 323537) ≠ 0 := by decide
theorem hpExp323537 : ¬ 323537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323549 : Nat.Prime 323549 := by norm_num
theorem hc1323549 : (K28Cubic.c1 : ZMod 323549) ≠ 0 := by decide
theorem hpExp323549 : ¬ 323549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323581 : Nat.Prime 323581 := by norm_num
theorem hc1323581 : (K28Cubic.c1 : ZMod 323581) ≠ 0 := by decide
theorem hpExp323581 : ¬ 323581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323591 : Nat.Prime 323591 := by norm_num
theorem hc1323591 : (K28Cubic.c1 : ZMod 323591) ≠ 0 := by decide
theorem hpExp323591 : ¬ 323591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323641 : Nat.Prime 323641 := by norm_num
theorem hc1323641 : (K28Cubic.c1 : ZMod 323641) ≠ 0 := by decide
theorem hpExp323641 : ¬ 323641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323651 : Nat.Prime 323651 := by norm_num
theorem hc1323651 : (K28Cubic.c1 : ZMod 323651) ≠ 0 := by decide
theorem hpExp323651 : ¬ 323651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323707 : Nat.Prime 323707 := by norm_num
theorem hc1323707 : (K28Cubic.c1 : ZMod 323707) ≠ 0 := by decide
theorem hpExp323707 : ¬ 323707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323711 : Nat.Prime 323711 := by norm_num
theorem hc1323711 : (K28Cubic.c1 : ZMod 323711) ≠ 0 := by decide
theorem hpExp323711 : ¬ 323711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323717 : Nat.Prime 323717 := by norm_num
theorem hc1323717 : (K28Cubic.c1 : ZMod 323717) ≠ 0 := by decide
theorem hpExp323717 : ¬ 323717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323759 : Nat.Prime 323759 := by norm_num
theorem hc1323759 : (K28Cubic.c1 : ZMod 323759) ≠ 0 := by decide
theorem hpExp323759 : ¬ 323759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323767 : Nat.Prime 323767 := by norm_num
theorem hc1323767 : (K28Cubic.c1 : ZMod 323767) ≠ 0 := by decide
theorem hpExp323767 : ¬ 323767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323789 : Nat.Prime 323789 := by norm_num
theorem hc1323789 : (K28Cubic.c1 : ZMod 323789) ≠ 0 := by decide
theorem hpExp323789 : ¬ 323789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323797 : Nat.Prime 323797 := by norm_num
theorem hc1323797 : (K28Cubic.c1 : ZMod 323797) ≠ 0 := by decide
theorem hpExp323797 : ¬ 323797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp323801 : Nat.Prime 323801 := by norm_num
theorem hc1323801 : (K28Cubic.c1 : ZMod 323801) ≠ 0 := by decide
theorem hpExp323801 : ¬ 323801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 323801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block27648

/-- Raw-root certificates 27648 through 27903; original columns are stored explicitly. -/
def cert27648 : Fin 256 → RootCert := ![
  { original := ⟨27665, by norm_num⟩, p := 320303, hp := Block27648.hp320303, r := 155630, t := 286823, hrt := by decide, hc1 := Block27648.hc1320303, hpExp := Block27648.hpExp320303, ht := by decide },
  { original := ⟨27666, by norm_num⟩, p := 320317, hp := Block27648.hp320317, r := 123619, t := 229572, hrt := by decide, hc1 := Block27648.hc1320317, hpExp := Block27648.hpExp320317, ht := by decide },
  { original := ⟨27667, by norm_num⟩, p := 320339, hp := Block27648.hp320339, r := 269427, t := 236125, hrt := by decide, hc1 := Block27648.hc1320339, hpExp := Block27648.hpExp320339, ht := by decide },
  { original := ⟨27668, by norm_num⟩, p := 320377, hp := Block27648.hp320377, r := 213258, t := 273785, hrt := by decide, hc1 := Block27648.hc1320377, hpExp := Block27648.hpExp320377, ht := by decide },
  { original := ⟨27669, by norm_num⟩, p := 320387, hp := Block27648.hp320387, r := 252014, t := 205201, hrt := by decide, hc1 := Block27648.hc1320387, hpExp := Block27648.hpExp320387, ht := by decide },
  { original := ⟨27670, by norm_num⟩, p := 320389, hp := Block27648.hp320389, r := 81974, t := 250026, hrt := by decide, hc1 := Block27648.hc1320389, hpExp := Block27648.hpExp320389, ht := by decide },
  { original := ⟨27671, by norm_num⟩, p := 320401, hp := Block27648.hp320401, r := 40184, t := 30678, hrt := by decide, hc1 := Block27648.hc1320401, hpExp := Block27648.hpExp320401, ht := by decide },
  { original := ⟨27672, by norm_num⟩, p := 320417, hp := Block27648.hp320417, r := 3863, t := 200017, hrt := by decide, hc1 := Block27648.hc1320417, hpExp := Block27648.hpExp320417, ht := by decide },
  { original := ⟨27673, by norm_num⟩, p := 320521, hp := Block27648.hp320521, r := 261495, t := 252738, hrt := by decide, hc1 := Block27648.hc1320521, hpExp := Block27648.hpExp320521, ht := by decide },
  { original := ⟨27674, by norm_num⟩, p := 320533, hp := Block27648.hp320533, r := 22122, t := 108690, hrt := by decide, hc1 := Block27648.hc1320533, hpExp := Block27648.hpExp320533, ht := by decide },
  { original := ⟨27675, by norm_num⟩, p := 320533, hp := Block27648.hp320533, r := 125153, t := 310520, hrt := by decide, hc1 := Block27648.hc1320533, hpExp := Block27648.hpExp320533, ht := by decide },
  { original := ⟨27676, by norm_num⟩, p := 320533, hp := Block27648.hp320533, r := 261269, t := 221856, hrt := by decide, hc1 := Block27648.hc1320533, hpExp := Block27648.hpExp320533, ht := by decide },
  { original := ⟨27677, by norm_num⟩, p := 320539, hp := Block27648.hp320539, r := 174855, t := 274748, hrt := by decide, hc1 := Block27648.hc1320539, hpExp := Block27648.hpExp320539, ht := by decide },
  { original := ⟨27678, by norm_num⟩, p := 320561, hp := Block27648.hp320561, r := 86837, t := 225664, hrt := by decide, hc1 := Block27648.hc1320561, hpExp := Block27648.hpExp320561, ht := by decide },
  { original := ⟨27679, by norm_num⟩, p := 320591, hp := Block27648.hp320591, r := 105515, t := 278563, hrt := by decide, hc1 := Block27648.hc1320591, hpExp := Block27648.hpExp320591, ht := by decide },
  { original := ⟨27680, by norm_num⟩, p := 320609, hp := Block27648.hp320609, r := 27347, t := 4122, hrt := by decide, hc1 := Block27648.hc1320609, hpExp := Block27648.hpExp320609, ht := by decide },
  { original := ⟨27681, by norm_num⟩, p := 320611, hp := Block27648.hp320611, r := 96995, t := 28757, hrt := by decide, hc1 := Block27648.hc1320611, hpExp := Block27648.hpExp320611, ht := by decide },
  { original := ⟨27682, by norm_num⟩, p := 320647, hp := Block27648.hp320647, r := 265409, t := 123380, hrt := by decide, hc1 := Block27648.hc1320647, hpExp := Block27648.hpExp320647, ht := by decide },
  { original := ⟨27683, by norm_num⟩, p := 320657, hp := Block27648.hp320657, r := 68395, t := 44501, hrt := by decide, hc1 := Block27648.hc1320657, hpExp := Block27648.hpExp320657, ht := by decide },
  { original := ⟨27684, by norm_num⟩, p := 320659, hp := Block27648.hp320659, r := 314884, t := 129240, hrt := by decide, hc1 := Block27648.hc1320659, hpExp := Block27648.hpExp320659, ht := by decide },
  { original := ⟨27685, by norm_num⟩, p := 320669, hp := Block27648.hp320669, r := 196288, t := 199094, hrt := by decide, hc1 := Block27648.hc1320669, hpExp := Block27648.hpExp320669, ht := by decide },
  { original := ⟨27686, by norm_num⟩, p := 320687, hp := Block27648.hp320687, r := 76420, t := 219619, hrt := by decide, hc1 := Block27648.hc1320687, hpExp := Block27648.hpExp320687, ht := by decide },
  { original := ⟨27687, by norm_num⟩, p := 320687, hp := Block27648.hp320687, r := 198642, t := 193756, hrt := by decide, hc1 := Block27648.hc1320687, hpExp := Block27648.hpExp320687, ht := by decide },
  { original := ⟨27688, by norm_num⟩, p := 320687, hp := Block27648.hp320687, r := 240938, t := 227999, hrt := by decide, hc1 := Block27648.hc1320687, hpExp := Block27648.hpExp320687, ht := by decide },
  { original := ⟨27689, by norm_num⟩, p := 320693, hp := Block27648.hp320693, r := 176499, t := 58146, hrt := by decide, hc1 := Block27648.hc1320693, hpExp := Block27648.hpExp320693, ht := by decide },
  { original := ⟨27690, by norm_num⟩, p := 320699, hp := Block27648.hp320699, r := 291471, t := 118047, hrt := by decide, hc1 := Block27648.hc1320699, hpExp := Block27648.hpExp320699, ht := by decide },
  { original := ⟨27691, by norm_num⟩, p := 320741, hp := Block27648.hp320741, r := 147881, t := 149149, hrt := by decide, hc1 := Block27648.hc1320741, hpExp := Block27648.hpExp320741, ht := by decide },
  { original := ⟨27692, by norm_num⟩, p := 320759, hp := Block27648.hp320759, r := 183891, t := 175189, hrt := by decide, hc1 := Block27648.hc1320759, hpExp := Block27648.hpExp320759, ht := by decide },
  { original := ⟨27693, by norm_num⟩, p := 320767, hp := Block27648.hp320767, r := 190074, t := 256548, hrt := by decide, hc1 := Block27648.hc1320767, hpExp := Block27648.hpExp320767, ht := by decide },
  { original := ⟨27694, by norm_num⟩, p := 320833, hp := Block27648.hp320833, r := 280080, t := 108458, hrt := by decide, hc1 := Block27648.hc1320833, hpExp := Block27648.hpExp320833, ht := by decide },
  { original := ⟨27695, by norm_num⟩, p := 320851, hp := Block27648.hp320851, r := 187734, t := 162220, hrt := by decide, hc1 := Block27648.hc1320851, hpExp := Block27648.hpExp320851, ht := by decide },
  { original := ⟨27696, by norm_num⟩, p := 320861, hp := Block27648.hp320861, r := 171288, t := 259976, hrt := by decide, hc1 := Block27648.hc1320861, hpExp := Block27648.hpExp320861, ht := by decide },
  { original := ⟨27697, by norm_num⟩, p := 320867, hp := Block27648.hp320867, r := 159028, t := 191183, hrt := by decide, hc1 := Block27648.hc1320867, hpExp := Block27648.hpExp320867, ht := by decide },
  { original := ⟨27698, by norm_num⟩, p := 320899, hp := Block27648.hp320899, r := 256817, t := 192200, hrt := by decide, hc1 := Block27648.hc1320899, hpExp := Block27648.hpExp320899, ht := by decide },
  { original := ⟨27699, by norm_num⟩, p := 320923, hp := Block27648.hp320923, r := 21109, t := 114056, hrt := by decide, hc1 := Block27648.hc1320923, hpExp := Block27648.hpExp320923, ht := by decide },
  { original := ⟨27700, by norm_num⟩, p := 320927, hp := Block27648.hp320927, r := 61930, t := 75313, hrt := by decide, hc1 := Block27648.hc1320927, hpExp := Block27648.hpExp320927, ht := by decide },
  { original := ⟨27701, by norm_num⟩, p := 320939, hp := Block27648.hp320939, r := 72271, t := 109947, hrt := by decide, hc1 := Block27648.hc1320939, hpExp := Block27648.hpExp320939, ht := by decide },
  { original := ⟨27702, by norm_num⟩, p := 320939, hp := Block27648.hp320939, r := 82394, t := 152026, hrt := by decide, hc1 := Block27648.hc1320939, hpExp := Block27648.hpExp320939, ht := by decide },
  { original := ⟨27703, by norm_num⟩, p := 320939, hp := Block27648.hp320939, r := 156115, t := 58966, hrt := by decide, hc1 := Block27648.hc1320939, hpExp := Block27648.hpExp320939, ht := by decide },
  { original := ⟨27704, by norm_num⟩, p := 321007, hp := Block27648.hp321007, r := 235123, t := 162759, hrt := by decide, hc1 := Block27648.hc1321007, hpExp := Block27648.hpExp321007, ht := by decide },
  { original := ⟨27705, by norm_num⟩, p := 321017, hp := Block27648.hp321017, r := 176080, t := 315365, hrt := by decide, hc1 := Block27648.hc1321017, hpExp := Block27648.hpExp321017, ht := by decide },
  { original := ⟨27706, by norm_num⟩, p := 321047, hp := Block27648.hp321047, r := 274415, t := 276860, hrt := by decide, hc1 := Block27648.hc1321047, hpExp := Block27648.hpExp321047, ht := by decide },
  { original := ⟨27707, by norm_num⟩, p := 321053, hp := Block27648.hp321053, r := 189897, t := 98796, hrt := by decide, hc1 := Block27648.hc1321053, hpExp := Block27648.hpExp321053, ht := by decide },
  { original := ⟨27708, by norm_num⟩, p := 321073, hp := Block27648.hp321073, r := 109309, t := 49827, hrt := by decide, hc1 := Block27648.hc1321073, hpExp := Block27648.hpExp321073, ht := by decide },
  { original := ⟨27709, by norm_num⟩, p := 321109, hp := Block27648.hp321109, r := 203077, t := 128980, hrt := by decide, hc1 := Block27648.hc1321109, hpExp := Block27648.hpExp321109, ht := by decide },
  { original := ⟨27710, by norm_num⟩, p := 321143, hp := Block27648.hp321143, r := 154198, t := 42657, hrt := by decide, hc1 := Block27648.hc1321143, hpExp := Block27648.hpExp321143, ht := by decide },
  { original := ⟨27711, by norm_num⟩, p := 321163, hp := Block27648.hp321163, r := 277911, t := 304443, hrt := by decide, hc1 := Block27648.hc1321163, hpExp := Block27648.hpExp321163, ht := by decide },
  { original := ⟨27712, by norm_num⟩, p := 321169, hp := Block27648.hp321169, r := 233238, t := 178226, hrt := by decide, hc1 := Block27648.hc1321169, hpExp := Block27648.hpExp321169, ht := by decide },
  { original := ⟨27713, by norm_num⟩, p := 321193, hp := Block27648.hp321193, r := 69064, t := 168977, hrt := by decide, hc1 := Block27648.hc1321193, hpExp := Block27648.hpExp321193, ht := by decide },
  { original := ⟨27714, by norm_num⟩, p := 321199, hp := Block27648.hp321199, r := 272434, t := 309204, hrt := by decide, hc1 := Block27648.hc1321199, hpExp := Block27648.hpExp321199, ht := by decide },
  { original := ⟨27715, by norm_num⟩, p := 321203, hp := Block27648.hp321203, r := 105568, t := 59173, hrt := by decide, hc1 := Block27648.hc1321203, hpExp := Block27648.hpExp321203, ht := by decide },
  { original := ⟨27716, by norm_num⟩, p := 321221, hp := Block27648.hp321221, r := 129878, t := 32390, hrt := by decide, hc1 := Block27648.hc1321221, hpExp := Block27648.hpExp321221, ht := by decide },
  { original := ⟨27717, by norm_num⟩, p := 321227, hp := Block27648.hp321227, r := 246259, t := 161493, hrt := by decide, hc1 := Block27648.hc1321227, hpExp := Block27648.hpExp321227, ht := by decide },
  { original := ⟨27718, by norm_num⟩, p := 321247, hp := Block27648.hp321247, r := 278207, t := 254851, hrt := by decide, hc1 := Block27648.hc1321247, hpExp := Block27648.hpExp321247, ht := by decide },
  { original := ⟨27719, by norm_num⟩, p := 321289, hp := Block27648.hp321289, r := 23897, t := 240492, hrt := by decide, hc1 := Block27648.hc1321289, hpExp := Block27648.hpExp321289, ht := by decide },
  { original := ⟨27720, by norm_num⟩, p := 321289, hp := Block27648.hp321289, r := 71825, t := 316048, hrt := by decide, hc1 := Block27648.hc1321289, hpExp := Block27648.hpExp321289, ht := by decide },
  { original := ⟨27721, by norm_num⟩, p := 321289, hp := Block27648.hp321289, r := 166807, t := 86038, hrt := by decide, hc1 := Block27648.hc1321289, hpExp := Block27648.hpExp321289, ht := by decide },
  { original := ⟨27722, by norm_num⟩, p := 321301, hp := Block27648.hp321301, r := 306004, t := 136689, hrt := by decide, hc1 := Block27648.hc1321301, hpExp := Block27648.hpExp321301, ht := by decide },
  { original := ⟨27723, by norm_num⟩, p := 321311, hp := Block27648.hp321311, r := 258205, t := 290762, hrt := by decide, hc1 := Block27648.hc1321311, hpExp := Block27648.hpExp321311, ht := by decide },
  { original := ⟨27724, by norm_num⟩, p := 321313, hp := Block27648.hp321313, r := 193784, t := 151063, hrt := by decide, hc1 := Block27648.hc1321313, hpExp := Block27648.hpExp321313, ht := by decide },
  { original := ⟨27725, by norm_num⟩, p := 321319, hp := Block27648.hp321319, r := 267698, t := 86308, hrt := by decide, hc1 := Block27648.hc1321319, hpExp := Block27648.hpExp321319, ht := by decide },
  { original := ⟨27726, by norm_num⟩, p := 321331, hp := Block27648.hp321331, r := 50222, t := 205084, hrt := by decide, hc1 := Block27648.hc1321331, hpExp := Block27648.hpExp321331, ht := by decide },
  { original := ⟨27727, by norm_num⟩, p := 321331, hp := Block27648.hp321331, r := 106750, t := 83226, hrt := by decide, hc1 := Block27648.hc1321331, hpExp := Block27648.hpExp321331, ht := by decide },
  { original := ⟨27728, by norm_num⟩, p := 321331, hp := Block27648.hp321331, r := 164177, t := 33021, hrt := by decide, hc1 := Block27648.hc1321331, hpExp := Block27648.hpExp321331, ht := by decide },
  { original := ⟨27729, by norm_num⟩, p := 321341, hp := Block27648.hp321341, r := 11173, t := 256751, hrt := by decide, hc1 := Block27648.hc1321341, hpExp := Block27648.hpExp321341, ht := by decide },
  { original := ⟨27730, by norm_num⟩, p := 321341, hp := Block27648.hp321341, r := 146601, t := 234640, hrt := by decide, hc1 := Block27648.hc1321341, hpExp := Block27648.hpExp321341, ht := by decide },
  { original := ⟨27731, by norm_num⟩, p := 321341, hp := Block27648.hp321341, r := 310042, t := 151291, hrt := by decide, hc1 := Block27648.hc1321341, hpExp := Block27648.hpExp321341, ht := by decide },
  { original := ⟨27732, by norm_num⟩, p := 321367, hp := Block27648.hp321367, r := 239413, t := 92785, hrt := by decide, hc1 := Block27648.hc1321367, hpExp := Block27648.hpExp321367, ht := by decide },
  { original := ⟨27733, by norm_num⟩, p := 321371, hp := Block27648.hp321371, r := 2073, t := 215382, hrt := by decide, hc1 := Block27648.hc1321371, hpExp := Block27648.hpExp321371, ht := by decide },
  { original := ⟨27734, by norm_num⟩, p := 321371, hp := Block27648.hp321371, r := 159174, t := 199205, hrt := by decide, hc1 := Block27648.hc1321371, hpExp := Block27648.hpExp321371, ht := by decide },
  { original := ⟨27735, by norm_num⟩, p := 321371, hp := Block27648.hp321371, r := 245708, t := 228155, hrt := by decide, hc1 := Block27648.hc1321371, hpExp := Block27648.hpExp321371, ht := by decide },
  { original := ⟨27736, by norm_num⟩, p := 321397, hp := Block27648.hp321397, r := 58590, t := 11466, hrt := by decide, hc1 := Block27648.hc1321397, hpExp := Block27648.hpExp321397, ht := by decide },
  { original := ⟨27737, by norm_num⟩, p := 321397, hp := Block27648.hp321397, r := 87744, t := 127533, hrt := by decide, hc1 := Block27648.hc1321397, hpExp := Block27648.hpExp321397, ht := by decide },
  { original := ⟨27738, by norm_num⟩, p := 321397, hp := Block27648.hp321397, r := 297010, t := 182398, hrt := by decide, hc1 := Block27648.hc1321397, hpExp := Block27648.hpExp321397, ht := by decide },
  { original := ⟨27739, by norm_num⟩, p := 321427, hp := Block27648.hp321427, r := 102568, t := 39932, hrt := by decide, hc1 := Block27648.hc1321427, hpExp := Block27648.hpExp321427, ht := by decide },
  { original := ⟨27740, by norm_num⟩, p := 321443, hp := Block27648.hp321443, r := 59664, t := 133001, hrt := by decide, hc1 := Block27648.hc1321443, hpExp := Block27648.hpExp321443, ht := by decide },
  { original := ⟨27741, by norm_num⟩, p := 321443, hp := Block27648.hp321443, r := 157511, t := 101365, hrt := by decide, hc1 := Block27648.hc1321443, hpExp := Block27648.hpExp321443, ht := by decide },
  { original := ⟨27742, by norm_num⟩, p := 321443, hp := Block27648.hp321443, r := 219829, t := 87077, hrt := by decide, hc1 := Block27648.hc1321443, hpExp := Block27648.hpExp321443, ht := by decide },
  { original := ⟨27743, by norm_num⟩, p := 321449, hp := Block27648.hp321449, r := 138928, t := 315445, hrt := by decide, hc1 := Block27648.hc1321449, hpExp := Block27648.hpExp321449, ht := by decide },
  { original := ⟨27744, by norm_num⟩, p := 321467, hp := Block27648.hp321467, r := 69743, t := 222829, hrt := by decide, hc1 := Block27648.hc1321467, hpExp := Block27648.hpExp321467, ht := by decide },
  { original := ⟨27745, by norm_num⟩, p := 321469, hp := Block27648.hp321469, r := 267175, t := 280243, hrt := by decide, hc1 := Block27648.hc1321469, hpExp := Block27648.hpExp321469, ht := by decide },
  { original := ⟨27746, by norm_num⟩, p := 321509, hp := Block27648.hp321509, r := 280713, t := 221410, hrt := by decide, hc1 := Block27648.hc1321509, hpExp := Block27648.hpExp321509, ht := by decide },
  { original := ⟨27747, by norm_num⟩, p := 321547, hp := Block27648.hp321547, r := 288279, t := 16517, hrt := by decide, hc1 := Block27648.hc1321547, hpExp := Block27648.hpExp321547, ht := by decide },
  { original := ⟨27748, by norm_num⟩, p := 321553, hp := Block27648.hp321553, r := 155880, t := 131213, hrt := by decide, hc1 := Block27648.hc1321553, hpExp := Block27648.hpExp321553, ht := by decide },
  { original := ⟨27749, by norm_num⟩, p := 321569, hp := Block27648.hp321569, r := 52141, t := 133920, hrt := by decide, hc1 := Block27648.hc1321569, hpExp := Block27648.hpExp321569, ht := by decide },
  { original := ⟨27750, by norm_num⟩, p := 321611, hp := Block27648.hp321611, r := 278014, t := 76374, hrt := by decide, hc1 := Block27648.hc1321611, hpExp := Block27648.hpExp321611, ht := by decide },
  { original := ⟨27751, by norm_num⟩, p := 321617, hp := Block27648.hp321617, r := 80727, t := 180170, hrt := by decide, hc1 := Block27648.hc1321617, hpExp := Block27648.hpExp321617, ht := by decide },
  { original := ⟨27752, by norm_num⟩, p := 321617, hp := Block27648.hp321617, r := 202802, t := 210371, hrt := by decide, hc1 := Block27648.hc1321617, hpExp := Block27648.hpExp321617, ht := by decide },
  { original := ⟨27753, by norm_num⟩, p := 321617, hp := Block27648.hp321617, r := 256357, t := 252693, hrt := by decide, hc1 := Block27648.hc1321617, hpExp := Block27648.hpExp321617, ht := by decide },
  { original := ⟨27754, by norm_num⟩, p := 321619, hp := Block27648.hp321619, r := 169742, t := 28058, hrt := by decide, hc1 := Block27648.hc1321619, hpExp := Block27648.hpExp321619, ht := by decide },
  { original := ⟨27755, by norm_num⟩, p := 321631, hp := Block27648.hp321631, r := 83409, t := 122914, hrt := by decide, hc1 := Block27648.hc1321631, hpExp := Block27648.hpExp321631, ht := by decide },
  { original := ⟨27756, by norm_num⟩, p := 321631, hp := Block27648.hp321631, r := 139270, t := 43283, hrt := by decide, hc1 := Block27648.hc1321631, hpExp := Block27648.hpExp321631, ht := by decide },
  { original := ⟨27757, by norm_num⟩, p := 321631, hp := Block27648.hp321631, r := 260875, t := 155434, hrt := by decide, hc1 := Block27648.hc1321631, hpExp := Block27648.hpExp321631, ht := by decide },
  { original := ⟨27758, by norm_num⟩, p := 321647, hp := Block27648.hp321647, r := 50064, t := 188005, hrt := by decide, hc1 := Block27648.hc1321647, hpExp := Block27648.hpExp321647, ht := by decide },
  { original := ⟨27759, by norm_num⟩, p := 321709, hp := Block27648.hp321709, r := 33515, t := 11668, hrt := by decide, hc1 := Block27648.hc1321709, hpExp := Block27648.hpExp321709, ht := by decide },
  { original := ⟨27760, by norm_num⟩, p := 321709, hp := Block27648.hp321709, r := 181444, t := 247303, hrt := by decide, hc1 := Block27648.hc1321709, hpExp := Block27648.hpExp321709, ht := by decide },
  { original := ⟨27761, by norm_num⟩, p := 321709, hp := Block27648.hp321709, r := 309539, t := 62738, hrt := by decide, hc1 := Block27648.hc1321709, hpExp := Block27648.hpExp321709, ht := by decide },
  { original := ⟨27762, by norm_num⟩, p := 321743, hp := Block27648.hp321743, r := 66983, t := 280687, hrt := by decide, hc1 := Block27648.hc1321743, hpExp := Block27648.hpExp321743, ht := by decide },
  { original := ⟨27763, by norm_num⟩, p := 321751, hp := Block27648.hp321751, r := 272930, t := 112658, hrt := by decide, hc1 := Block27648.hc1321751, hpExp := Block27648.hpExp321751, ht := by decide },
  { original := ⟨27764, by norm_num⟩, p := 321757, hp := Block27648.hp321757, r := 81805, t := 245662, hrt := by decide, hc1 := Block27648.hc1321757, hpExp := Block27648.hpExp321757, ht := by decide },
  { original := ⟨27765, by norm_num⟩, p := 321779, hp := Block27648.hp321779, r := 320036, t := 230622, hrt := by decide, hc1 := Block27648.hc1321779, hpExp := Block27648.hpExp321779, ht := by decide },
  { original := ⟨27766, by norm_num⟩, p := 321799, hp := Block27648.hp321799, r := 160752, t := 162800, hrt := by decide, hc1 := Block27648.hc1321799, hpExp := Block27648.hpExp321799, ht := by decide },
  { original := ⟨27767, by norm_num⟩, p := 321817, hp := Block27648.hp321817, r := 205051, t := 272863, hrt := by decide, hc1 := Block27648.hc1321817, hpExp := Block27648.hpExp321817, ht := by decide },
  { original := ⟨27768, by norm_num⟩, p := 321823, hp := Block27648.hp321823, r := 119913, t := 148022, hrt := by decide, hc1 := Block27648.hc1321823, hpExp := Block27648.hpExp321823, ht := by decide },
  { original := ⟨27769, by norm_num⟩, p := 321823, hp := Block27648.hp321823, r := 231109, t := 51674, hrt := by decide, hc1 := Block27648.hc1321823, hpExp := Block27648.hpExp321823, ht := by decide },
  { original := ⟨27770, by norm_num⟩, p := 321823, hp := Block27648.hp321823, r := 272625, t := 122127, hrt := by decide, hc1 := Block27648.hc1321823, hpExp := Block27648.hpExp321823, ht := by decide },
  { original := ⟨27771, by norm_num⟩, p := 321829, hp := Block27648.hp321829, r := 2501, t := 28622, hrt := by decide, hc1 := Block27648.hc1321829, hpExp := Block27648.hpExp321829, ht := by decide },
  { original := ⟨27772, by norm_num⟩, p := 321829, hp := Block27648.hp321829, r := 91239, t := 144787, hrt := by decide, hc1 := Block27648.hc1321829, hpExp := Block27648.hpExp321829, ht := by decide },
  { original := ⟨27773, by norm_num⟩, p := 321829, hp := Block27648.hp321829, r := 252204, t := 148420, hrt := by decide, hc1 := Block27648.hc1321829, hpExp := Block27648.hpExp321829, ht := by decide },
  { original := ⟨27774, by norm_num⟩, p := 321851, hp := Block27648.hp321851, r := 127912, t := 8914, hrt := by decide, hc1 := Block27648.hc1321851, hpExp := Block27648.hpExp321851, ht := by decide },
  { original := ⟨27775, by norm_num⟩, p := 321889, hp := Block27648.hp321889, r := 113644, t := 97647, hrt := by decide, hc1 := Block27648.hc1321889, hpExp := Block27648.hpExp321889, ht := by decide },
  { original := ⟨27776, by norm_num⟩, p := 321901, hp := Block27648.hp321901, r := 34842, t := 153936, hrt := by decide, hc1 := Block27648.hc1321901, hpExp := Block27648.hpExp321901, ht := by decide },
  { original := ⟨27777, by norm_num⟩, p := 321947, hp := Block27648.hp321947, r := 288913, t := 73098, hrt := by decide, hc1 := Block27648.hc1321947, hpExp := Block27648.hpExp321947, ht := by decide },
  { original := ⟨27778, by norm_num⟩, p := 321949, hp := Block27648.hp321949, r := 5668, t := 148533, hrt := by decide, hc1 := Block27648.hc1321949, hpExp := Block27648.hpExp321949, ht := by decide },
  { original := ⟨27779, by norm_num⟩, p := 322001, hp := Block27648.hp322001, r := 297737, t := 10231, hrt := by decide, hc1 := Block27648.hc1322001, hpExp := Block27648.hpExp322001, ht := by decide },
  { original := ⟨27780, by norm_num⟩, p := 322013, hp := Block27648.hp322013, r := 246246, t := 253926, hrt := by decide, hc1 := Block27648.hc1322013, hpExp := Block27648.hpExp322013, ht := by decide },
  { original := ⟨27781, by norm_num⟩, p := 322037, hp := Block27648.hp322037, r := 269745, t := 258774, hrt := by decide, hc1 := Block27648.hc1322037, hpExp := Block27648.hpExp322037, ht := by decide },
  { original := ⟨27782, by norm_num⟩, p := 322051, hp := Block27648.hp322051, r := 62691, t := 178675, hrt := by decide, hc1 := Block27648.hc1322051, hpExp := Block27648.hpExp322051, ht := by decide },
  { original := ⟨27783, by norm_num⟩, p := 322057, hp := Block27648.hp322057, r := 277221, t := 108927, hrt := by decide, hc1 := Block27648.hc1322057, hpExp := Block27648.hpExp322057, ht := by decide },
  { original := ⟨27784, by norm_num⟩, p := 322073, hp := Block27648.hp322073, r := 274000, t := 74465, hrt := by decide, hc1 := Block27648.hc1322073, hpExp := Block27648.hpExp322073, ht := by decide },
  { original := ⟨27785, by norm_num⟩, p := 322073, hp := Block27648.hp322073, r := 292508, t := 275651, hrt := by decide, hc1 := Block27648.hc1322073, hpExp := Block27648.hpExp322073, ht := by decide },
  { original := ⟨27786, by norm_num⟩, p := 322073, hp := Block27648.hp322073, r := 305645, t := 294030, hrt := by decide, hc1 := Block27648.hc1322073, hpExp := Block27648.hpExp322073, ht := by decide },
  { original := ⟨27787, by norm_num⟩, p := 322097, hp := Block27648.hp322097, r := 315029, t := 250253, hrt := by decide, hc1 := Block27648.hc1322097, hpExp := Block27648.hpExp322097, ht := by decide },
  { original := ⟨27788, by norm_num⟩, p := 322109, hp := Block27648.hp322109, r := 239643, t := 192098, hrt := by decide, hc1 := Block27648.hc1322109, hpExp := Block27648.hpExp322109, ht := by decide },
  { original := ⟨27789, by norm_num⟩, p := 322111, hp := Block27648.hp322111, r := 79316, t := 317172, hrt := by decide, hc1 := Block27648.hc1322111, hpExp := Block27648.hpExp322111, ht := by decide },
  { original := ⟨27790, by norm_num⟩, p := 322111, hp := Block27648.hp322111, r := 115982, t := 27438, hrt := by decide, hc1 := Block27648.hc1322111, hpExp := Block27648.hpExp322111, ht := by decide },
  { original := ⟨27791, by norm_num⟩, p := 322111, hp := Block27648.hp322111, r := 181909, t := 299612, hrt := by decide, hc1 := Block27648.hc1322111, hpExp := Block27648.hpExp322111, ht := by decide },
  { original := ⟨27792, by norm_num⟩, p := 322139, hp := Block27648.hp322139, r := 101045, t := 187809, hrt := by decide, hc1 := Block27648.hc1322139, hpExp := Block27648.hpExp322139, ht := by decide },
  { original := ⟨27793, by norm_num⟩, p := 322169, hp := Block27648.hp322169, r := 262045, t := 65276, hrt := by decide, hc1 := Block27648.hc1322169, hpExp := Block27648.hpExp322169, ht := by decide },
  { original := ⟨27794, by norm_num⟩, p := 322193, hp := Block27648.hp322193, r := 29661, t := 286703, hrt := by decide, hc1 := Block27648.hc1322193, hpExp := Block27648.hpExp322193, ht := by decide },
  { original := ⟨27795, by norm_num⟩, p := 322213, hp := Block27648.hp322213, r := 194524, t := 225352, hrt := by decide, hc1 := Block27648.hc1322213, hpExp := Block27648.hpExp322213, ht := by decide },
  { original := ⟨27796, by norm_num⟩, p := 322229, hp := Block27648.hp322229, r := 304767, t := 121159, hrt := by decide, hc1 := Block27648.hc1322229, hpExp := Block27648.hpExp322229, ht := by decide },
  { original := ⟨27797, by norm_num⟩, p := 322237, hp := Block27648.hp322237, r := 205907, t := 228887, hrt := by decide, hc1 := Block27648.hc1322237, hpExp := Block27648.hpExp322237, ht := by decide },
  { original := ⟨27798, by norm_num⟩, p := 322243, hp := Block27648.hp322243, r := 105036, t := 250228, hrt := by decide, hc1 := Block27648.hc1322243, hpExp := Block27648.hpExp322243, ht := by decide },
  { original := ⟨27799, by norm_num⟩, p := 322243, hp := Block27648.hp322243, r := 132764, t := 19093, hrt := by decide, hc1 := Block27648.hc1322243, hpExp := Block27648.hpExp322243, ht := by decide },
  { original := ⟨27800, by norm_num⟩, p := 322243, hp := Block27648.hp322243, r := 281764, t := 52922, hrt := by decide, hc1 := Block27648.hc1322243, hpExp := Block27648.hpExp322243, ht := by decide },
  { original := ⟨27801, by norm_num⟩, p := 322247, hp := Block27648.hp322247, r := 247900, t := 7669, hrt := by decide, hc1 := Block27648.hc1322247, hpExp := Block27648.hpExp322247, ht := by decide },
  { original := ⟨27802, by norm_num⟩, p := 322249, hp := Block27648.hp322249, r := 298179, t := 293873, hrt := by decide, hc1 := Block27648.hc1322249, hpExp := Block27648.hpExp322249, ht := by decide },
  { original := ⟨27803, by norm_num⟩, p := 322261, hp := Block27648.hp322261, r := 200146, t := 193150, hrt := by decide, hc1 := Block27648.hc1322261, hpExp := Block27648.hpExp322261, ht := by decide },
  { original := ⟨27804, by norm_num⟩, p := 322319, hp := Block27648.hp322319, r := 49953, t := 44146, hrt := by decide, hc1 := Block27648.hc1322319, hpExp := Block27648.hpExp322319, ht := by decide },
  { original := ⟨27805, by norm_num⟩, p := 322327, hp := Block27648.hp322327, r := 89239, t := 215731, hrt := by decide, hc1 := Block27648.hc1322327, hpExp := Block27648.hpExp322327, ht := by decide },
  { original := ⟨27806, by norm_num⟩, p := 322339, hp := Block27648.hp322339, r := 148944, t := 156600, hrt := by decide, hc1 := Block27648.hc1322339, hpExp := Block27648.hpExp322339, ht := by decide },
  { original := ⟨27807, by norm_num⟩, p := 322339, hp := Block27648.hp322339, r := 186257, t := 149972, hrt := by decide, hc1 := Block27648.hc1322339, hpExp := Block27648.hpExp322339, ht := by decide },
  { original := ⟨27808, by norm_num⟩, p := 322339, hp := Block27648.hp322339, r := 304346, t := 15767, hrt := by decide, hc1 := Block27648.hc1322339, hpExp := Block27648.hpExp322339, ht := by decide },
  { original := ⟨27809, by norm_num⟩, p := 322349, hp := Block27648.hp322349, r := 57379, t := 4640, hrt := by decide, hc1 := Block27648.hc1322349, hpExp := Block27648.hpExp322349, ht := by decide },
  { original := ⟨27810, by norm_num⟩, p := 322351, hp := Block27648.hp322351, r := 168095, t := 82215, hrt := by decide, hc1 := Block27648.hc1322351, hpExp := Block27648.hpExp322351, ht := by decide },
  { original := ⟨27811, by norm_num⟩, p := 322409, hp := Block27648.hp322409, r := 30889, t := 18477, hrt := by decide, hc1 := Block27648.hc1322409, hpExp := Block27648.hpExp322409, ht := by decide },
  { original := ⟨27812, by norm_num⟩, p := 322409, hp := Block27648.hp322409, r := 152449, t := 68414, hrt := by decide, hc1 := Block27648.hc1322409, hpExp := Block27648.hpExp322409, ht := by decide },
  { original := ⟨27813, by norm_num⟩, p := 322409, hp := Block27648.hp322409, r := 213728, t := 235518, hrt := by decide, hc1 := Block27648.hc1322409, hpExp := Block27648.hpExp322409, ht := by decide },
  { original := ⟨27814, by norm_num⟩, p := 322429, hp := Block27648.hp322429, r := 60390, t := 117228, hrt := by decide, hc1 := Block27648.hc1322429, hpExp := Block27648.hpExp322429, ht := by decide },
  { original := ⟨27815, by norm_num⟩, p := 322429, hp := Block27648.hp322429, r := 269844, t := 51228, hrt := by decide, hc1 := Block27648.hc1322429, hpExp := Block27648.hpExp322429, ht := by decide },
  { original := ⟨27816, by norm_num⟩, p := 322429, hp := Block27648.hp322429, r := 299769, t := 153973, hrt := by decide, hc1 := Block27648.hc1322429, hpExp := Block27648.hpExp322429, ht := by decide },
  { original := ⟨27817, by norm_num⟩, p := 322433, hp := Block27648.hp322433, r := 33866, t := 270373, hrt := by decide, hc1 := Block27648.hc1322433, hpExp := Block27648.hpExp322433, ht := by decide },
  { original := ⟨27818, by norm_num⟩, p := 322433, hp := Block27648.hp322433, r := 135132, t := 24237, hrt := by decide, hc1 := Block27648.hc1322433, hpExp := Block27648.hpExp322433, ht := by decide },
  { original := ⟨27819, by norm_num⟩, p := 322433, hp := Block27648.hp322433, r := 235966, t := 27823, hrt := by decide, hc1 := Block27648.hc1322433, hpExp := Block27648.hpExp322433, ht := by decide },
  { original := ⟨27820, by norm_num⟩, p := 322459, hp := Block27648.hp322459, r := 186429, t := 159727, hrt := by decide, hc1 := Block27648.hc1322459, hpExp := Block27648.hpExp322459, ht := by decide },
  { original := ⟨27821, by norm_num⟩, p := 322463, hp := Block27648.hp322463, r := 161822, t := 106809, hrt := by decide, hc1 := Block27648.hc1322463, hpExp := Block27648.hpExp322463, ht := by decide },
  { original := ⟨27822, by norm_num⟩, p := 322501, hp := Block27648.hp322501, r := 83250, t := 269972, hrt := by decide, hc1 := Block27648.hc1322501, hpExp := Block27648.hpExp322501, ht := by decide },
  { original := ⟨27823, by norm_num⟩, p := 322513, hp := Block27648.hp322513, r := 317563, t := 257633, hrt := by decide, hc1 := Block27648.hc1322513, hpExp := Block27648.hpExp322513, ht := by decide },
  { original := ⟨27824, by norm_num⟩, p := 322519, hp := Block27648.hp322519, r := 146816, t := 3374, hrt := by decide, hc1 := Block27648.hc1322519, hpExp := Block27648.hpExp322519, ht := by decide },
  { original := ⟨27825, by norm_num⟩, p := 322537, hp := Block27648.hp322537, r := 174888, t := 191300, hrt := by decide, hc1 := Block27648.hc1322537, hpExp := Block27648.hpExp322537, ht := by decide },
  { original := ⟨27826, by norm_num⟩, p := 322559, hp := Block27648.hp322559, r := 166286, t := 170383, hrt := by decide, hc1 := Block27648.hc1322559, hpExp := Block27648.hpExp322559, ht := by decide },
  { original := ⟨27827, by norm_num⟩, p := 322559, hp := Block27648.hp322559, r := 311372, t := 55917, hrt := by decide, hc1 := Block27648.hc1322559, hpExp := Block27648.hpExp322559, ht := by decide },
  { original := ⟨27828, by norm_num⟩, p := 322559, hp := Block27648.hp322559, r := 315983, t := 96259, hrt := by decide, hc1 := Block27648.hc1322559, hpExp := Block27648.hpExp322559, ht := by decide },
  { original := ⟨27829, by norm_num⟩, p := 322571, hp := Block27648.hp322571, r := 126224, t := 13843, hrt := by decide, hc1 := Block27648.hc1322571, hpExp := Block27648.hpExp322571, ht := by decide },
  { original := ⟨27830, by norm_num⟩, p := 322571, hp := Block27648.hp322571, r := 157113, t := 35426, hrt := by decide, hc1 := Block27648.hc1322571, hpExp := Block27648.hpExp322571, ht := by decide },
  { original := ⟨27831, by norm_num⟩, p := 322571, hp := Block27648.hp322571, r := 279842, t := 273302, hrt := by decide, hc1 := Block27648.hc1322571, hpExp := Block27648.hpExp322571, ht := by decide },
  { original := ⟨27832, by norm_num⟩, p := 322573, hp := Block27648.hp322573, r := 73648, t := 121471, hrt := by decide, hc1 := Block27648.hc1322573, hpExp := Block27648.hpExp322573, ht := by decide },
  { original := ⟨27833, by norm_num⟩, p := 322583, hp := Block27648.hp322583, r := 140579, t := 132302, hrt := by decide, hc1 := Block27648.hc1322583, hpExp := Block27648.hpExp322583, ht := by decide },
  { original := ⟨27834, by norm_num⟩, p := 322589, hp := Block27648.hp322589, r := 159524, t := 159082, hrt := by decide, hc1 := Block27648.hc1322589, hpExp := Block27648.hpExp322589, ht := by decide },
  { original := ⟨27835, by norm_num⟩, p := 322613, hp := Block27648.hp322613, r := 16138, t := 188378, hrt := by decide, hc1 := Block27648.hc1322613, hpExp := Block27648.hpExp322613, ht := by decide },
  { original := ⟨27836, by norm_num⟩, p := 322631, hp := Block27648.hp322631, r := 139036, t := 203719, hrt := by decide, hc1 := Block27648.hc1322631, hpExp := Block27648.hpExp322631, ht := by decide },
  { original := ⟨27837, by norm_num⟩, p := 322633, hp := Block27648.hp322633, r := 224622, t := 222345, hrt := by decide, hc1 := Block27648.hc1322633, hpExp := Block27648.hpExp322633, ht := by decide },
  { original := ⟨27838, by norm_num⟩, p := 322669, hp := Block27648.hp322669, r := 155605, t := 113512, hrt := by decide, hc1 := Block27648.hc1322669, hpExp := Block27648.hpExp322669, ht := by decide },
  { original := ⟨27839, by norm_num⟩, p := 322709, hp := Block27648.hp322709, r := 97945, t := 278646, hrt := by decide, hc1 := Block27648.hc1322709, hpExp := Block27648.hpExp322709, ht := by decide },
  { original := ⟨27840, by norm_num⟩, p := 322709, hp := Block27648.hp322709, r := 150120, t := 69919, hrt := by decide, hc1 := Block27648.hc1322709, hpExp := Block27648.hpExp322709, ht := by decide },
  { original := ⟨27841, by norm_num⟩, p := 322709, hp := Block27648.hp322709, r := 169090, t := 296853, hrt := by decide, hc1 := Block27648.hc1322709, hpExp := Block27648.hpExp322709, ht := by decide },
  { original := ⟨27842, by norm_num⟩, p := 322727, hp := Block27648.hp322727, r := 238264, t := 68030, hrt := by decide, hc1 := Block27648.hc1322727, hpExp := Block27648.hpExp322727, ht := by decide },
  { original := ⟨27843, by norm_num⟩, p := 322747, hp := Block27648.hp322747, r := 106594, t := 208704, hrt := by decide, hc1 := Block27648.hc1322747, hpExp := Block27648.hpExp322747, ht := by decide },
  { original := ⟨27844, by norm_num⟩, p := 322757, hp := Block27648.hp322757, r := 52286, t := 225851, hrt := by decide, hc1 := Block27648.hc1322757, hpExp := Block27648.hpExp322757, ht := by decide },
  { original := ⟨27845, by norm_num⟩, p := 322769, hp := Block27648.hp322769, r := 47116, t := 268230, hrt := by decide, hc1 := Block27648.hc1322769, hpExp := Block27648.hpExp322769, ht := by decide },
  { original := ⟨27846, by norm_num⟩, p := 322781, hp := Block27648.hp322781, r := 302230, t := 98297, hrt := by decide, hc1 := Block27648.hc1322781, hpExp := Block27648.hpExp322781, ht := by decide },
  { original := ⟨27847, by norm_num⟩, p := 322783, hp := Block27648.hp322783, r := 138556, t := 310471, hrt := by decide, hc1 := Block27648.hc1322783, hpExp := Block27648.hpExp322783, ht := by decide },
  { original := ⟨27848, by norm_num⟩, p := 322783, hp := Block27648.hp322783, r := 300252, t := 79867, hrt := by decide, hc1 := Block27648.hc1322783, hpExp := Block27648.hpExp322783, ht := by decide },
  { original := ⟨27849, by norm_num⟩, p := 322783, hp := Block27648.hp322783, r := 300770, t := 255228, hrt := by decide, hc1 := Block27648.hc1322783, hpExp := Block27648.hpExp322783, ht := by decide },
  { original := ⟨27850, by norm_num⟩, p := 322807, hp := Block27648.hp322807, r := 251844, t := 19331, hrt := by decide, hc1 := Block27648.hc1322807, hpExp := Block27648.hpExp322807, ht := by decide },
  { original := ⟨27851, by norm_num⟩, p := 322849, hp := Block27648.hp322849, r := 221007, t := 50703, hrt := by decide, hc1 := Block27648.hc1322849, hpExp := Block27648.hpExp322849, ht := by decide },
  { original := ⟨27852, by norm_num⟩, p := 322859, hp := Block27648.hp322859, r := 47649, t := 13262, hrt := by decide, hc1 := Block27648.hc1322859, hpExp := Block27648.hpExp322859, ht := by decide },
  { original := ⟨27853, by norm_num⟩, p := 322859, hp := Block27648.hp322859, r := 125251, t := 185059, hrt := by decide, hc1 := Block27648.hc1322859, hpExp := Block27648.hpExp322859, ht := by decide },
  { original := ⟨27854, by norm_num⟩, p := 322859, hp := Block27648.hp322859, r := 262935, t := 124538, hrt := by decide, hc1 := Block27648.hc1322859, hpExp := Block27648.hpExp322859, ht := by decide },
  { original := ⟨27855, by norm_num⟩, p := 322921, hp := Block27648.hp322921, r := 236541, t := 174280, hrt := by decide, hc1 := Block27648.hc1322921, hpExp := Block27648.hpExp322921, ht := by decide },
  { original := ⟨27856, by norm_num⟩, p := 322939, hp := Block27648.hp322939, r := 15716, t := 11884, hrt := by decide, hc1 := Block27648.hc1322939, hpExp := Block27648.hpExp322939, ht := by decide },
  { original := ⟨27857, by norm_num⟩, p := 322951, hp := Block27648.hp322951, r := 184260, t := 56847, hrt := by decide, hc1 := Block27648.hc1322951, hpExp := Block27648.hpExp322951, ht := by decide },
  { original := ⟨27858, by norm_num⟩, p := 322969, hp := Block27648.hp322969, r := 106249, t := 115670, hrt := by decide, hc1 := Block27648.hc1322969, hpExp := Block27648.hpExp322969, ht := by decide },
  { original := ⟨27859, by norm_num⟩, p := 322997, hp := Block27648.hp322997, r := 26850, t := 18826, hrt := by decide, hc1 := Block27648.hc1322997, hpExp := Block27648.hpExp322997, ht := by decide },
  { original := ⟨27860, by norm_num⟩, p := 322997, hp := Block27648.hp322997, r := 96270, t := 206057, hrt := by decide, hc1 := Block27648.hc1322997, hpExp := Block27648.hpExp322997, ht := by decide },
  { original := ⟨27861, by norm_num⟩, p := 322997, hp := Block27648.hp322997, r := 121944, t := 98114, hrt := by decide, hc1 := Block27648.hc1322997, hpExp := Block27648.hpExp322997, ht := by decide },
  { original := ⟨27862, by norm_num⟩, p := 323003, hp := Block27648.hp323003, r := 141244, t := 158756, hrt := by decide, hc1 := Block27648.hc1323003, hpExp := Block27648.hpExp323003, ht := by decide },
  { original := ⟨27863, by norm_num⟩, p := 323009, hp := Block27648.hp323009, r := 216561, t := 111710, hrt := by decide, hc1 := Block27648.hc1323009, hpExp := Block27648.hpExp323009, ht := by decide },
  { original := ⟨27864, by norm_num⟩, p := 323027, hp := Block27648.hp323027, r := 89201, t := 163960, hrt := by decide, hc1 := Block27648.hc1323027, hpExp := Block27648.hpExp323027, ht := by decide },
  { original := ⟨27865, by norm_num⟩, p := 323053, hp := Block27648.hp323053, r := 158630, t := 293522, hrt := by decide, hc1 := Block27648.hc1323053, hpExp := Block27648.hpExp323053, ht := by decide },
  { original := ⟨27866, by norm_num⟩, p := 323083, hp := Block27648.hp323083, r := 48519, t := 283619, hrt := by decide, hc1 := Block27648.hc1323083, hpExp := Block27648.hpExp323083, ht := by decide },
  { original := ⟨27867, by norm_num⟩, p := 323083, hp := Block27648.hp323083, r := 81647, t := 29241, hrt := by decide, hc1 := Block27648.hc1323083, hpExp := Block27648.hpExp323083, ht := by decide },
  { original := ⟨27868, by norm_num⟩, p := 323083, hp := Block27648.hp323083, r := 230588, t := 10223, hrt := by decide, hc1 := Block27648.hc1323083, hpExp := Block27648.hpExp323083, ht := by decide },
  { original := ⟨27869, by norm_num⟩, p := 323087, hp := Block27648.hp323087, r := 309260, t := 134665, hrt := by decide, hc1 := Block27648.hc1323087, hpExp := Block27648.hpExp323087, ht := by decide },
  { original := ⟨27870, by norm_num⟩, p := 323093, hp := Block27648.hp323093, r := 165793, t := 271875, hrt := by decide, hc1 := Block27648.hc1323093, hpExp := Block27648.hpExp323093, ht := by decide },
  { original := ⟨27871, by norm_num⟩, p := 323131, hp := Block27648.hp323131, r := 28656, t := 112891, hrt := by decide, hc1 := Block27648.hc1323131, hpExp := Block27648.hpExp323131, ht := by decide },
  { original := ⟨27872, by norm_num⟩, p := 323149, hp := Block27648.hp323149, r := 17383, t := 179521, hrt := by decide, hc1 := Block27648.hc1323149, hpExp := Block27648.hpExp323149, ht := by decide },
  { original := ⟨27873, by norm_num⟩, p := 323149, hp := Block27648.hp323149, r := 178970, t := 287996, hrt := by decide, hc1 := Block27648.hc1323149, hpExp := Block27648.hpExp323149, ht := by decide },
  { original := ⟨27874, by norm_num⟩, p := 323149, hp := Block27648.hp323149, r := 211317, t := 178781, hrt := by decide, hc1 := Block27648.hc1323149, hpExp := Block27648.hpExp323149, ht := by decide },
  { original := ⟨27875, by norm_num⟩, p := 323201, hp := Block27648.hp323201, r := 267552, t := 281936, hrt := by decide, hc1 := Block27648.hc1323201, hpExp := Block27648.hpExp323201, ht := by decide },
  { original := ⟨27876, by norm_num⟩, p := 323207, hp := Block27648.hp323207, r := 215839, t := 216004, hrt := by decide, hc1 := Block27648.hc1323207, hpExp := Block27648.hpExp323207, ht := by decide },
  { original := ⟨27877, by norm_num⟩, p := 323243, hp := Block27648.hp323243, r := 50560, t := 34726, hrt := by decide, hc1 := Block27648.hc1323243, hpExp := Block27648.hpExp323243, ht := by decide },
  { original := ⟨27878, by norm_num⟩, p := 323273, hp := Block27648.hp323273, r := 3270, t := 147142, hrt := by decide, hc1 := Block27648.hc1323273, hpExp := Block27648.hpExp323273, ht := by decide },
  { original := ⟨27879, by norm_num⟩, p := 323273, hp := Block27648.hp323273, r := 108587, t := 132139, hrt := by decide, hc1 := Block27648.hc1323273, hpExp := Block27648.hpExp323273, ht := by decide },
  { original := ⟨27880, by norm_num⟩, p := 323273, hp := Block27648.hp323273, r := 114078, t := 43992, hrt := by decide, hc1 := Block27648.hc1323273, hpExp := Block27648.hpExp323273, ht := by decide },
  { original := ⟨27881, by norm_num⟩, p := 323333, hp := Block27648.hp323333, r := 284958, t := 154944, hrt := by decide, hc1 := Block27648.hc1323333, hpExp := Block27648.hpExp323333, ht := by decide },
  { original := ⟨27882, by norm_num⟩, p := 323339, hp := Block27648.hp323339, r := 275297, t := 188544, hrt := by decide, hc1 := Block27648.hc1323339, hpExp := Block27648.hpExp323339, ht := by decide },
  { original := ⟨27883, by norm_num⟩, p := 323369, hp := Block27648.hp323369, r := 103431, t := 30541, hrt := by decide, hc1 := Block27648.hc1323369, hpExp := Block27648.hpExp323369, ht := by decide },
  { original := ⟨27884, by norm_num⟩, p := 323371, hp := Block27648.hp323371, r := 52492, t := 177827, hrt := by decide, hc1 := Block27648.hc1323371, hpExp := Block27648.hpExp323371, ht := by decide },
  { original := ⟨27885, by norm_num⟩, p := 323371, hp := Block27648.hp323371, r := 58404, t := 222697, hrt := by decide, hc1 := Block27648.hc1323371, hpExp := Block27648.hpExp323371, ht := by decide },
  { original := ⟨27886, by norm_num⟩, p := 323371, hp := Block27648.hp323371, r := 200869, t := 246218, hrt := by decide, hc1 := Block27648.hc1323371, hpExp := Block27648.hpExp323371, ht := by decide },
  { original := ⟨27887, by norm_num⟩, p := 323377, hp := Block27648.hp323377, r := 11286, t := 181712, hrt := by decide, hc1 := Block27648.hc1323377, hpExp := Block27648.hpExp323377, ht := by decide },
  { original := ⟨27888, by norm_num⟩, p := 323377, hp := Block27648.hp323377, r := 150375, t := 142794, hrt := by decide, hc1 := Block27648.hc1323377, hpExp := Block27648.hpExp323377, ht := by decide },
  { original := ⟨27889, by norm_num⟩, p := 323377, hp := Block27648.hp323377, r := 263449, t := 322248, hrt := by decide, hc1 := Block27648.hc1323377, hpExp := Block27648.hpExp323377, ht := by decide },
  { original := ⟨27890, by norm_num⟩, p := 323381, hp := Block27648.hp323381, r := 44139, t := 237038, hrt := by decide, hc1 := Block27648.hc1323381, hpExp := Block27648.hpExp323381, ht := by decide },
  { original := ⟨27891, by norm_num⟩, p := 323383, hp := Block27648.hp323383, r := 319362, t := 215402, hrt := by decide, hc1 := Block27648.hc1323383, hpExp := Block27648.hpExp323383, ht := by decide },
  { original := ⟨27892, by norm_num⟩, p := 323413, hp := Block27648.hp323413, r := 224403, t := 95565, hrt := by decide, hc1 := Block27648.hc1323413, hpExp := Block27648.hpExp323413, ht := by decide },
  { original := ⟨27893, by norm_num⟩, p := 323419, hp := Block27648.hp323419, r := 240891, t := 316205, hrt := by decide, hc1 := Block27648.hc1323419, hpExp := Block27648.hpExp323419, ht := by decide },
  { original := ⟨27894, by norm_num⟩, p := 323441, hp := Block27648.hp323441, r := 322472, t := 93499, hrt := by decide, hc1 := Block27648.hc1323441, hpExp := Block27648.hpExp323441, ht := by decide },
  { original := ⟨27895, by norm_num⟩, p := 323467, hp := Block27648.hp323467, r := 93031, t := 316010, hrt := by decide, hc1 := Block27648.hc1323467, hpExp := Block27648.hpExp323467, ht := by decide },
  { original := ⟨27896, by norm_num⟩, p := 323473, hp := Block27648.hp323473, r := 18514, t := 46984, hrt := by decide, hc1 := Block27648.hc1323473, hpExp := Block27648.hpExp323473, ht := by decide },
  { original := ⟨27897, by norm_num⟩, p := 323473, hp := Block27648.hp323473, r := 30598, t := 114462, hrt := by decide, hc1 := Block27648.hc1323473, hpExp := Block27648.hpExp323473, ht := by decide },
  { original := ⟨27898, by norm_num⟩, p := 323473, hp := Block27648.hp323473, r := 225315, t := 162027, hrt := by decide, hc1 := Block27648.hc1323473, hpExp := Block27648.hpExp323473, ht := by decide },
  { original := ⟨27899, by norm_num⟩, p := 323507, hp := Block27648.hp323507, r := 70907, t := 121700, hrt := by decide, hc1 := Block27648.hc1323507, hpExp := Block27648.hpExp323507, ht := by decide },
  { original := ⟨27900, by norm_num⟩, p := 323537, hp := Block27648.hp323537, r := 172847, t := 184849, hrt := by decide, hc1 := Block27648.hc1323537, hpExp := Block27648.hpExp323537, ht := by decide },
  { original := ⟨27901, by norm_num⟩, p := 323549, hp := Block27648.hp323549, r := 53359, t := 173869, hrt := by decide, hc1 := Block27648.hc1323549, hpExp := Block27648.hpExp323549, ht := by decide },
  { original := ⟨27902, by norm_num⟩, p := 323581, hp := Block27648.hp323581, r := 139366, t := 54637, hrt := by decide, hc1 := Block27648.hc1323581, hpExp := Block27648.hpExp323581, ht := by decide },
  { original := ⟨27903, by norm_num⟩, p := 323591, hp := Block27648.hp323591, r := 309510, t := 229486, hrt := by decide, hc1 := Block27648.hc1323591, hpExp := Block27648.hpExp323591, ht := by decide },
  { original := ⟨27904, by norm_num⟩, p := 323641, hp := Block27648.hp323641, r := 22022, t := 266558, hrt := by decide, hc1 := Block27648.hc1323641, hpExp := Block27648.hpExp323641, ht := by decide },
  { original := ⟨27905, by norm_num⟩, p := 323651, hp := Block27648.hp323651, r := 26735, t := 6143, hrt := by decide, hc1 := Block27648.hc1323651, hpExp := Block27648.hpExp323651, ht := by decide },
  { original := ⟨27906, by norm_num⟩, p := 323651, hp := Block27648.hp323651, r := 233052, t := 40908, hrt := by decide, hc1 := Block27648.hc1323651, hpExp := Block27648.hpExp323651, ht := by decide },
  { original := ⟨27907, by norm_num⟩, p := 323651, hp := Block27648.hp323651, r := 296004, t := 276600, hrt := by decide, hc1 := Block27648.hc1323651, hpExp := Block27648.hpExp323651, ht := by decide },
  { original := ⟨27908, by norm_num⟩, p := 323707, hp := Block27648.hp323707, r := 1734, t := 156237, hrt := by decide, hc1 := Block27648.hc1323707, hpExp := Block27648.hpExp323707, ht := by decide },
  { original := ⟨27909, by norm_num⟩, p := 323711, hp := Block27648.hp323711, r := 17556, t := 18649, hrt := by decide, hc1 := Block27648.hc1323711, hpExp := Block27648.hpExp323711, ht := by decide },
  { original := ⟨27910, by norm_num⟩, p := 323717, hp := Block27648.hp323717, r := 8612, t := 196753, hrt := by decide, hc1 := Block27648.hc1323717, hpExp := Block27648.hpExp323717, ht := by decide },
  { original := ⟨27911, by norm_num⟩, p := 323717, hp := Block27648.hp323717, r := 23179, t := 179832, hrt := by decide, hc1 := Block27648.hc1323717, hpExp := Block27648.hpExp323717, ht := by decide },
  { original := ⟨27912, by norm_num⟩, p := 323717, hp := Block27648.hp323717, r := 246062, t := 270849, hrt := by decide, hc1 := Block27648.hc1323717, hpExp := Block27648.hpExp323717, ht := by decide },
  { original := ⟨27913, by norm_num⟩, p := 323759, hp := Block27648.hp323759, r := 83082, t := 147790, hrt := by decide, hc1 := Block27648.hc1323759, hpExp := Block27648.hpExp323759, ht := by decide },
  { original := ⟨27914, by norm_num⟩, p := 323767, hp := Block27648.hp323767, r := 134159, t := 217157, hrt := by decide, hc1 := Block27648.hc1323767, hpExp := Block27648.hpExp323767, ht := by decide },
  { original := ⟨27915, by norm_num⟩, p := 323789, hp := Block27648.hp323789, r := 136552, t := 309872, hrt := by decide, hc1 := Block27648.hc1323789, hpExp := Block27648.hpExp323789, ht := by decide },
  { original := ⟨27916, by norm_num⟩, p := 323789, hp := Block27648.hp323789, r := 180353, t := 145509, hrt := by decide, hc1 := Block27648.hc1323789, hpExp := Block27648.hpExp323789, ht := by decide },
  { original := ⟨27917, by norm_num⟩, p := 323789, hp := Block27648.hp323789, r := 263411, t := 192197, hrt := by decide, hc1 := Block27648.hc1323789, hpExp := Block27648.hpExp323789, ht := by decide },
  { original := ⟨27918, by norm_num⟩, p := 323797, hp := Block27648.hp323797, r := 82785, t := 61796, hrt := by decide, hc1 := Block27648.hc1323797, hpExp := Block27648.hpExp323797, ht := by decide },
  { original := ⟨27919, by norm_num⟩, p := 323801, hp := Block27648.hp323801, r := 188065, t := 6216, hrt := by decide, hc1 := Block27648.hc1323801, hpExp := Block27648.hpExp323801, ht := by decide },
  { original := ⟨27920, by norm_num⟩, p := 323801, hp := Block27648.hp323801, r := 220678, t := 307227, hrt := by decide, hc1 := Block27648.hc1323801, hpExp := Block27648.hpExp323801, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime27648 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert27648 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert27648_original : CertSeq 27648 cert27648 := by intro i; fin_cases i <;> rfl

theorem cert27648_rawRoot (i : Fin 256) : rawEval (cert27648 i).p (cert27648 i).r = 0 := by
  exact cert_rawRoot (cert27648 i)

@[simp] theorem prime27648_absNorm (i : Fin 256) :
    (prime27648 i).asIdeal.absNorm = (cert27648 i).p := by
  simp [prime27648]

@[simp] theorem prime27648_inertiaDeg (i : Fin 256) :
    (prime27648 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime27648]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert27648_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert27648_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime27648_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime27648_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
