import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block22016
theorem hp249521 : Nat.Prime 249521 := by norm_num
theorem hc1249521 : (K28Cubic.c1 : ZMod 249521) ≠ 0 := by decide
theorem hpExp249521 : ¬ 249521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249533 : Nat.Prime 249533 := by norm_num
theorem hc1249533 : (K28Cubic.c1 : ZMod 249533) ≠ 0 := by decide
theorem hpExp249533 : ¬ 249533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249539 : Nat.Prime 249539 := by norm_num
theorem hc1249539 : (K28Cubic.c1 : ZMod 249539) ≠ 0 := by decide
theorem hpExp249539 : ¬ 249539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249583 : Nat.Prime 249583 := by norm_num
theorem hc1249583 : (K28Cubic.c1 : ZMod 249583) ≠ 0 := by decide
theorem hpExp249583 : ¬ 249583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249589 : Nat.Prime 249589 := by norm_num
theorem hc1249589 : (K28Cubic.c1 : ZMod 249589) ≠ 0 := by decide
theorem hpExp249589 : ¬ 249589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249593 : Nat.Prime 249593 := by norm_num
theorem hc1249593 : (K28Cubic.c1 : ZMod 249593) ≠ 0 := by decide
theorem hpExp249593 : ¬ 249593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249607 : Nat.Prime 249607 := by norm_num
theorem hc1249607 : (K28Cubic.c1 : ZMod 249607) ≠ 0 := by decide
theorem hpExp249607 : ¬ 249607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249647 : Nat.Prime 249647 := by norm_num
theorem hc1249647 : (K28Cubic.c1 : ZMod 249647) ≠ 0 := by decide
theorem hpExp249647 : ¬ 249647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249677 : Nat.Prime 249677 := by norm_num
theorem hc1249677 : (K28Cubic.c1 : ZMod 249677) ≠ 0 := by decide
theorem hpExp249677 : ¬ 249677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249703 : Nat.Prime 249703 := by norm_num
theorem hc1249703 : (K28Cubic.c1 : ZMod 249703) ≠ 0 := by decide
theorem hpExp249703 : ¬ 249703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249721 : Nat.Prime 249721 := by norm_num
theorem hc1249721 : (K28Cubic.c1 : ZMod 249721) ≠ 0 := by decide
theorem hpExp249721 : ¬ 249721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249727 : Nat.Prime 249727 := by norm_num
theorem hc1249727 : (K28Cubic.c1 : ZMod 249727) ≠ 0 := by decide
theorem hpExp249727 : ¬ 249727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249737 : Nat.Prime 249737 := by norm_num
theorem hc1249737 : (K28Cubic.c1 : ZMod 249737) ≠ 0 := by decide
theorem hpExp249737 : ¬ 249737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249779 : Nat.Prime 249779 := by norm_num
theorem hc1249779 : (K28Cubic.c1 : ZMod 249779) ≠ 0 := by decide
theorem hpExp249779 : ¬ 249779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249797 : Nat.Prime 249797 := by norm_num
theorem hc1249797 : (K28Cubic.c1 : ZMod 249797) ≠ 0 := by decide
theorem hpExp249797 : ¬ 249797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249811 : Nat.Prime 249811 := by norm_num
theorem hc1249811 : (K28Cubic.c1 : ZMod 249811) ≠ 0 := by decide
theorem hpExp249811 : ¬ 249811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249827 : Nat.Prime 249827 := by norm_num
theorem hc1249827 : (K28Cubic.c1 : ZMod 249827) ≠ 0 := by decide
theorem hpExp249827 : ¬ 249827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249853 : Nat.Prime 249853 := by norm_num
theorem hc1249853 : (K28Cubic.c1 : ZMod 249853) ≠ 0 := by decide
theorem hpExp249853 : ¬ 249853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249863 : Nat.Prime 249863 := by norm_num
theorem hc1249863 : (K28Cubic.c1 : ZMod 249863) ≠ 0 := by decide
theorem hpExp249863 : ¬ 249863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249881 : Nat.Prime 249881 := by norm_num
theorem hc1249881 : (K28Cubic.c1 : ZMod 249881) ≠ 0 := by decide
theorem hpExp249881 : ¬ 249881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249911 : Nat.Prime 249911 := by norm_num
theorem hc1249911 : (K28Cubic.c1 : ZMod 249911) ≠ 0 := by decide
theorem hpExp249911 : ¬ 249911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249923 : Nat.Prime 249923 := by norm_num
theorem hc1249923 : (K28Cubic.c1 : ZMod 249923) ≠ 0 := by decide
theorem hpExp249923 : ¬ 249923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249943 : Nat.Prime 249943 := by norm_num
theorem hc1249943 : (K28Cubic.c1 : ZMod 249943) ≠ 0 := by decide
theorem hpExp249943 : ¬ 249943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249947 : Nat.Prime 249947 := by norm_num
theorem hc1249947 : (K28Cubic.c1 : ZMod 249947) ≠ 0 := by decide
theorem hpExp249947 : ¬ 249947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249967 : Nat.Prime 249967 := by norm_num
theorem hc1249967 : (K28Cubic.c1 : ZMod 249967) ≠ 0 := by decide
theorem hpExp249967 : ¬ 249967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249971 : Nat.Prime 249971 := by norm_num
theorem hc1249971 : (K28Cubic.c1 : ZMod 249971) ≠ 0 := by decide
theorem hpExp249971 : ¬ 249971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp249973 : Nat.Prime 249973 := by norm_num
theorem hc1249973 : (K28Cubic.c1 : ZMod 249973) ≠ 0 := by decide
theorem hpExp249973 : ¬ 249973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 249973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250013 : Nat.Prime 250013 := by norm_num
theorem hc1250013 : (K28Cubic.c1 : ZMod 250013) ≠ 0 := by decide
theorem hpExp250013 : ¬ 250013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250027 : Nat.Prime 250027 := by norm_num
theorem hc1250027 : (K28Cubic.c1 : ZMod 250027) ≠ 0 := by decide
theorem hpExp250027 : ¬ 250027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250031 : Nat.Prime 250031 := by norm_num
theorem hc1250031 : (K28Cubic.c1 : ZMod 250031) ≠ 0 := by decide
theorem hpExp250031 : ¬ 250031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250037 : Nat.Prime 250037 := by norm_num
theorem hc1250037 : (K28Cubic.c1 : ZMod 250037) ≠ 0 := by decide
theorem hpExp250037 : ¬ 250037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250049 : Nat.Prime 250049 := by norm_num
theorem hc1250049 : (K28Cubic.c1 : ZMod 250049) ≠ 0 := by decide
theorem hpExp250049 : ¬ 250049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250051 : Nat.Prime 250051 := by norm_num
theorem hc1250051 : (K28Cubic.c1 : ZMod 250051) ≠ 0 := by decide
theorem hpExp250051 : ¬ 250051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250057 : Nat.Prime 250057 := by norm_num
theorem hc1250057 : (K28Cubic.c1 : ZMod 250057) ≠ 0 := by decide
theorem hpExp250057 : ¬ 250057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250073 : Nat.Prime 250073 := by norm_num
theorem hc1250073 : (K28Cubic.c1 : ZMod 250073) ≠ 0 := by decide
theorem hpExp250073 : ¬ 250073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250091 : Nat.Prime 250091 := by norm_num
theorem hc1250091 : (K28Cubic.c1 : ZMod 250091) ≠ 0 := by decide
theorem hpExp250091 : ¬ 250091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250123 : Nat.Prime 250123 := by norm_num
theorem hc1250123 : (K28Cubic.c1 : ZMod 250123) ≠ 0 := by decide
theorem hpExp250123 : ¬ 250123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250153 : Nat.Prime 250153 := by norm_num
theorem hc1250153 : (K28Cubic.c1 : ZMod 250153) ≠ 0 := by decide
theorem hpExp250153 : ¬ 250153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250169 : Nat.Prime 250169 := by norm_num
theorem hc1250169 : (K28Cubic.c1 : ZMod 250169) ≠ 0 := by decide
theorem hpExp250169 : ¬ 250169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250199 : Nat.Prime 250199 := by norm_num
theorem hc1250199 : (K28Cubic.c1 : ZMod 250199) ≠ 0 := by decide
theorem hpExp250199 : ¬ 250199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250279 : Nat.Prime 250279 := by norm_num
theorem hc1250279 : (K28Cubic.c1 : ZMod 250279) ≠ 0 := by decide
theorem hpExp250279 : ¬ 250279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250301 : Nat.Prime 250301 := by norm_num
theorem hc1250301 : (K28Cubic.c1 : ZMod 250301) ≠ 0 := by decide
theorem hpExp250301 : ¬ 250301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250403 : Nat.Prime 250403 := by norm_num
theorem hc1250403 : (K28Cubic.c1 : ZMod 250403) ≠ 0 := by decide
theorem hpExp250403 : ¬ 250403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250423 : Nat.Prime 250423 := by norm_num
theorem hc1250423 : (K28Cubic.c1 : ZMod 250423) ≠ 0 := by decide
theorem hpExp250423 : ¬ 250423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250433 : Nat.Prime 250433 := by norm_num
theorem hc1250433 : (K28Cubic.c1 : ZMod 250433) ≠ 0 := by decide
theorem hpExp250433 : ¬ 250433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250441 : Nat.Prime 250441 := by norm_num
theorem hc1250441 : (K28Cubic.c1 : ZMod 250441) ≠ 0 := by decide
theorem hpExp250441 : ¬ 250441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250499 : Nat.Prime 250499 := by norm_num
theorem hc1250499 : (K28Cubic.c1 : ZMod 250499) ≠ 0 := by decide
theorem hpExp250499 : ¬ 250499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250543 : Nat.Prime 250543 := by norm_num
theorem hc1250543 : (K28Cubic.c1 : ZMod 250543) ≠ 0 := by decide
theorem hpExp250543 : ¬ 250543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250619 : Nat.Prime 250619 := by norm_num
theorem hc1250619 : (K28Cubic.c1 : ZMod 250619) ≠ 0 := by decide
theorem hpExp250619 : ¬ 250619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250643 : Nat.Prime 250643 := by norm_num
theorem hc1250643 : (K28Cubic.c1 : ZMod 250643) ≠ 0 := by decide
theorem hpExp250643 : ¬ 250643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250673 : Nat.Prime 250673 := by norm_num
theorem hc1250673 : (K28Cubic.c1 : ZMod 250673) ≠ 0 := by decide
theorem hpExp250673 : ¬ 250673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250693 : Nat.Prime 250693 := by norm_num
theorem hc1250693 : (K28Cubic.c1 : ZMod 250693) ≠ 0 := by decide
theorem hpExp250693 : ¬ 250693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250703 : Nat.Prime 250703 := by norm_num
theorem hc1250703 : (K28Cubic.c1 : ZMod 250703) ≠ 0 := by decide
theorem hpExp250703 : ¬ 250703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250709 : Nat.Prime 250709 := by norm_num
theorem hc1250709 : (K28Cubic.c1 : ZMod 250709) ≠ 0 := by decide
theorem hpExp250709 : ¬ 250709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250721 : Nat.Prime 250721 := by norm_num
theorem hc1250721 : (K28Cubic.c1 : ZMod 250721) ≠ 0 := by decide
theorem hpExp250721 : ¬ 250721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250727 : Nat.Prime 250727 := by norm_num
theorem hc1250727 : (K28Cubic.c1 : ZMod 250727) ≠ 0 := by decide
theorem hpExp250727 : ¬ 250727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250741 : Nat.Prime 250741 := by norm_num
theorem hc1250741 : (K28Cubic.c1 : ZMod 250741) ≠ 0 := by decide
theorem hpExp250741 : ¬ 250741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250753 : Nat.Prime 250753 := by norm_num
theorem hc1250753 : (K28Cubic.c1 : ZMod 250753) ≠ 0 := by decide
theorem hpExp250753 : ¬ 250753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250787 : Nat.Prime 250787 := by norm_num
theorem hc1250787 : (K28Cubic.c1 : ZMod 250787) ≠ 0 := by decide
theorem hpExp250787 : ¬ 250787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250799 : Nat.Prime 250799 := by norm_num
theorem hc1250799 : (K28Cubic.c1 : ZMod 250799) ≠ 0 := by decide
theorem hpExp250799 : ¬ 250799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250807 : Nat.Prime 250807 := by norm_num
theorem hc1250807 : (K28Cubic.c1 : ZMod 250807) ≠ 0 := by decide
theorem hpExp250807 : ¬ 250807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250813 : Nat.Prime 250813 := by norm_num
theorem hc1250813 : (K28Cubic.c1 : ZMod 250813) ≠ 0 := by decide
theorem hpExp250813 : ¬ 250813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250829 : Nat.Prime 250829 := by norm_num
theorem hc1250829 : (K28Cubic.c1 : ZMod 250829) ≠ 0 := by decide
theorem hpExp250829 : ¬ 250829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250837 : Nat.Prime 250837 := by norm_num
theorem hc1250837 : (K28Cubic.c1 : ZMod 250837) ≠ 0 := by decide
theorem hpExp250837 : ¬ 250837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250841 : Nat.Prime 250841 := by norm_num
theorem hc1250841 : (K28Cubic.c1 : ZMod 250841) ≠ 0 := by decide
theorem hpExp250841 : ¬ 250841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250871 : Nat.Prime 250871 := by norm_num
theorem hc1250871 : (K28Cubic.c1 : ZMod 250871) ≠ 0 := by decide
theorem hpExp250871 : ¬ 250871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250889 : Nat.Prime 250889 := by norm_num
theorem hc1250889 : (K28Cubic.c1 : ZMod 250889) ≠ 0 := by decide
theorem hpExp250889 : ¬ 250889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250919 : Nat.Prime 250919 := by norm_num
theorem hc1250919 : (K28Cubic.c1 : ZMod 250919) ≠ 0 := by decide
theorem hpExp250919 : ¬ 250919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250949 : Nat.Prime 250949 := by norm_num
theorem hc1250949 : (K28Cubic.c1 : ZMod 250949) ≠ 0 := by decide
theorem hpExp250949 : ¬ 250949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250963 : Nat.Prime 250963 := by norm_num
theorem hc1250963 : (K28Cubic.c1 : ZMod 250963) ≠ 0 := by decide
theorem hpExp250963 : ¬ 250963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250967 : Nat.Prime 250967 := by norm_num
theorem hc1250967 : (K28Cubic.c1 : ZMod 250967) ≠ 0 := by decide
theorem hpExp250967 : ¬ 250967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp250969 : Nat.Prime 250969 := by norm_num
theorem hc1250969 : (K28Cubic.c1 : ZMod 250969) ≠ 0 := by decide
theorem hpExp250969 : ¬ 250969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 250969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251051 : Nat.Prime 251051 := by norm_num
theorem hc1251051 : (K28Cubic.c1 : ZMod 251051) ≠ 0 := by decide
theorem hpExp251051 : ¬ 251051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251057 : Nat.Prime 251057 := by norm_num
theorem hc1251057 : (K28Cubic.c1 : ZMod 251057) ≠ 0 := by decide
theorem hpExp251057 : ¬ 251057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251059 : Nat.Prime 251059 := by norm_num
theorem hc1251059 : (K28Cubic.c1 : ZMod 251059) ≠ 0 := by decide
theorem hpExp251059 : ¬ 251059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251063 : Nat.Prime 251063 := by norm_num
theorem hc1251063 : (K28Cubic.c1 : ZMod 251063) ≠ 0 := by decide
theorem hpExp251063 : ¬ 251063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251071 : Nat.Prime 251071 := by norm_num
theorem hc1251071 : (K28Cubic.c1 : ZMod 251071) ≠ 0 := by decide
theorem hpExp251071 : ¬ 251071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251081 : Nat.Prime 251081 := by norm_num
theorem hc1251081 : (K28Cubic.c1 : ZMod 251081) ≠ 0 := by decide
theorem hpExp251081 : ¬ 251081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251099 : Nat.Prime 251099 := by norm_num
theorem hc1251099 : (K28Cubic.c1 : ZMod 251099) ≠ 0 := by decide
theorem hpExp251099 : ¬ 251099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251117 : Nat.Prime 251117 := by norm_num
theorem hc1251117 : (K28Cubic.c1 : ZMod 251117) ≠ 0 := by decide
theorem hpExp251117 : ¬ 251117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251143 : Nat.Prime 251143 := by norm_num
theorem hc1251143 : (K28Cubic.c1 : ZMod 251143) ≠ 0 := by decide
theorem hpExp251143 : ¬ 251143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251159 : Nat.Prime 251159 := by norm_num
theorem hc1251159 : (K28Cubic.c1 : ZMod 251159) ≠ 0 := by decide
theorem hpExp251159 : ¬ 251159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251171 : Nat.Prime 251171 := by norm_num
theorem hc1251171 : (K28Cubic.c1 : ZMod 251171) ≠ 0 := by decide
theorem hpExp251171 : ¬ 251171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251177 : Nat.Prime 251177 := by norm_num
theorem hc1251177 : (K28Cubic.c1 : ZMod 251177) ≠ 0 := by decide
theorem hpExp251177 : ¬ 251177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251179 : Nat.Prime 251179 := by norm_num
theorem hc1251179 : (K28Cubic.c1 : ZMod 251179) ≠ 0 := by decide
theorem hpExp251179 : ¬ 251179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251191 : Nat.Prime 251191 := by norm_num
theorem hc1251191 : (K28Cubic.c1 : ZMod 251191) ≠ 0 := by decide
theorem hpExp251191 : ¬ 251191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251197 : Nat.Prime 251197 := by norm_num
theorem hc1251197 : (K28Cubic.c1 : ZMod 251197) ≠ 0 := by decide
theorem hpExp251197 : ¬ 251197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251201 : Nat.Prime 251201 := by norm_num
theorem hc1251201 : (K28Cubic.c1 : ZMod 251201) ≠ 0 := by decide
theorem hpExp251201 : ¬ 251201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251203 : Nat.Prime 251203 := by norm_num
theorem hc1251203 : (K28Cubic.c1 : ZMod 251203) ≠ 0 := by decide
theorem hpExp251203 : ¬ 251203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251219 : Nat.Prime 251219 := by norm_num
theorem hc1251219 : (K28Cubic.c1 : ZMod 251219) ≠ 0 := by decide
theorem hpExp251219 : ¬ 251219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251221 : Nat.Prime 251221 := by norm_num
theorem hc1251221 : (K28Cubic.c1 : ZMod 251221) ≠ 0 := by decide
theorem hpExp251221 : ¬ 251221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251231 : Nat.Prime 251231 := by norm_num
theorem hc1251231 : (K28Cubic.c1 : ZMod 251231) ≠ 0 := by decide
theorem hpExp251231 : ¬ 251231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251233 : Nat.Prime 251233 := by norm_num
theorem hc1251233 : (K28Cubic.c1 : ZMod 251233) ≠ 0 := by decide
theorem hpExp251233 : ¬ 251233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251261 : Nat.Prime 251261 := by norm_num
theorem hc1251261 : (K28Cubic.c1 : ZMod 251261) ≠ 0 := by decide
theorem hpExp251261 : ¬ 251261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251263 : Nat.Prime 251263 := by norm_num
theorem hc1251263 : (K28Cubic.c1 : ZMod 251263) ≠ 0 := by decide
theorem hpExp251263 : ¬ 251263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251297 : Nat.Prime 251297 := by norm_num
theorem hc1251297 : (K28Cubic.c1 : ZMod 251297) ≠ 0 := by decide
theorem hpExp251297 : ¬ 251297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251323 : Nat.Prime 251323 := by norm_num
theorem hc1251323 : (K28Cubic.c1 : ZMod 251323) ≠ 0 := by decide
theorem hpExp251323 : ¬ 251323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251347 : Nat.Prime 251347 := by norm_num
theorem hc1251347 : (K28Cubic.c1 : ZMod 251347) ≠ 0 := by decide
theorem hpExp251347 : ¬ 251347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251359 : Nat.Prime 251359 := by norm_num
theorem hc1251359 : (K28Cubic.c1 : ZMod 251359) ≠ 0 := by decide
theorem hpExp251359 : ¬ 251359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251429 : Nat.Prime 251429 := by norm_num
theorem hc1251429 : (K28Cubic.c1 : ZMod 251429) ≠ 0 := by decide
theorem hpExp251429 : ¬ 251429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251437 : Nat.Prime 251437 := by norm_num
theorem hc1251437 : (K28Cubic.c1 : ZMod 251437) ≠ 0 := by decide
theorem hpExp251437 : ¬ 251437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251443 : Nat.Prime 251443 := by norm_num
theorem hc1251443 : (K28Cubic.c1 : ZMod 251443) ≠ 0 := by decide
theorem hpExp251443 : ¬ 251443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251467 : Nat.Prime 251467 := by norm_num
theorem hc1251467 : (K28Cubic.c1 : ZMod 251467) ≠ 0 := by decide
theorem hpExp251467 : ¬ 251467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251473 : Nat.Prime 251473 := by norm_num
theorem hc1251473 : (K28Cubic.c1 : ZMod 251473) ≠ 0 := by decide
theorem hpExp251473 : ¬ 251473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251477 : Nat.Prime 251477 := by norm_num
theorem hc1251477 : (K28Cubic.c1 : ZMod 251477) ≠ 0 := by decide
theorem hpExp251477 : ¬ 251477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251483 : Nat.Prime 251483 := by norm_num
theorem hc1251483 : (K28Cubic.c1 : ZMod 251483) ≠ 0 := by decide
theorem hpExp251483 : ¬ 251483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251491 : Nat.Prime 251491 := by norm_num
theorem hc1251491 : (K28Cubic.c1 : ZMod 251491) ≠ 0 := by decide
theorem hpExp251491 : ¬ 251491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251527 : Nat.Prime 251527 := by norm_num
theorem hc1251527 : (K28Cubic.c1 : ZMod 251527) ≠ 0 := by decide
theorem hpExp251527 : ¬ 251527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251533 : Nat.Prime 251533 := by norm_num
theorem hc1251533 : (K28Cubic.c1 : ZMod 251533) ≠ 0 := by decide
theorem hpExp251533 : ¬ 251533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251539 : Nat.Prime 251539 := by norm_num
theorem hc1251539 : (K28Cubic.c1 : ZMod 251539) ≠ 0 := by decide
theorem hpExp251539 : ¬ 251539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251543 : Nat.Prime 251543 := by norm_num
theorem hc1251543 : (K28Cubic.c1 : ZMod 251543) ≠ 0 := by decide
theorem hpExp251543 : ¬ 251543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251561 : Nat.Prime 251561 := by norm_num
theorem hc1251561 : (K28Cubic.c1 : ZMod 251561) ≠ 0 := by decide
theorem hpExp251561 : ¬ 251561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251609 : Nat.Prime 251609 := by norm_num
theorem hc1251609 : (K28Cubic.c1 : ZMod 251609) ≠ 0 := by decide
theorem hpExp251609 : ¬ 251609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251621 : Nat.Prime 251621 := by norm_num
theorem hc1251621 : (K28Cubic.c1 : ZMod 251621) ≠ 0 := by decide
theorem hpExp251621 : ¬ 251621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251663 : Nat.Prime 251663 := by norm_num
theorem hc1251663 : (K28Cubic.c1 : ZMod 251663) ≠ 0 := by decide
theorem hpExp251663 : ¬ 251663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251677 : Nat.Prime 251677 := by norm_num
theorem hc1251677 : (K28Cubic.c1 : ZMod 251677) ≠ 0 := by decide
theorem hpExp251677 : ¬ 251677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251701 : Nat.Prime 251701 := by norm_num
theorem hc1251701 : (K28Cubic.c1 : ZMod 251701) ≠ 0 := by decide
theorem hpExp251701 : ¬ 251701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251737 : Nat.Prime 251737 := by norm_num
theorem hc1251737 : (K28Cubic.c1 : ZMod 251737) ≠ 0 := by decide
theorem hpExp251737 : ¬ 251737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251761 : Nat.Prime 251761 := by norm_num
theorem hc1251761 : (K28Cubic.c1 : ZMod 251761) ≠ 0 := by decide
theorem hpExp251761 : ¬ 251761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251791 : Nat.Prime 251791 := by norm_num
theorem hc1251791 : (K28Cubic.c1 : ZMod 251791) ≠ 0 := by decide
theorem hpExp251791 : ¬ 251791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251831 : Nat.Prime 251831 := by norm_num
theorem hc1251831 : (K28Cubic.c1 : ZMod 251831) ≠ 0 := by decide
theorem hpExp251831 : ¬ 251831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251833 : Nat.Prime 251833 := by norm_num
theorem hc1251833 : (K28Cubic.c1 : ZMod 251833) ≠ 0 := by decide
theorem hpExp251833 : ¬ 251833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251861 : Nat.Prime 251861 := by norm_num
theorem hc1251861 : (K28Cubic.c1 : ZMod 251861) ≠ 0 := by decide
theorem hpExp251861 : ¬ 251861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251887 : Nat.Prime 251887 := by norm_num
theorem hc1251887 : (K28Cubic.c1 : ZMod 251887) ≠ 0 := by decide
theorem hpExp251887 : ¬ 251887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251893 : Nat.Prime 251893 := by norm_num
theorem hc1251893 : (K28Cubic.c1 : ZMod 251893) ≠ 0 := by decide
theorem hpExp251893 : ¬ 251893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251903 : Nat.Prime 251903 := by norm_num
theorem hc1251903 : (K28Cubic.c1 : ZMod 251903) ≠ 0 := by decide
theorem hpExp251903 : ¬ 251903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251917 : Nat.Prime 251917 := by norm_num
theorem hc1251917 : (K28Cubic.c1 : ZMod 251917) ≠ 0 := by decide
theorem hpExp251917 : ¬ 251917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251939 : Nat.Prime 251939 := by norm_num
theorem hc1251939 : (K28Cubic.c1 : ZMod 251939) ≠ 0 := by decide
theorem hpExp251939 : ¬ 251939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251941 : Nat.Prime 251941 := by norm_num
theorem hc1251941 : (K28Cubic.c1 : ZMod 251941) ≠ 0 := by decide
theorem hpExp251941 : ¬ 251941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251969 : Nat.Prime 251969 := by norm_num
theorem hc1251969 : (K28Cubic.c1 : ZMod 251969) ≠ 0 := by decide
theorem hpExp251969 : ¬ 251969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251971 : Nat.Prime 251971 := by norm_num
theorem hc1251971 : (K28Cubic.c1 : ZMod 251971) ≠ 0 := by decide
theorem hpExp251971 : ¬ 251971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp251983 : Nat.Prime 251983 := by norm_num
theorem hc1251983 : (K28Cubic.c1 : ZMod 251983) ≠ 0 := by decide
theorem hpExp251983 : ¬ 251983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 251983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252013 : Nat.Prime 252013 := by norm_num
theorem hc1252013 : (K28Cubic.c1 : ZMod 252013) ≠ 0 := by decide
theorem hpExp252013 : ¬ 252013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252017 : Nat.Prime 252017 := by norm_num
theorem hc1252017 : (K28Cubic.c1 : ZMod 252017) ≠ 0 := by decide
theorem hpExp252017 : ¬ 252017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252029 : Nat.Prime 252029 := by norm_num
theorem hc1252029 : (K28Cubic.c1 : ZMod 252029) ≠ 0 := by decide
theorem hpExp252029 : ¬ 252029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252037 : Nat.Prime 252037 := by norm_num
theorem hc1252037 : (K28Cubic.c1 : ZMod 252037) ≠ 0 := by decide
theorem hpExp252037 : ¬ 252037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252079 : Nat.Prime 252079 := by norm_num
theorem hc1252079 : (K28Cubic.c1 : ZMod 252079) ≠ 0 := by decide
theorem hpExp252079 : ¬ 252079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252101 : Nat.Prime 252101 := by norm_num
theorem hc1252101 : (K28Cubic.c1 : ZMod 252101) ≠ 0 := by decide
theorem hpExp252101 : ¬ 252101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252139 : Nat.Prime 252139 := by norm_num
theorem hc1252139 : (K28Cubic.c1 : ZMod 252139) ≠ 0 := by decide
theorem hpExp252139 : ¬ 252139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252143 : Nat.Prime 252143 := by norm_num
theorem hc1252143 : (K28Cubic.c1 : ZMod 252143) ≠ 0 := by decide
theorem hpExp252143 : ¬ 252143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252151 : Nat.Prime 252151 := by norm_num
theorem hc1252151 : (K28Cubic.c1 : ZMod 252151) ≠ 0 := by decide
theorem hpExp252151 : ¬ 252151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252157 : Nat.Prime 252157 := by norm_num
theorem hc1252157 : (K28Cubic.c1 : ZMod 252157) ≠ 0 := by decide
theorem hpExp252157 : ¬ 252157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252181 : Nat.Prime 252181 := by norm_num
theorem hc1252181 : (K28Cubic.c1 : ZMod 252181) ≠ 0 := by decide
theorem hpExp252181 : ¬ 252181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252193 : Nat.Prime 252193 := by norm_num
theorem hc1252193 : (K28Cubic.c1 : ZMod 252193) ≠ 0 := by decide
theorem hpExp252193 : ¬ 252193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252233 : Nat.Prime 252233 := by norm_num
theorem hc1252233 : (K28Cubic.c1 : ZMod 252233) ≠ 0 := by decide
theorem hpExp252233 : ¬ 252233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252253 : Nat.Prime 252253 := by norm_num
theorem hc1252253 : (K28Cubic.c1 : ZMod 252253) ≠ 0 := by decide
theorem hpExp252253 : ¬ 252253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252293 : Nat.Prime 252293 := by norm_num
theorem hc1252293 : (K28Cubic.c1 : ZMod 252293) ≠ 0 := by decide
theorem hpExp252293 : ¬ 252293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252313 : Nat.Prime 252313 := by norm_num
theorem hc1252313 : (K28Cubic.c1 : ZMod 252313) ≠ 0 := by decide
theorem hpExp252313 : ¬ 252313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252323 : Nat.Prime 252323 := by norm_num
theorem hc1252323 : (K28Cubic.c1 : ZMod 252323) ≠ 0 := by decide
theorem hpExp252323 : ¬ 252323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252341 : Nat.Prime 252341 := by norm_num
theorem hc1252341 : (K28Cubic.c1 : ZMod 252341) ≠ 0 := by decide
theorem hpExp252341 : ¬ 252341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252359 : Nat.Prime 252359 := by norm_num
theorem hc1252359 : (K28Cubic.c1 : ZMod 252359) ≠ 0 := by decide
theorem hpExp252359 : ¬ 252359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252383 : Nat.Prime 252383 := by norm_num
theorem hc1252383 : (K28Cubic.c1 : ZMod 252383) ≠ 0 := by decide
theorem hpExp252383 : ¬ 252383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252391 : Nat.Prime 252391 := by norm_num
theorem hc1252391 : (K28Cubic.c1 : ZMod 252391) ≠ 0 := by decide
theorem hpExp252391 : ¬ 252391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252409 : Nat.Prime 252409 := by norm_num
theorem hc1252409 : (K28Cubic.c1 : ZMod 252409) ≠ 0 := by decide
theorem hpExp252409 : ¬ 252409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252419 : Nat.Prime 252419 := by norm_num
theorem hc1252419 : (K28Cubic.c1 : ZMod 252419) ≠ 0 := by decide
theorem hpExp252419 : ¬ 252419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252449 : Nat.Prime 252449 := by norm_num
theorem hc1252449 : (K28Cubic.c1 : ZMod 252449) ≠ 0 := by decide
theorem hpExp252449 : ¬ 252449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252457 : Nat.Prime 252457 := by norm_num
theorem hc1252457 : (K28Cubic.c1 : ZMod 252457) ≠ 0 := by decide
theorem hpExp252457 : ¬ 252457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252463 : Nat.Prime 252463 := by norm_num
theorem hc1252463 : (K28Cubic.c1 : ZMod 252463) ≠ 0 := by decide
theorem hpExp252463 : ¬ 252463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252481 : Nat.Prime 252481 := by norm_num
theorem hc1252481 : (K28Cubic.c1 : ZMod 252481) ≠ 0 := by decide
theorem hpExp252481 : ¬ 252481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252559 : Nat.Prime 252559 := by norm_num
theorem hc1252559 : (K28Cubic.c1 : ZMod 252559) ≠ 0 := by decide
theorem hpExp252559 : ¬ 252559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252583 : Nat.Prime 252583 := by norm_num
theorem hc1252583 : (K28Cubic.c1 : ZMod 252583) ≠ 0 := by decide
theorem hpExp252583 : ¬ 252583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252589 : Nat.Prime 252589 := by norm_num
theorem hc1252589 : (K28Cubic.c1 : ZMod 252589) ≠ 0 := by decide
theorem hpExp252589 : ¬ 252589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252611 : Nat.Prime 252611 := by norm_num
theorem hc1252611 : (K28Cubic.c1 : ZMod 252611) ≠ 0 := by decide
theorem hpExp252611 : ¬ 252611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252641 : Nat.Prime 252641 := by norm_num
theorem hc1252641 : (K28Cubic.c1 : ZMod 252641) ≠ 0 := by decide
theorem hpExp252641 : ¬ 252641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252667 : Nat.Prime 252667 := by norm_num
theorem hc1252667 : (K28Cubic.c1 : ZMod 252667) ≠ 0 := by decide
theorem hpExp252667 : ¬ 252667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252691 : Nat.Prime 252691 := by norm_num
theorem hc1252691 : (K28Cubic.c1 : ZMod 252691) ≠ 0 := by decide
theorem hpExp252691 : ¬ 252691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252713 : Nat.Prime 252713 := by norm_num
theorem hc1252713 : (K28Cubic.c1 : ZMod 252713) ≠ 0 := by decide
theorem hpExp252713 : ¬ 252713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252727 : Nat.Prime 252727 := by norm_num
theorem hc1252727 : (K28Cubic.c1 : ZMod 252727) ≠ 0 := by decide
theorem hpExp252727 : ¬ 252727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252731 : Nat.Prime 252731 := by norm_num
theorem hc1252731 : (K28Cubic.c1 : ZMod 252731) ≠ 0 := by decide
theorem hpExp252731 : ¬ 252731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252737 : Nat.Prime 252737 := by norm_num
theorem hc1252737 : (K28Cubic.c1 : ZMod 252737) ≠ 0 := by decide
theorem hpExp252737 : ¬ 252737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252761 : Nat.Prime 252761 := by norm_num
theorem hc1252761 : (K28Cubic.c1 : ZMod 252761) ≠ 0 := by decide
theorem hpExp252761 : ¬ 252761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252767 : Nat.Prime 252767 := by norm_num
theorem hc1252767 : (K28Cubic.c1 : ZMod 252767) ≠ 0 := by decide
theorem hpExp252767 : ¬ 252767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252817 : Nat.Prime 252817 := by norm_num
theorem hc1252817 : (K28Cubic.c1 : ZMod 252817) ≠ 0 := by decide
theorem hpExp252817 : ¬ 252817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252823 : Nat.Prime 252823 := by norm_num
theorem hc1252823 : (K28Cubic.c1 : ZMod 252823) ≠ 0 := by decide
theorem hpExp252823 : ¬ 252823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252829 : Nat.Prime 252829 := by norm_num
theorem hc1252829 : (K28Cubic.c1 : ZMod 252829) ≠ 0 := by decide
theorem hpExp252829 : ¬ 252829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252869 : Nat.Prime 252869 := by norm_num
theorem hc1252869 : (K28Cubic.c1 : ZMod 252869) ≠ 0 := by decide
theorem hpExp252869 : ¬ 252869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252877 : Nat.Prime 252877 := by norm_num
theorem hc1252877 : (K28Cubic.c1 : ZMod 252877) ≠ 0 := by decide
theorem hpExp252877 : ¬ 252877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252881 : Nat.Prime 252881 := by norm_num
theorem hc1252881 : (K28Cubic.c1 : ZMod 252881) ≠ 0 := by decide
theorem hpExp252881 : ¬ 252881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252887 : Nat.Prime 252887 := by norm_num
theorem hc1252887 : (K28Cubic.c1 : ZMod 252887) ≠ 0 := by decide
theorem hpExp252887 : ¬ 252887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252893 : Nat.Prime 252893 := by norm_num
theorem hc1252893 : (K28Cubic.c1 : ZMod 252893) ≠ 0 := by decide
theorem hpExp252893 : ¬ 252893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252899 : Nat.Prime 252899 := by norm_num
theorem hc1252899 : (K28Cubic.c1 : ZMod 252899) ≠ 0 := by decide
theorem hpExp252899 : ¬ 252899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252911 : Nat.Prime 252911 := by norm_num
theorem hc1252911 : (K28Cubic.c1 : ZMod 252911) ≠ 0 := by decide
theorem hpExp252911 : ¬ 252911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252913 : Nat.Prime 252913 := by norm_num
theorem hc1252913 : (K28Cubic.c1 : ZMod 252913) ≠ 0 := by decide
theorem hpExp252913 : ¬ 252913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252919 : Nat.Prime 252919 := by norm_num
theorem hc1252919 : (K28Cubic.c1 : ZMod 252919) ≠ 0 := by decide
theorem hpExp252919 : ¬ 252919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252949 : Nat.Prime 252949 := by norm_num
theorem hc1252949 : (K28Cubic.c1 : ZMod 252949) ≠ 0 := by decide
theorem hpExp252949 : ¬ 252949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp252971 : Nat.Prime 252971 := by norm_num
theorem hc1252971 : (K28Cubic.c1 : ZMod 252971) ≠ 0 := by decide
theorem hpExp252971 : ¬ 252971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 252971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block22016

/-- Raw-root certificates 22016 through 22271; original columns are stored explicitly. -/
def cert22016 : Fin 256 → RootCert := ![
  { original := ⟨22033, by norm_num⟩, p := 249521, hp := Block22016.hp249521, r := 227349, t := 4187, hrt := by decide, hc1 := Block22016.hc1249521, hpExp := Block22016.hpExp249521, ht := by decide },
  { original := ⟨22034, by norm_num⟩, p := 249533, hp := Block22016.hp249533, r := 45812, t := 219841, hrt := by decide, hc1 := Block22016.hc1249533, hpExp := Block22016.hpExp249533, ht := by decide },
  { original := ⟨22035, by norm_num⟩, p := 249539, hp := Block22016.hp249539, r := 240042, t := 2893, hrt := by decide, hc1 := Block22016.hc1249539, hpExp := Block22016.hpExp249539, ht := by decide },
  { original := ⟨22036, by norm_num⟩, p := 249583, hp := Block22016.hp249583, r := 176647, t := 106909, hrt := by decide, hc1 := Block22016.hc1249583, hpExp := Block22016.hpExp249583, ht := by decide },
  { original := ⟨22037, by norm_num⟩, p := 249589, hp := Block22016.hp249589, r := 102773, t := 98270, hrt := by decide, hc1 := Block22016.hc1249589, hpExp := Block22016.hpExp249589, ht := by decide },
  { original := ⟨22038, by norm_num⟩, p := 249593, hp := Block22016.hp249593, r := 247455, t := 9781, hrt := by decide, hc1 := Block22016.hc1249593, hpExp := Block22016.hpExp249593, ht := by decide },
  { original := ⟨22039, by norm_num⟩, p := 249607, hp := Block22016.hp249607, r := 213736, t := 110349, hrt := by decide, hc1 := Block22016.hc1249607, hpExp := Block22016.hpExp249607, ht := by decide },
  { original := ⟨22040, by norm_num⟩, p := 249607, hp := Block22016.hp249607, r := 216091, t := 226425, hrt := by decide, hc1 := Block22016.hc1249607, hpExp := Block22016.hpExp249607, ht := by decide },
  { original := ⟨22041, by norm_num⟩, p := 249607, hp := Block22016.hp249607, r := 231998, t := 162440, hrt := by decide, hc1 := Block22016.hc1249607, hpExp := Block22016.hpExp249607, ht := by decide },
  { original := ⟨22042, by norm_num⟩, p := 249647, hp := Block22016.hp249647, r := 160666, t := 97805, hrt := by decide, hc1 := Block22016.hc1249647, hpExp := Block22016.hpExp249647, ht := by decide },
  { original := ⟨22043, by norm_num⟩, p := 249647, hp := Block22016.hp249647, r := 195118, t := 213700, hrt := by decide, hc1 := Block22016.hc1249647, hpExp := Block22016.hpExp249647, ht := by decide },
  { original := ⟨22044, by norm_num⟩, p := 249647, hp := Block22016.hp249647, r := 237920, t := 187789, hrt := by decide, hc1 := Block22016.hc1249647, hpExp := Block22016.hpExp249647, ht := by decide },
  { original := ⟨22045, by norm_num⟩, p := 249677, hp := Block22016.hp249677, r := 16045, t := 76396, hrt := by decide, hc1 := Block22016.hc1249677, hpExp := Block22016.hpExp249677, ht := by decide },
  { original := ⟨22046, by norm_num⟩, p := 249677, hp := Block22016.hp249677, r := 58577, t := 210314, hrt := by decide, hc1 := Block22016.hc1249677, hpExp := Block22016.hpExp249677, ht := by decide },
  { original := ⟨22047, by norm_num⟩, p := 249677, hp := Block22016.hp249677, r := 181495, t := 212644, hrt := by decide, hc1 := Block22016.hc1249677, hpExp := Block22016.hpExp249677, ht := by decide },
  { original := ⟨22048, by norm_num⟩, p := 249703, hp := Block22016.hp249703, r := 38966, t := 136268, hrt := by decide, hc1 := Block22016.hc1249703, hpExp := Block22016.hpExp249703, ht := by decide },
  { original := ⟨22049, by norm_num⟩, p := 249721, hp := Block22016.hp249721, r := 45877, t := 59082, hrt := by decide, hc1 := Block22016.hc1249721, hpExp := Block22016.hpExp249721, ht := by decide },
  { original := ⟨22050, by norm_num⟩, p := 249727, hp := Block22016.hp249727, r := 20995, t := 9423, hrt := by decide, hc1 := Block22016.hc1249727, hpExp := Block22016.hpExp249727, ht := by decide },
  { original := ⟨22051, by norm_num⟩, p := 249727, hp := Block22016.hp249727, r := 148977, t := 38712, hrt := by decide, hc1 := Block22016.hc1249727, hpExp := Block22016.hpExp249727, ht := by decide },
  { original := ⟨22052, by norm_num⟩, p := 249727, hp := Block22016.hp249727, r := 187422, t := 201592, hrt := by decide, hc1 := Block22016.hc1249727, hpExp := Block22016.hpExp249727, ht := by decide },
  { original := ⟨22053, by norm_num⟩, p := 249737, hp := Block22016.hp249737, r := 136481, t := 118717, hrt := by decide, hc1 := Block22016.hc1249737, hpExp := Block22016.hpExp249737, ht := by decide },
  { original := ⟨22054, by norm_num⟩, p := 249779, hp := Block22016.hp249779, r := 133796, t := 228607, hrt := by decide, hc1 := Block22016.hc1249779, hpExp := Block22016.hpExp249779, ht := by decide },
  { original := ⟨22055, by norm_num⟩, p := 249797, hp := Block22016.hp249797, r := 45803, t := 218068, hrt := by decide, hc1 := Block22016.hc1249797, hpExp := Block22016.hpExp249797, ht := by decide },
  { original := ⟨22056, by norm_num⟩, p := 249797, hp := Block22016.hp249797, r := 102256, t := 218667, hrt := by decide, hc1 := Block22016.hc1249797, hpExp := Block22016.hpExp249797, ht := by decide },
  { original := ⟨22057, by norm_num⟩, p := 249797, hp := Block22016.hp249797, r := 204048, t := 62859, hrt := by decide, hc1 := Block22016.hc1249797, hpExp := Block22016.hpExp249797, ht := by decide },
  { original := ⟨22058, by norm_num⟩, p := 249811, hp := Block22016.hp249811, r := 51369, t := 48273, hrt := by decide, hc1 := Block22016.hc1249811, hpExp := Block22016.hpExp249811, ht := by decide },
  { original := ⟨22059, by norm_num⟩, p := 249811, hp := Block22016.hp249811, r := 84914, t := 25672, hrt := by decide, hc1 := Block22016.hc1249811, hpExp := Block22016.hpExp249811, ht := by decide },
  { original := ⟨22060, by norm_num⟩, p := 249811, hp := Block22016.hp249811, r := 193386, t := 175866, hrt := by decide, hc1 := Block22016.hc1249811, hpExp := Block22016.hpExp249811, ht := by decide },
  { original := ⟨22061, by norm_num⟩, p := 249827, hp := Block22016.hp249827, r := 220078, t := 27494, hrt := by decide, hc1 := Block22016.hc1249827, hpExp := Block22016.hpExp249827, ht := by decide },
  { original := ⟨22062, by norm_num⟩, p := 249853, hp := Block22016.hp249853, r := 195133, t := 19386, hrt := by decide, hc1 := Block22016.hc1249853, hpExp := Block22016.hpExp249853, ht := by decide },
  { original := ⟨22063, by norm_num⟩, p := 249863, hp := Block22016.hp249863, r := 104837, t := 63848, hrt := by decide, hc1 := Block22016.hc1249863, hpExp := Block22016.hpExp249863, ht := by decide },
  { original := ⟨22064, by norm_num⟩, p := 249881, hp := Block22016.hp249881, r := 245901, t := 119322, hrt := by decide, hc1 := Block22016.hc1249881, hpExp := Block22016.hpExp249881, ht := by decide },
  { original := ⟨22065, by norm_num⟩, p := 249911, hp := Block22016.hp249911, r := 62030, t := 1437, hrt := by decide, hc1 := Block22016.hc1249911, hpExp := Block22016.hpExp249911, ht := by decide },
  { original := ⟨22066, by norm_num⟩, p := 249923, hp := Block22016.hp249923, r := 162837, t := 162567, hrt := by decide, hc1 := Block22016.hc1249923, hpExp := Block22016.hpExp249923, ht := by decide },
  { original := ⟨22067, by norm_num⟩, p := 249943, hp := Block22016.hp249943, r := 19963, t := 218652, hrt := by decide, hc1 := Block22016.hc1249943, hpExp := Block22016.hpExp249943, ht := by decide },
  { original := ⟨22068, by norm_num⟩, p := 249943, hp := Block22016.hp249943, r := 54261, t := 106568, hrt := by decide, hc1 := Block22016.hc1249943, hpExp := Block22016.hpExp249943, ht := by decide },
  { original := ⟨22069, by norm_num⟩, p := 249943, hp := Block22016.hp249943, r := 215798, t := 174666, hrt := by decide, hc1 := Block22016.hc1249943, hpExp := Block22016.hpExp249943, ht := by decide },
  { original := ⟨22070, by norm_num⟩, p := 249947, hp := Block22016.hp249947, r := 172281, t := 59601, hrt := by decide, hc1 := Block22016.hc1249947, hpExp := Block22016.hpExp249947, ht := by decide },
  { original := ⟨22071, by norm_num⟩, p := 249967, hp := Block22016.hp249967, r := 137593, t := 88422, hrt := by decide, hc1 := Block22016.hc1249967, hpExp := Block22016.hpExp249967, ht := by decide },
  { original := ⟨22072, by norm_num⟩, p := 249971, hp := Block22016.hp249971, r := 117296, t := 166170, hrt := by decide, hc1 := Block22016.hc1249971, hpExp := Block22016.hpExp249971, ht := by decide },
  { original := ⟨22073, by norm_num⟩, p := 249973, hp := Block22016.hp249973, r := 236601, t := 190319, hrt := by decide, hc1 := Block22016.hc1249973, hpExp := Block22016.hpExp249973, ht := by decide },
  { original := ⟨22074, by norm_num⟩, p := 250013, hp := Block22016.hp250013, r := 52761, t := 135820, hrt := by decide, hc1 := Block22016.hc1250013, hpExp := Block22016.hpExp250013, ht := by decide },
  { original := ⟨22075, by norm_num⟩, p := 250027, hp := Block22016.hp250027, r := 197597, t := 92016, hrt := by decide, hc1 := Block22016.hc1250027, hpExp := Block22016.hpExp250027, ht := by decide },
  { original := ⟨22076, by norm_num⟩, p := 250031, hp := Block22016.hp250031, r := 242611, t := 129058, hrt := by decide, hc1 := Block22016.hc1250031, hpExp := Block22016.hpExp250031, ht := by decide },
  { original := ⟨22077, by norm_num⟩, p := 250037, hp := Block22016.hp250037, r := 134702, t := 159611, hrt := by decide, hc1 := Block22016.hc1250037, hpExp := Block22016.hpExp250037, ht := by decide },
  { original := ⟨22078, by norm_num⟩, p := 250049, hp := Block22016.hp250049, r := 231692, t := 34944, hrt := by decide, hc1 := Block22016.hc1250049, hpExp := Block22016.hpExp250049, ht := by decide },
  { original := ⟨22079, by norm_num⟩, p := 250051, hp := Block22016.hp250051, r := 50764, t := 94139, hrt := by decide, hc1 := Block22016.hc1250051, hpExp := Block22016.hpExp250051, ht := by decide },
  { original := ⟨22080, by norm_num⟩, p := 250051, hp := Block22016.hp250051, r := 120816, t := 117807, hrt := by decide, hc1 := Block22016.hc1250051, hpExp := Block22016.hpExp250051, ht := by decide },
  { original := ⟨22081, by norm_num⟩, p := 250051, hp := Block22016.hp250051, r := 127994, t := 38105, hrt := by decide, hc1 := Block22016.hc1250051, hpExp := Block22016.hpExp250051, ht := by decide },
  { original := ⟨22082, by norm_num⟩, p := 250057, hp := Block22016.hp250057, r := 63763, t := 191900, hrt := by decide, hc1 := Block22016.hc1250057, hpExp := Block22016.hpExp250057, ht := by decide },
  { original := ⟨22083, by norm_num⟩, p := 250073, hp := Block22016.hp250073, r := 249609, t := 32260, hrt := by decide, hc1 := Block22016.hc1250073, hpExp := Block22016.hpExp250073, ht := by decide },
  { original := ⟨22084, by norm_num⟩, p := 250091, hp := Block22016.hp250091, r := 176884, t := 203552, hrt := by decide, hc1 := Block22016.hc1250091, hpExp := Block22016.hpExp250091, ht := by decide },
  { original := ⟨22085, by norm_num⟩, p := 250123, hp := Block22016.hp250123, r := 221931, t := 230756, hrt := by decide, hc1 := Block22016.hc1250123, hpExp := Block22016.hpExp250123, ht := by decide },
  { original := ⟨22086, by norm_num⟩, p := 250153, hp := Block22016.hp250153, r := 9845, t := 239850, hrt := by decide, hc1 := Block22016.hc1250153, hpExp := Block22016.hpExp250153, ht := by decide },
  { original := ⟨22087, by norm_num⟩, p := 250153, hp := Block22016.hp250153, r := 82660, t := 207157, hrt := by decide, hc1 := Block22016.hc1250153, hpExp := Block22016.hpExp250153, ht := by decide },
  { original := ⟨22088, by norm_num⟩, p := 250153, hp := Block22016.hp250153, r := 111608, t := 53299, hrt := by decide, hc1 := Block22016.hc1250153, hpExp := Block22016.hpExp250153, ht := by decide },
  { original := ⟨22089, by norm_num⟩, p := 250169, hp := Block22016.hp250169, r := 236229, t := 112361, hrt := by decide, hc1 := Block22016.hc1250169, hpExp := Block22016.hpExp250169, ht := by decide },
  { original := ⟨22090, by norm_num⟩, p := 250199, hp := Block22016.hp250199, r := 30752, t := 58910, hrt := by decide, hc1 := Block22016.hc1250199, hpExp := Block22016.hpExp250199, ht := by decide },
  { original := ⟨22091, by norm_num⟩, p := 250279, hp := Block22016.hp250279, r := 116149, t := 59984, hrt := by decide, hc1 := Block22016.hc1250279, hpExp := Block22016.hpExp250279, ht := by decide },
  { original := ⟨22092, by norm_num⟩, p := 250301, hp := Block22016.hp250301, r := 832, t := 28918, hrt := by decide, hc1 := Block22016.hc1250301, hpExp := Block22016.hpExp250301, ht := by decide },
  { original := ⟨22093, by norm_num⟩, p := 250301, hp := Block22016.hp250301, r := 74079, t := 122014, hrt := by decide, hc1 := Block22016.hc1250301, hpExp := Block22016.hpExp250301, ht := by decide },
  { original := ⟨22094, by norm_num⟩, p := 250301, hp := Block22016.hp250301, r := 116872, t := 99369, hrt := by decide, hc1 := Block22016.hc1250301, hpExp := Block22016.hpExp250301, ht := by decide },
  { original := ⟨22095, by norm_num⟩, p := 250403, hp := Block22016.hp250403, r := 12048, t := 212155, hrt := by decide, hc1 := Block22016.hc1250403, hpExp := Block22016.hpExp250403, ht := by decide },
  { original := ⟨22096, by norm_num⟩, p := 250423, hp := Block22016.hp250423, r := 15976, t := 37165, hrt := by decide, hc1 := Block22016.hc1250423, hpExp := Block22016.hpExp250423, ht := by decide },
  { original := ⟨22097, by norm_num⟩, p := 250433, hp := Block22016.hp250433, r := 107246, t := 121251, hrt := by decide, hc1 := Block22016.hc1250433, hpExp := Block22016.hpExp250433, ht := by decide },
  { original := ⟨22098, by norm_num⟩, p := 250441, hp := Block22016.hp250441, r := 100448, t := 228477, hrt := by decide, hc1 := Block22016.hc1250441, hpExp := Block22016.hpExp250441, ht := by decide },
  { original := ⟨22099, by norm_num⟩, p := 250441, hp := Block22016.hp250441, r := 128009, t := 103443, hrt := by decide, hc1 := Block22016.hc1250441, hpExp := Block22016.hpExp250441, ht := by decide },
  { original := ⟨22100, by norm_num⟩, p := 250441, hp := Block22016.hp250441, r := 226517, t := 168962, hrt := by decide, hc1 := Block22016.hc1250441, hpExp := Block22016.hpExp250441, ht := by decide },
  { original := ⟨22101, by norm_num⟩, p := 250499, hp := Block22016.hp250499, r := 98479, t := 243907, hrt := by decide, hc1 := Block22016.hc1250499, hpExp := Block22016.hpExp250499, ht := by decide },
  { original := ⟨22102, by norm_num⟩, p := 250543, hp := Block22016.hp250543, r := 26837, t := 201729, hrt := by decide, hc1 := Block22016.hc1250543, hpExp := Block22016.hpExp250543, ht := by decide },
  { original := ⟨22103, by norm_num⟩, p := 250619, hp := Block22016.hp250619, r := 233153, t := 136999, hrt := by decide, hc1 := Block22016.hc1250619, hpExp := Block22016.hpExp250619, ht := by decide },
  { original := ⟨22104, by norm_num⟩, p := 250643, hp := Block22016.hp250643, r := 200566, t := 70639, hrt := by decide, hc1 := Block22016.hc1250643, hpExp := Block22016.hpExp250643, ht := by decide },
  { original := ⟨22105, by norm_num⟩, p := 250673, hp := Block22016.hp250673, r := 187061, t := 166058, hrt := by decide, hc1 := Block22016.hc1250673, hpExp := Block22016.hpExp250673, ht := by decide },
  { original := ⟨22106, by norm_num⟩, p := 250693, hp := Block22016.hp250693, r := 64199, t := 13411, hrt := by decide, hc1 := Block22016.hc1250693, hpExp := Block22016.hpExp250693, ht := by decide },
  { original := ⟨22107, by norm_num⟩, p := 250693, hp := Block22016.hp250693, r := 68304, t := 19141, hrt := by decide, hc1 := Block22016.hc1250693, hpExp := Block22016.hpExp250693, ht := by decide },
  { original := ⟨22108, by norm_num⟩, p := 250693, hp := Block22016.hp250693, r := 93616, t := 218141, hrt := by decide, hc1 := Block22016.hc1250693, hpExp := Block22016.hpExp250693, ht := by decide },
  { original := ⟨22109, by norm_num⟩, p := 250703, hp := Block22016.hp250703, r := 111742, t := 75307, hrt := by decide, hc1 := Block22016.hc1250703, hpExp := Block22016.hpExp250703, ht := by decide },
  { original := ⟨22110, by norm_num⟩, p := 250709, hp := Block22016.hp250709, r := 47870, t := 135010, hrt := by decide, hc1 := Block22016.hc1250709, hpExp := Block22016.hpExp250709, ht := by decide },
  { original := ⟨22111, by norm_num⟩, p := 250721, hp := Block22016.hp250721, r := 224300, t := 222867, hrt := by decide, hc1 := Block22016.hc1250721, hpExp := Block22016.hpExp250721, ht := by decide },
  { original := ⟨22112, by norm_num⟩, p := 250727, hp := Block22016.hp250727, r := 1733, t := 152855, hrt := by decide, hc1 := Block22016.hc1250727, hpExp := Block22016.hpExp250727, ht := by decide },
  { original := ⟨22113, by norm_num⟩, p := 250741, hp := Block22016.hp250741, r := 226708, t := 211324, hrt := by decide, hc1 := Block22016.hc1250741, hpExp := Block22016.hpExp250741, ht := by decide },
  { original := ⟨22114, by norm_num⟩, p := 250753, hp := Block22016.hp250753, r := 80882, t := 217180, hrt := by decide, hc1 := Block22016.hc1250753, hpExp := Block22016.hpExp250753, ht := by decide },
  { original := ⟨22115, by norm_num⟩, p := 250753, hp := Block22016.hp250753, r := 117536, t := 74795, hrt := by decide, hc1 := Block22016.hc1250753, hpExp := Block22016.hpExp250753, ht := by decide },
  { original := ⟨22116, by norm_num⟩, p := 250753, hp := Block22016.hp250753, r := 231378, t := 209531, hrt := by decide, hc1 := Block22016.hc1250753, hpExp := Block22016.hpExp250753, ht := by decide },
  { original := ⟨22117, by norm_num⟩, p := 250787, hp := Block22016.hp250787, r := 219488, t := 183822, hrt := by decide, hc1 := Block22016.hc1250787, hpExp := Block22016.hpExp250787, ht := by decide },
  { original := ⟨22118, by norm_num⟩, p := 250799, hp := Block22016.hp250799, r := 130790, t := 228740, hrt := by decide, hc1 := Block22016.hc1250799, hpExp := Block22016.hpExp250799, ht := by decide },
  { original := ⟨22119, by norm_num⟩, p := 250807, hp := Block22016.hp250807, r := 34870, t := 149085, hrt := by decide, hc1 := Block22016.hc1250807, hpExp := Block22016.hpExp250807, ht := by decide },
  { original := ⟨22120, by norm_num⟩, p := 250807, hp := Block22016.hp250807, r := 74474, t := 94644, hrt := by decide, hc1 := Block22016.hc1250807, hpExp := Block22016.hpExp250807, ht := by decide },
  { original := ⟨22121, by norm_num⟩, p := 250807, hp := Block22016.hp250807, r := 135706, t := 7078, hrt := by decide, hc1 := Block22016.hc1250807, hpExp := Block22016.hpExp250807, ht := by decide },
  { original := ⟨22122, by norm_num⟩, p := 250813, hp := Block22016.hp250813, r := 161047, t := 40736, hrt := by decide, hc1 := Block22016.hc1250813, hpExp := Block22016.hpExp250813, ht := by decide },
  { original := ⟨22123, by norm_num⟩, p := 250829, hp := Block22016.hp250829, r := 37400, t := 237839, hrt := by decide, hc1 := Block22016.hc1250829, hpExp := Block22016.hpExp250829, ht := by decide },
  { original := ⟨22124, by norm_num⟩, p := 250829, hp := Block22016.hp250829, r := 132046, t := 169016, hrt := by decide, hc1 := Block22016.hc1250829, hpExp := Block22016.hpExp250829, ht := by decide },
  { original := ⟨22125, by norm_num⟩, p := 250829, hp := Block22016.hp250829, r := 176925, t := 94803, hrt := by decide, hc1 := Block22016.hc1250829, hpExp := Block22016.hpExp250829, ht := by decide },
  { original := ⟨22126, by norm_num⟩, p := 250837, hp := Block22016.hp250837, r := 162777, t := 172520, hrt := by decide, hc1 := Block22016.hc1250837, hpExp := Block22016.hpExp250837, ht := by decide },
  { original := ⟨22127, by norm_num⟩, p := 250841, hp := Block22016.hp250841, r := 117469, t := 160775, hrt := by decide, hc1 := Block22016.hc1250841, hpExp := Block22016.hpExp250841, ht := by decide },
  { original := ⟨22128, by norm_num⟩, p := 250871, hp := Block22016.hp250871, r := 112464, t := 55483, hrt := by decide, hc1 := Block22016.hc1250871, hpExp := Block22016.hpExp250871, ht := by decide },
  { original := ⟨22129, by norm_num⟩, p := 250871, hp := Block22016.hp250871, r := 179729, t := 210294, hrt := by decide, hc1 := Block22016.hc1250871, hpExp := Block22016.hpExp250871, ht := by decide },
  { original := ⟨22130, by norm_num⟩, p := 250871, hp := Block22016.hp250871, r := 200418, t := 235965, hrt := by decide, hc1 := Block22016.hc1250871, hpExp := Block22016.hpExp250871, ht := by decide },
  { original := ⟨22131, by norm_num⟩, p := 250889, hp := Block22016.hp250889, r := 86445, t := 4665, hrt := by decide, hc1 := Block22016.hc1250889, hpExp := Block22016.hpExp250889, ht := by decide },
  { original := ⟨22132, by norm_num⟩, p := 250889, hp := Block22016.hp250889, r := 160133, t := 201499, hrt := by decide, hc1 := Block22016.hc1250889, hpExp := Block22016.hpExp250889, ht := by decide },
  { original := ⟨22133, by norm_num⟩, p := 250889, hp := Block22016.hp250889, r := 228188, t := 44725, hrt := by decide, hc1 := Block22016.hc1250889, hpExp := Block22016.hpExp250889, ht := by decide },
  { original := ⟨22134, by norm_num⟩, p := 250919, hp := Block22016.hp250919, r := 153753, t := 36591, hrt := by decide, hc1 := Block22016.hc1250919, hpExp := Block22016.hpExp250919, ht := by decide },
  { original := ⟨22135, by norm_num⟩, p := 250949, hp := Block22016.hp250949, r := 120660, t := 182496, hrt := by decide, hc1 := Block22016.hc1250949, hpExp := Block22016.hpExp250949, ht := by decide },
  { original := ⟨22136, by norm_num⟩, p := 250963, hp := Block22016.hp250963, r := 224927, t := 217935, hrt := by decide, hc1 := Block22016.hc1250963, hpExp := Block22016.hpExp250963, ht := by decide },
  { original := ⟨22137, by norm_num⟩, p := 250967, hp := Block22016.hp250967, r := 167263, t := 233911, hrt := by decide, hc1 := Block22016.hc1250967, hpExp := Block22016.hpExp250967, ht := by decide },
  { original := ⟨22138, by norm_num⟩, p := 250969, hp := Block22016.hp250969, r := 32228, t := 162873, hrt := by decide, hc1 := Block22016.hc1250969, hpExp := Block22016.hpExp250969, ht := by decide },
  { original := ⟨22139, by norm_num⟩, p := 250969, hp := Block22016.hp250969, r := 97886, t := 62539, hrt := by decide, hc1 := Block22016.hc1250969, hpExp := Block22016.hpExp250969, ht := by decide },
  { original := ⟨22140, by norm_num⟩, p := 250969, hp := Block22016.hp250969, r := 143043, t := 25557, hrt := by decide, hc1 := Block22016.hc1250969, hpExp := Block22016.hpExp250969, ht := by decide },
  { original := ⟨22141, by norm_num⟩, p := 251051, hp := Block22016.hp251051, r := 52688, t := 179633, hrt := by decide, hc1 := Block22016.hc1251051, hpExp := Block22016.hpExp251051, ht := by decide },
  { original := ⟨22142, by norm_num⟩, p := 251057, hp := Block22016.hp251057, r := 233685, t := 199792, hrt := by decide, hc1 := Block22016.hc1251057, hpExp := Block22016.hpExp251057, ht := by decide },
  { original := ⟨22143, by norm_num⟩, p := 251059, hp := Block22016.hp251059, r := 28317, t := 203693, hrt := by decide, hc1 := Block22016.hc1251059, hpExp := Block22016.hpExp251059, ht := by decide },
  { original := ⟨22144, by norm_num⟩, p := 251063, hp := Block22016.hp251063, r := 13255, t := 165574, hrt := by decide, hc1 := Block22016.hc1251063, hpExp := Block22016.hpExp251063, ht := by decide },
  { original := ⟨22145, by norm_num⟩, p := 251071, hp := Block22016.hp251071, r := 58715, t := 217346, hrt := by decide, hc1 := Block22016.hc1251071, hpExp := Block22016.hpExp251071, ht := by decide },
  { original := ⟨22146, by norm_num⟩, p := 251071, hp := Block22016.hp251071, r := 101341, t := 124585, hrt := by decide, hc1 := Block22016.hc1251071, hpExp := Block22016.hpExp251071, ht := by decide },
  { original := ⟨22147, by norm_num⟩, p := 251071, hp := Block22016.hp251071, r := 126498, t := 160211, hrt := by decide, hc1 := Block22016.hc1251071, hpExp := Block22016.hpExp251071, ht := by decide },
  { original := ⟨22148, by norm_num⟩, p := 251081, hp := Block22016.hp251081, r := 211584, t := 132086, hrt := by decide, hc1 := Block22016.hc1251081, hpExp := Block22016.hpExp251081, ht := by decide },
  { original := ⟨22149, by norm_num⟩, p := 251099, hp := Block22016.hp251099, r := 170428, t := 192326, hrt := by decide, hc1 := Block22016.hc1251099, hpExp := Block22016.hpExp251099, ht := by decide },
  { original := ⟨22150, by norm_num⟩, p := 251117, hp := Block22016.hp251117, r := 155378, t := 3581, hrt := by decide, hc1 := Block22016.hc1251117, hpExp := Block22016.hpExp251117, ht := by decide },
  { original := ⟨22151, by norm_num⟩, p := 251143, hp := Block22016.hp251143, r := 233826, t := 184878, hrt := by decide, hc1 := Block22016.hc1251143, hpExp := Block22016.hpExp251143, ht := by decide },
  { original := ⟨22152, by norm_num⟩, p := 251159, hp := Block22016.hp251159, r := 76479, t := 11282, hrt := by decide, hc1 := Block22016.hc1251159, hpExp := Block22016.hpExp251159, ht := by decide },
  { original := ⟨22153, by norm_num⟩, p := 251171, hp := Block22016.hp251171, r := 154375, t := 230800, hrt := by decide, hc1 := Block22016.hc1251171, hpExp := Block22016.hpExp251171, ht := by decide },
  { original := ⟨22154, by norm_num⟩, p := 251177, hp := Block22016.hp251177, r := 56144, t := 110373, hrt := by decide, hc1 := Block22016.hc1251177, hpExp := Block22016.hpExp251177, ht := by decide },
  { original := ⟨22155, by norm_num⟩, p := 251179, hp := Block22016.hp251179, r := 84858, t := 116957, hrt := by decide, hc1 := Block22016.hc1251179, hpExp := Block22016.hpExp251179, ht := by decide },
  { original := ⟨22156, by norm_num⟩, p := 251191, hp := Block22016.hp251191, r := 21686, t := 25880, hrt := by decide, hc1 := Block22016.hc1251191, hpExp := Block22016.hpExp251191, ht := by decide },
  { original := ⟨22157, by norm_num⟩, p := 251197, hp := Block22016.hp251197, r := 158007, t := 155112, hrt := by decide, hc1 := Block22016.hc1251197, hpExp := Block22016.hpExp251197, ht := by decide },
  { original := ⟨22158, by norm_num⟩, p := 251201, hp := Block22016.hp251201, r := 171016, t := 219469, hrt := by decide, hc1 := Block22016.hc1251201, hpExp := Block22016.hpExp251201, ht := by decide },
  { original := ⟨22159, by norm_num⟩, p := 251203, hp := Block22016.hp251203, r := 219244, t := 78360, hrt := by decide, hc1 := Block22016.hc1251203, hpExp := Block22016.hpExp251203, ht := by decide },
  { original := ⟨22160, by norm_num⟩, p := 251219, hp := Block22016.hp251219, r := 51393, t := 80337, hrt := by decide, hc1 := Block22016.hc1251219, hpExp := Block22016.hpExp251219, ht := by decide },
  { original := ⟨22161, by norm_num⟩, p := 251219, hp := Block22016.hp251219, r := 114400, t := 109140, hrt := by decide, hc1 := Block22016.hc1251219, hpExp := Block22016.hpExp251219, ht := by decide },
  { original := ⟨22162, by norm_num⟩, p := 251219, hp := Block22016.hp251219, r := 189473, t := 61742, hrt := by decide, hc1 := Block22016.hc1251219, hpExp := Block22016.hpExp251219, ht := by decide },
  { original := ⟨22163, by norm_num⟩, p := 251221, hp := Block22016.hp251221, r := 144457, t := 195827, hrt := by decide, hc1 := Block22016.hc1251221, hpExp := Block22016.hpExp251221, ht := by decide },
  { original := ⟨22164, by norm_num⟩, p := 251231, hp := Block22016.hp251231, r := 179337, t := 45488, hrt := by decide, hc1 := Block22016.hc1251231, hpExp := Block22016.hpExp251231, ht := by decide },
  { original := ⟨22165, by norm_num⟩, p := 251233, hp := Block22016.hp251233, r := 218906, t := 165933, hrt := by decide, hc1 := Block22016.hc1251233, hpExp := Block22016.hpExp251233, ht := by decide },
  { original := ⟨22166, by norm_num⟩, p := 251261, hp := Block22016.hp251261, r := 8456, t := 25263, hrt := by decide, hc1 := Block22016.hc1251261, hpExp := Block22016.hpExp251261, ht := by decide },
  { original := ⟨22167, by norm_num⟩, p := 251261, hp := Block22016.hp251261, r := 204561, t := 226696, hrt := by decide, hc1 := Block22016.hc1251261, hpExp := Block22016.hpExp251261, ht := by decide },
  { original := ⟨22168, by norm_num⟩, p := 251261, hp := Block22016.hp251261, r := 245664, t := 250563, hrt := by decide, hc1 := Block22016.hc1251261, hpExp := Block22016.hpExp251261, ht := by decide },
  { original := ⟨22169, by norm_num⟩, p := 251263, hp := Block22016.hp251263, r := 201021, t := 12421, hrt := by decide, hc1 := Block22016.hc1251263, hpExp := Block22016.hpExp251263, ht := by decide },
  { original := ⟨22170, by norm_num⟩, p := 251297, hp := Block22016.hp251297, r := 196379, t := 42628, hrt := by decide, hc1 := Block22016.hc1251297, hpExp := Block22016.hpExp251297, ht := by decide },
  { original := ⟨22171, by norm_num⟩, p := 251323, hp := Block22016.hp251323, r := 101725, t := 112545, hrt := by decide, hc1 := Block22016.hc1251323, hpExp := Block22016.hpExp251323, ht := by decide },
  { original := ⟨22172, by norm_num⟩, p := 251323, hp := Block22016.hp251323, r := 234872, t := 229227, hrt := by decide, hc1 := Block22016.hc1251323, hpExp := Block22016.hpExp251323, ht := by decide },
  { original := ⟨22173, by norm_num⟩, p := 251323, hp := Block22016.hp251323, r := 246707, t := 160874, hrt := by decide, hc1 := Block22016.hc1251323, hpExp := Block22016.hpExp251323, ht := by decide },
  { original := ⟨22174, by norm_num⟩, p := 251347, hp := Block22016.hp251347, r := 25904, t := 58625, hrt := by decide, hc1 := Block22016.hc1251347, hpExp := Block22016.hpExp251347, ht := by decide },
  { original := ⟨22175, by norm_num⟩, p := 251347, hp := Block22016.hp251347, r := 85675, t := 70722, hrt := by decide, hc1 := Block22016.hc1251347, hpExp := Block22016.hpExp251347, ht := by decide },
  { original := ⟨22176, by norm_num⟩, p := 251347, hp := Block22016.hp251347, r := 163322, t := 122000, hrt := by decide, hc1 := Block22016.hc1251347, hpExp := Block22016.hpExp251347, ht := by decide },
  { original := ⟨22177, by norm_num⟩, p := 251359, hp := Block22016.hp251359, r := 207983, t := 117081, hrt := by decide, hc1 := Block22016.hc1251359, hpExp := Block22016.hpExp251359, ht := by decide },
  { original := ⟨22178, by norm_num⟩, p := 251429, hp := Block22016.hp251429, r := 196906, t := 64983, hrt := by decide, hc1 := Block22016.hc1251429, hpExp := Block22016.hpExp251429, ht := by decide },
  { original := ⟨22179, by norm_num⟩, p := 251437, hp := Block22016.hp251437, r := 28956, t := 168466, hrt := by decide, hc1 := Block22016.hc1251437, hpExp := Block22016.hpExp251437, ht := by decide },
  { original := ⟨22180, by norm_num⟩, p := 251437, hp := Block22016.hp251437, r := 43944, t := 10416, hrt := by decide, hc1 := Block22016.hc1251437, hpExp := Block22016.hpExp251437, ht := by decide },
  { original := ⟨22181, by norm_num⟩, p := 251437, hp := Block22016.hp251437, r := 135788, t := 72555, hrt := by decide, hc1 := Block22016.hc1251437, hpExp := Block22016.hpExp251437, ht := by decide },
  { original := ⟨22182, by norm_num⟩, p := 251443, hp := Block22016.hp251443, r := 203000, t := 92542, hrt := by decide, hc1 := Block22016.hc1251443, hpExp := Block22016.hpExp251443, ht := by decide },
  { original := ⟨22183, by norm_num⟩, p := 251467, hp := Block22016.hp251467, r := 46533, t := 38359, hrt := by decide, hc1 := Block22016.hc1251467, hpExp := Block22016.hpExp251467, ht := by decide },
  { original := ⟨22184, by norm_num⟩, p := 251473, hp := Block22016.hp251473, r := 138740, t := 66189, hrt := by decide, hc1 := Block22016.hc1251473, hpExp := Block22016.hpExp251473, ht := by decide },
  { original := ⟨22185, by norm_num⟩, p := 251477, hp := Block22016.hp251477, r := 93787, t := 237866, hrt := by decide, hc1 := Block22016.hc1251477, hpExp := Block22016.hpExp251477, ht := by decide },
  { original := ⟨22186, by norm_num⟩, p := 251483, hp := Block22016.hp251483, r := 79493, t := 197433, hrt := by decide, hc1 := Block22016.hc1251483, hpExp := Block22016.hpExp251483, ht := by decide },
  { original := ⟨22187, by norm_num⟩, p := 251483, hp := Block22016.hp251483, r := 156576, t := 146189, hrt := by decide, hc1 := Block22016.hc1251483, hpExp := Block22016.hpExp251483, ht := by decide },
  { original := ⟨22188, by norm_num⟩, p := 251483, hp := Block22016.hp251483, r := 221507, t := 159344, hrt := by decide, hc1 := Block22016.hc1251483, hpExp := Block22016.hpExp251483, ht := by decide },
  { original := ⟨22189, by norm_num⟩, p := 251491, hp := Block22016.hp251491, r := 10636, t := 73016, hrt := by decide, hc1 := Block22016.hc1251491, hpExp := Block22016.hpExp251491, ht := by decide },
  { original := ⟨22190, by norm_num⟩, p := 251491, hp := Block22016.hp251491, r := 42505, t := 5614, hrt := by decide, hc1 := Block22016.hc1251491, hpExp := Block22016.hpExp251491, ht := by decide },
  { original := ⟨22191, by norm_num⟩, p := 251491, hp := Block22016.hp251491, r := 239354, t := 172861, hrt := by decide, hc1 := Block22016.hc1251491, hpExp := Block22016.hpExp251491, ht := by decide },
  { original := ⟨22192, by norm_num⟩, p := 251527, hp := Block22016.hp251527, r := 143882, t := 48170, hrt := by decide, hc1 := Block22016.hc1251527, hpExp := Block22016.hpExp251527, ht := by decide },
  { original := ⟨22193, by norm_num⟩, p := 251533, hp := Block22016.hp251533, r := 96407, t := 94568, hrt := by decide, hc1 := Block22016.hc1251533, hpExp := Block22016.hpExp251533, ht := by decide },
  { original := ⟨22194, by norm_num⟩, p := 251539, hp := Block22016.hp251539, r := 70260, t := 213439, hrt := by decide, hc1 := Block22016.hc1251539, hpExp := Block22016.hpExp251539, ht := by decide },
  { original := ⟨22195, by norm_num⟩, p := 251539, hp := Block22016.hp251539, r := 87097, t := 153542, hrt := by decide, hc1 := Block22016.hc1251539, hpExp := Block22016.hpExp251539, ht := by decide },
  { original := ⟨22196, by norm_num⟩, p := 251539, hp := Block22016.hp251539, r := 205157, t := 136097, hrt := by decide, hc1 := Block22016.hc1251539, hpExp := Block22016.hpExp251539, ht := by decide },
  { original := ⟨22197, by norm_num⟩, p := 251543, hp := Block22016.hp251543, r := 232901, t := 203898, hrt := by decide, hc1 := Block22016.hc1251543, hpExp := Block22016.hpExp251543, ht := by decide },
  { original := ⟨22198, by norm_num⟩, p := 251561, hp := Block22016.hp251561, r := 26338, t := 49131, hrt := by decide, hc1 := Block22016.hc1251561, hpExp := Block22016.hpExp251561, ht := by decide },
  { original := ⟨22199, by norm_num⟩, p := 251609, hp := Block22016.hp251609, r := 173721, t := 17227, hrt := by decide, hc1 := Block22016.hc1251609, hpExp := Block22016.hpExp251609, ht := by decide },
  { original := ⟨22200, by norm_num⟩, p := 251621, hp := Block22016.hp251621, r := 39363, t := 194448, hrt := by decide, hc1 := Block22016.hc1251621, hpExp := Block22016.hpExp251621, ht := by decide },
  { original := ⟨22201, by norm_num⟩, p := 251663, hp := Block22016.hp251663, r := 211793, t := 152299, hrt := by decide, hc1 := Block22016.hc1251663, hpExp := Block22016.hpExp251663, ht := by decide },
  { original := ⟨22202, by norm_num⟩, p := 251677, hp := Block22016.hp251677, r := 141559, t := 90781, hrt := by decide, hc1 := Block22016.hc1251677, hpExp := Block22016.hpExp251677, ht := by decide },
  { original := ⟨22203, by norm_num⟩, p := 251701, hp := Block22016.hp251701, r := 225169, t := 150946, hrt := by decide, hc1 := Block22016.hc1251701, hpExp := Block22016.hpExp251701, ht := by decide },
  { original := ⟨22204, by norm_num⟩, p := 251737, hp := Block22016.hp251737, r := 112100, t := 214553, hrt := by decide, hc1 := Block22016.hc1251737, hpExp := Block22016.hpExp251737, ht := by decide },
  { original := ⟨22205, by norm_num⟩, p := 251761, hp := Block22016.hp251761, r := 95921, t := 173510, hrt := by decide, hc1 := Block22016.hc1251761, hpExp := Block22016.hpExp251761, ht := by decide },
  { original := ⟨22206, by norm_num⟩, p := 251791, hp := Block22016.hp251791, r := 151584, t := 44987, hrt := by decide, hc1 := Block22016.hc1251791, hpExp := Block22016.hpExp251791, ht := by decide },
  { original := ⟨22207, by norm_num⟩, p := 251831, hp := Block22016.hp251831, r := 132116, t := 155686, hrt := by decide, hc1 := Block22016.hc1251831, hpExp := Block22016.hpExp251831, ht := by decide },
  { original := ⟨22208, by norm_num⟩, p := 251833, hp := Block22016.hp251833, r := 9565, t := 63757, hrt := by decide, hc1 := Block22016.hc1251833, hpExp := Block22016.hpExp251833, ht := by decide },
  { original := ⟨22209, by norm_num⟩, p := 251861, hp := Block22016.hp251861, r := 63815, t := 120217, hrt := by decide, hc1 := Block22016.hc1251861, hpExp := Block22016.hpExp251861, ht := by decide },
  { original := ⟨22210, by norm_num⟩, p := 251887, hp := Block22016.hp251887, r := 104366, t := 220613, hrt := by decide, hc1 := Block22016.hc1251887, hpExp := Block22016.hpExp251887, ht := by decide },
  { original := ⟨22211, by norm_num⟩, p := 251893, hp := Block22016.hp251893, r := 236102, t := 14298, hrt := by decide, hc1 := Block22016.hc1251893, hpExp := Block22016.hpExp251893, ht := by decide },
  { original := ⟨22212, by norm_num⟩, p := 251903, hp := Block22016.hp251903, r := 45175, t := 13251, hrt := by decide, hc1 := Block22016.hc1251903, hpExp := Block22016.hpExp251903, ht := by decide },
  { original := ⟨22213, by norm_num⟩, p := 251917, hp := Block22016.hp251917, r := 49825, t := 244896, hrt := by decide, hc1 := Block22016.hc1251917, hpExp := Block22016.hpExp251917, ht := by decide },
  { original := ⟨22214, by norm_num⟩, p := 251917, hp := Block22016.hp251917, r := 100284, t := 146789, hrt := by decide, hc1 := Block22016.hc1251917, hpExp := Block22016.hpExp251917, ht := by decide },
  { original := ⟨22215, by norm_num⟩, p := 251917, hp := Block22016.hp251917, r := 233640, t := 112149, hrt := by decide, hc1 := Block22016.hc1251917, hpExp := Block22016.hpExp251917, ht := by decide },
  { original := ⟨22216, by norm_num⟩, p := 251939, hp := Block22016.hp251939, r := 197157, t := 155391, hrt := by decide, hc1 := Block22016.hc1251939, hpExp := Block22016.hpExp251939, ht := by decide },
  { original := ⟨22217, by norm_num⟩, p := 251941, hp := Block22016.hp251941, r := 111760, t := 236866, hrt := by decide, hc1 := Block22016.hc1251941, hpExp := Block22016.hpExp251941, ht := by decide },
  { original := ⟨22218, by norm_num⟩, p := 251969, hp := Block22016.hp251969, r := 151658, t := 157318, hrt := by decide, hc1 := Block22016.hc1251969, hpExp := Block22016.hpExp251969, ht := by decide },
  { original := ⟨22219, by norm_num⟩, p := 251971, hp := Block22016.hp251971, r := 197404, t := 240410, hrt := by decide, hc1 := Block22016.hc1251971, hpExp := Block22016.hpExp251971, ht := by decide },
  { original := ⟨22220, by norm_num⟩, p := 251983, hp := Block22016.hp251983, r := 155094, t := 169585, hrt := by decide, hc1 := Block22016.hc1251983, hpExp := Block22016.hpExp251983, ht := by decide },
  { original := ⟨22221, by norm_num⟩, p := 252013, hp := Block22016.hp252013, r := 80761, t := 130836, hrt := by decide, hc1 := Block22016.hc1252013, hpExp := Block22016.hpExp252013, ht := by decide },
  { original := ⟨22222, by norm_num⟩, p := 252013, hp := Block22016.hp252013, r := 204829, t := 183577, hrt := by decide, hc1 := Block22016.hc1252013, hpExp := Block22016.hpExp252013, ht := by decide },
  { original := ⟨22223, by norm_num⟩, p := 252013, hp := Block22016.hp252013, r := 227113, t := 189613, hrt := by decide, hc1 := Block22016.hc1252013, hpExp := Block22016.hpExp252013, ht := by decide },
  { original := ⟨22224, by norm_num⟩, p := 252017, hp := Block22016.hp252017, r := 48848, t := 45292, hrt := by decide, hc1 := Block22016.hc1252017, hpExp := Block22016.hpExp252017, ht := by decide },
  { original := ⟨22225, by norm_num⟩, p := 252029, hp := Block22016.hp252029, r := 5042, t := 67034, hrt := by decide, hc1 := Block22016.hc1252029, hpExp := Block22016.hpExp252029, ht := by decide },
  { original := ⟨22226, by norm_num⟩, p := 252037, hp := Block22016.hp252037, r := 97277, t := 25687, hrt := by decide, hc1 := Block22016.hc1252037, hpExp := Block22016.hpExp252037, ht := by decide },
  { original := ⟨22227, by norm_num⟩, p := 252079, hp := Block22016.hp252079, r := 27751, t := 71717, hrt := by decide, hc1 := Block22016.hc1252079, hpExp := Block22016.hpExp252079, ht := by decide },
  { original := ⟨22228, by norm_num⟩, p := 252101, hp := Block22016.hp252101, r := 233499, t := 123616, hrt := by decide, hc1 := Block22016.hc1252101, hpExp := Block22016.hpExp252101, ht := by decide },
  { original := ⟨22229, by norm_num⟩, p := 252139, hp := Block22016.hp252139, r := 71042, t := 77593, hrt := by decide, hc1 := Block22016.hc1252139, hpExp := Block22016.hpExp252139, ht := by decide },
  { original := ⟨22230, by norm_num⟩, p := 252143, hp := Block22016.hp252143, r := 159957, t := 61578, hrt := by decide, hc1 := Block22016.hc1252143, hpExp := Block22016.hpExp252143, ht := by decide },
  { original := ⟨22231, by norm_num⟩, p := 252151, hp := Block22016.hp252151, r := 28905, t := 213816, hrt := by decide, hc1 := Block22016.hc1252151, hpExp := Block22016.hpExp252151, ht := by decide },
  { original := ⟨22232, by norm_num⟩, p := 252157, hp := Block22016.hp252157, r := 134356, t := 194830, hrt := by decide, hc1 := Block22016.hc1252157, hpExp := Block22016.hpExp252157, ht := by decide },
  { original := ⟨22233, by norm_num⟩, p := 252181, hp := Block22016.hp252181, r := 70921, t := 234475, hrt := by decide, hc1 := Block22016.hc1252181, hpExp := Block22016.hpExp252181, ht := by decide },
  { original := ⟨22234, by norm_num⟩, p := 252193, hp := Block22016.hp252193, r := 4661, t := 23208, hrt := by decide, hc1 := Block22016.hc1252193, hpExp := Block22016.hpExp252193, ht := by decide },
  { original := ⟨22235, by norm_num⟩, p := 252233, hp := Block22016.hp252233, r := 7008, t := 11120, hrt := by decide, hc1 := Block22016.hc1252233, hpExp := Block22016.hpExp252233, ht := by decide },
  { original := ⟨22236, by norm_num⟩, p := 252233, hp := Block22016.hp252233, r := 77762, t := 208849, hrt := by decide, hc1 := Block22016.hc1252233, hpExp := Block22016.hpExp252233, ht := by decide },
  { original := ⟨22237, by norm_num⟩, p := 252233, hp := Block22016.hp252233, r := 235014, t := 32264, hrt := by decide, hc1 := Block22016.hc1252233, hpExp := Block22016.hpExp252233, ht := by decide },
  { original := ⟨22238, by norm_num⟩, p := 252253, hp := Block22016.hp252253, r := 171827, t := 49533, hrt := by decide, hc1 := Block22016.hc1252253, hpExp := Block22016.hpExp252253, ht := by decide },
  { original := ⟨22239, by norm_num⟩, p := 252293, hp := Block22016.hp252293, r := 102994, t := 60976, hrt := by decide, hc1 := Block22016.hc1252293, hpExp := Block22016.hpExp252293, ht := by decide },
  { original := ⟨22240, by norm_num⟩, p := 252313, hp := Block22016.hp252313, r := 29549, t := 151002, hrt := by decide, hc1 := Block22016.hc1252313, hpExp := Block22016.hpExp252313, ht := by decide },
  { original := ⟨22241, by norm_num⟩, p := 252323, hp := Block22016.hp252323, r := 81270, t := 66965, hrt := by decide, hc1 := Block22016.hc1252323, hpExp := Block22016.hpExp252323, ht := by decide },
  { original := ⟨22242, by norm_num⟩, p := 252341, hp := Block22016.hp252341, r := 30992, t := 63051, hrt := by decide, hc1 := Block22016.hc1252341, hpExp := Block22016.hpExp252341, ht := by decide },
  { original := ⟨22243, by norm_num⟩, p := 252359, hp := Block22016.hp252359, r := 31507, t := 230664, hrt := by decide, hc1 := Block22016.hc1252359, hpExp := Block22016.hpExp252359, ht := by decide },
  { original := ⟨22244, by norm_num⟩, p := 252359, hp := Block22016.hp252359, r := 98383, t := 119608, hrt := by decide, hc1 := Block22016.hc1252359, hpExp := Block22016.hpExp252359, ht := by decide },
  { original := ⟨22245, by norm_num⟩, p := 252359, hp := Block22016.hp252359, r := 246813, t := 154446, hrt := by decide, hc1 := Block22016.hc1252359, hpExp := Block22016.hpExp252359, ht := by decide },
  { original := ⟨22246, by norm_num⟩, p := 252383, hp := Block22016.hp252383, r := 246537, t := 199981, hrt := by decide, hc1 := Block22016.hc1252383, hpExp := Block22016.hpExp252383, ht := by decide },
  { original := ⟨22247, by norm_num⟩, p := 252391, hp := Block22016.hp252391, r := 37408, t := 121726, hrt := by decide, hc1 := Block22016.hc1252391, hpExp := Block22016.hpExp252391, ht := by decide },
  { original := ⟨22248, by norm_num⟩, p := 252391, hp := Block22016.hp252391, r := 92888, t := 185168, hrt := by decide, hc1 := Block22016.hc1252391, hpExp := Block22016.hpExp252391, ht := by decide },
  { original := ⟨22249, by norm_num⟩, p := 252391, hp := Block22016.hp252391, r := 136387, t := 197888, hrt := by decide, hc1 := Block22016.hc1252391, hpExp := Block22016.hpExp252391, ht := by decide },
  { original := ⟨22250, by norm_num⟩, p := 252409, hp := Block22016.hp252409, r := 137450, t := 32546, hrt := by decide, hc1 := Block22016.hc1252409, hpExp := Block22016.hpExp252409, ht := by decide },
  { original := ⟨22251, by norm_num⟩, p := 252419, hp := Block22016.hp252419, r := 176436, t := 38229, hrt := by decide, hc1 := Block22016.hc1252419, hpExp := Block22016.hpExp252419, ht := by decide },
  { original := ⟨22252, by norm_num⟩, p := 252449, hp := Block22016.hp252449, r := 19358, t := 120522, hrt := by decide, hc1 := Block22016.hc1252449, hpExp := Block22016.hpExp252449, ht := by decide },
  { original := ⟨22253, by norm_num⟩, p := 252457, hp := Block22016.hp252457, r := 70483, t := 41875, hrt := by decide, hc1 := Block22016.hc1252457, hpExp := Block22016.hpExp252457, ht := by decide },
  { original := ⟨22254, by norm_num⟩, p := 252463, hp := Block22016.hp252463, r := 22186, t := 180975, hrt := by decide, hc1 := Block22016.hc1252463, hpExp := Block22016.hpExp252463, ht := by decide },
  { original := ⟨22255, by norm_num⟩, p := 252481, hp := Block22016.hp252481, r := 228298, t := 15725, hrt := by decide, hc1 := Block22016.hc1252481, hpExp := Block22016.hpExp252481, ht := by decide },
  { original := ⟨22256, by norm_num⟩, p := 252559, hp := Block22016.hp252559, r := 9633, t := 34399, hrt := by decide, hc1 := Block22016.hc1252559, hpExp := Block22016.hpExp252559, ht := by decide },
  { original := ⟨22257, by norm_num⟩, p := 252559, hp := Block22016.hp252559, r := 83762, t := 35310, hrt := by decide, hc1 := Block22016.hc1252559, hpExp := Block22016.hpExp252559, ht := by decide },
  { original := ⟨22258, by norm_num⟩, p := 252559, hp := Block22016.hp252559, r := 137463, t := 182850, hrt := by decide, hc1 := Block22016.hc1252559, hpExp := Block22016.hpExp252559, ht := by decide },
  { original := ⟨22259, by norm_num⟩, p := 252583, hp := Block22016.hp252583, r := 10502, t := 58585, hrt := by decide, hc1 := Block22016.hc1252583, hpExp := Block22016.hpExp252583, ht := by decide },
  { original := ⟨22260, by norm_num⟩, p := 252589, hp := Block22016.hp252589, r := 100102, t := 58306, hrt := by decide, hc1 := Block22016.hc1252589, hpExp := Block22016.hpExp252589, ht := by decide },
  { original := ⟨22261, by norm_num⟩, p := 252611, hp := Block22016.hp252611, r := 113456, t := 216751, hrt := by decide, hc1 := Block22016.hc1252611, hpExp := Block22016.hpExp252611, ht := by decide },
  { original := ⟨22262, by norm_num⟩, p := 252641, hp := Block22016.hp252641, r := 190259, t := 201991, hrt := by decide, hc1 := Block22016.hc1252641, hpExp := Block22016.hpExp252641, ht := by decide },
  { original := ⟨22263, by norm_num⟩, p := 252667, hp := Block22016.hp252667, r := 249162, t := 236629, hrt := by decide, hc1 := Block22016.hc1252667, hpExp := Block22016.hpExp252667, ht := by decide },
  { original := ⟨22264, by norm_num⟩, p := 252691, hp := Block22016.hp252691, r := 102767, t := 21673, hrt := by decide, hc1 := Block22016.hc1252691, hpExp := Block22016.hpExp252691, ht := by decide },
  { original := ⟨22265, by norm_num⟩, p := 252713, hp := Block22016.hp252713, r := 29599, t := 192040, hrt := by decide, hc1 := Block22016.hc1252713, hpExp := Block22016.hpExp252713, ht := by decide },
  { original := ⟨22266, by norm_num⟩, p := 252727, hp := Block22016.hp252727, r := 123982, t := 249679, hrt := by decide, hc1 := Block22016.hc1252727, hpExp := Block22016.hpExp252727, ht := by decide },
  { original := ⟨22267, by norm_num⟩, p := 252731, hp := Block22016.hp252731, r := 6643, t := 126033, hrt := by decide, hc1 := Block22016.hc1252731, hpExp := Block22016.hpExp252731, ht := by decide },
  { original := ⟨22268, by norm_num⟩, p := 252737, hp := Block22016.hp252737, r := 92516, t := 144922, hrt := by decide, hc1 := Block22016.hc1252737, hpExp := Block22016.hpExp252737, ht := by decide },
  { original := ⟨22269, by norm_num⟩, p := 252761, hp := Block22016.hp252761, r := 41003, t := 60682, hrt := by decide, hc1 := Block22016.hc1252761, hpExp := Block22016.hpExp252761, ht := by decide },
  { original := ⟨22270, by norm_num⟩, p := 252767, hp := Block22016.hp252767, r := 165399, t := 60195, hrt := by decide, hc1 := Block22016.hc1252767, hpExp := Block22016.hpExp252767, ht := by decide },
  { original := ⟨22271, by norm_num⟩, p := 252817, hp := Block22016.hp252817, r := 166720, t := 18461, hrt := by decide, hc1 := Block22016.hc1252817, hpExp := Block22016.hpExp252817, ht := by decide },
  { original := ⟨22272, by norm_num⟩, p := 252823, hp := Block22016.hp252823, r := 252532, t := 49947, hrt := by decide, hc1 := Block22016.hc1252823, hpExp := Block22016.hpExp252823, ht := by decide },
  { original := ⟨22273, by norm_num⟩, p := 252829, hp := Block22016.hp252829, r := 98081, t := 204878, hrt := by decide, hc1 := Block22016.hc1252829, hpExp := Block22016.hpExp252829, ht := by decide },
  { original := ⟨22274, by norm_num⟩, p := 252869, hp := Block22016.hp252869, r := 30433, t := 32996, hrt := by decide, hc1 := Block22016.hc1252869, hpExp := Block22016.hpExp252869, ht := by decide },
  { original := ⟨22275, by norm_num⟩, p := 252877, hp := Block22016.hp252877, r := 138483, t := 154701, hrt := by decide, hc1 := Block22016.hc1252877, hpExp := Block22016.hpExp252877, ht := by decide },
  { original := ⟨22276, by norm_num⟩, p := 252881, hp := Block22016.hp252881, r := 174484, t := 59203, hrt := by decide, hc1 := Block22016.hc1252881, hpExp := Block22016.hpExp252881, ht := by decide },
  { original := ⟨22277, by norm_num⟩, p := 252887, hp := Block22016.hp252887, r := 106141, t := 193679, hrt := by decide, hc1 := Block22016.hc1252887, hpExp := Block22016.hpExp252887, ht := by decide },
  { original := ⟨22278, by norm_num⟩, p := 252887, hp := Block22016.hp252887, r := 133071, t := 91637, hrt := by decide, hc1 := Block22016.hc1252887, hpExp := Block22016.hpExp252887, ht := by decide },
  { original := ⟨22279, by norm_num⟩, p := 252887, hp := Block22016.hp252887, r := 179766, t := 220458, hrt := by decide, hc1 := Block22016.hc1252887, hpExp := Block22016.hpExp252887, ht := by decide },
  { original := ⟨22280, by norm_num⟩, p := 252893, hp := Block22016.hp252893, r := 85099, t := 116364, hrt := by decide, hc1 := Block22016.hc1252893, hpExp := Block22016.hpExp252893, ht := by decide },
  { original := ⟨22281, by norm_num⟩, p := 252899, hp := Block22016.hp252899, r := 169358, t := 37086, hrt := by decide, hc1 := Block22016.hc1252899, hpExp := Block22016.hpExp252899, ht := by decide },
  { original := ⟨22282, by norm_num⟩, p := 252911, hp := Block22016.hp252911, r := 164671, t := 144842, hrt := by decide, hc1 := Block22016.hc1252911, hpExp := Block22016.hpExp252911, ht := by decide },
  { original := ⟨22283, by norm_num⟩, p := 252913, hp := Block22016.hp252913, r := 15472, t := 202077, hrt := by decide, hc1 := Block22016.hc1252913, hpExp := Block22016.hpExp252913, ht := by decide },
  { original := ⟨22284, by norm_num⟩, p := 252919, hp := Block22016.hp252919, r := 47559, t := 234185, hrt := by decide, hc1 := Block22016.hc1252919, hpExp := Block22016.hpExp252919, ht := by decide },
  { original := ⟨22285, by norm_num⟩, p := 252919, hp := Block22016.hp252919, r := 88002, t := 153879, hrt := by decide, hc1 := Block22016.hc1252919, hpExp := Block22016.hpExp252919, ht := by decide },
  { original := ⟨22286, by norm_num⟩, p := 252919, hp := Block22016.hp252919, r := 130023, t := 117774, hrt := by decide, hc1 := Block22016.hc1252919, hpExp := Block22016.hpExp252919, ht := by decide },
  { original := ⟨22287, by norm_num⟩, p := 252949, hp := Block22016.hp252949, r := 173284, t := 50517, hrt := by decide, hc1 := Block22016.hc1252949, hpExp := Block22016.hpExp252949, ht := by decide },
  { original := ⟨22288, by norm_num⟩, p := 252971, hp := Block22016.hp252971, r := 232562, t := 123347, hrt := by decide, hc1 := Block22016.hc1252971, hpExp := Block22016.hpExp252971, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime22016 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert22016 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert22016_original : CertSeq 22016 cert22016 := by intro i; fin_cases i <;> rfl

theorem cert22016_rawRoot (i : Fin 256) : rawEval (cert22016 i).p (cert22016 i).r = 0 := by
  exact cert_rawRoot (cert22016 i)

@[simp] theorem prime22016_absNorm (i : Fin 256) :
    (prime22016 i).asIdeal.absNorm = (cert22016 i).p := by
  simp [prime22016]

@[simp] theorem prime22016_inertiaDeg (i : Fin 256) :
    (prime22016 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime22016]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert22016_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert22016_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime22016_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime22016_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
