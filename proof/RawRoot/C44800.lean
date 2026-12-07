import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block44800
theorem hp543911 : Nat.Prime 543911 := by norm_num
theorem hc1543911 : (K28Cubic.c1 : ZMod 543911) ≠ 0 := by decide
theorem hpExp543911 : ¬ 543911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543929 : Nat.Prime 543929 := by norm_num
theorem hc1543929 : (K28Cubic.c1 : ZMod 543929) ≠ 0 := by decide
theorem hpExp543929 : ¬ 543929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543967 : Nat.Prime 543967 := by norm_num
theorem hc1543967 : (K28Cubic.c1 : ZMod 543967) ≠ 0 := by decide
theorem hpExp543967 : ¬ 543967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543971 : Nat.Prime 543971 := by norm_num
theorem hc1543971 : (K28Cubic.c1 : ZMod 543971) ≠ 0 := by decide
theorem hpExp543971 : ¬ 543971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp543997 : Nat.Prime 543997 := by norm_num
theorem hc1543997 : (K28Cubic.c1 : ZMod 543997) ≠ 0 := by decide
theorem hpExp543997 : ¬ 543997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 543997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544001 : Nat.Prime 544001 := by norm_num
theorem hc1544001 : (K28Cubic.c1 : ZMod 544001) ≠ 0 := by decide
theorem hpExp544001 : ¬ 544001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544007 : Nat.Prime 544007 := by norm_num
theorem hc1544007 : (K28Cubic.c1 : ZMod 544007) ≠ 0 := by decide
theorem hpExp544007 : ¬ 544007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544009 : Nat.Prime 544009 := by norm_num
theorem hc1544009 : (K28Cubic.c1 : ZMod 544009) ≠ 0 := by decide
theorem hpExp544009 : ¬ 544009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544021 : Nat.Prime 544021 := by norm_num
theorem hc1544021 : (K28Cubic.c1 : ZMod 544021) ≠ 0 := by decide
theorem hpExp544021 : ¬ 544021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544031 : Nat.Prime 544031 := by norm_num
theorem hc1544031 : (K28Cubic.c1 : ZMod 544031) ≠ 0 := by decide
theorem hpExp544031 : ¬ 544031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544109 : Nat.Prime 544109 := by norm_num
theorem hc1544109 : (K28Cubic.c1 : ZMod 544109) ≠ 0 := by decide
theorem hpExp544109 : ¬ 544109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544129 : Nat.Prime 544129 := by norm_num
theorem hc1544129 : (K28Cubic.c1 : ZMod 544129) ≠ 0 := by decide
theorem hpExp544129 : ¬ 544129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544133 : Nat.Prime 544133 := by norm_num
theorem hc1544133 : (K28Cubic.c1 : ZMod 544133) ≠ 0 := by decide
theorem hpExp544133 : ¬ 544133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544139 : Nat.Prime 544139 := by norm_num
theorem hc1544139 : (K28Cubic.c1 : ZMod 544139) ≠ 0 := by decide
theorem hpExp544139 : ¬ 544139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544171 : Nat.Prime 544171 := by norm_num
theorem hc1544171 : (K28Cubic.c1 : ZMod 544171) ≠ 0 := by decide
theorem hpExp544171 : ¬ 544171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544177 : Nat.Prime 544177 := by norm_num
theorem hc1544177 : (K28Cubic.c1 : ZMod 544177) ≠ 0 := by decide
theorem hpExp544177 : ¬ 544177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544183 : Nat.Prime 544183 := by norm_num
theorem hc1544183 : (K28Cubic.c1 : ZMod 544183) ≠ 0 := by decide
theorem hpExp544183 : ¬ 544183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544199 : Nat.Prime 544199 := by norm_num
theorem hc1544199 : (K28Cubic.c1 : ZMod 544199) ≠ 0 := by decide
theorem hpExp544199 : ¬ 544199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544259 : Nat.Prime 544259 := by norm_num
theorem hc1544259 : (K28Cubic.c1 : ZMod 544259) ≠ 0 := by decide
theorem hpExp544259 : ¬ 544259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544277 : Nat.Prime 544277 := by norm_num
theorem hc1544277 : (K28Cubic.c1 : ZMod 544277) ≠ 0 := by decide
theorem hpExp544277 : ¬ 544277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544279 : Nat.Prime 544279 := by norm_num
theorem hc1544279 : (K28Cubic.c1 : ZMod 544279) ≠ 0 := by decide
theorem hpExp544279 : ¬ 544279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544429 : Nat.Prime 544429 := by norm_num
theorem hc1544429 : (K28Cubic.c1 : ZMod 544429) ≠ 0 := by decide
theorem hpExp544429 : ¬ 544429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544471 : Nat.Prime 544471 := by norm_num
theorem hc1544471 : (K28Cubic.c1 : ZMod 544471) ≠ 0 := by decide
theorem hpExp544471 : ¬ 544471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544477 : Nat.Prime 544477 := by norm_num
theorem hc1544477 : (K28Cubic.c1 : ZMod 544477) ≠ 0 := by decide
theorem hpExp544477 : ¬ 544477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544487 : Nat.Prime 544487 := by norm_num
theorem hc1544487 : (K28Cubic.c1 : ZMod 544487) ≠ 0 := by decide
theorem hpExp544487 : ¬ 544487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544513 : Nat.Prime 544513 := by norm_num
theorem hc1544513 : (K28Cubic.c1 : ZMod 544513) ≠ 0 := by decide
theorem hpExp544513 : ¬ 544513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544517 : Nat.Prime 544517 := by norm_num
theorem hc1544517 : (K28Cubic.c1 : ZMod 544517) ≠ 0 := by decide
theorem hpExp544517 : ¬ 544517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544543 : Nat.Prime 544543 := by norm_num
theorem hc1544543 : (K28Cubic.c1 : ZMod 544543) ≠ 0 := by decide
theorem hpExp544543 : ¬ 544543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544549 : Nat.Prime 544549 := by norm_num
theorem hc1544549 : (K28Cubic.c1 : ZMod 544549) ≠ 0 := by decide
theorem hpExp544549 : ¬ 544549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544613 : Nat.Prime 544613 := by norm_num
theorem hc1544613 : (K28Cubic.c1 : ZMod 544613) ≠ 0 := by decide
theorem hpExp544613 : ¬ 544613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544627 : Nat.Prime 544627 := by norm_num
theorem hc1544627 : (K28Cubic.c1 : ZMod 544627) ≠ 0 := by decide
theorem hpExp544627 : ¬ 544627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544631 : Nat.Prime 544631 := by norm_num
theorem hc1544631 : (K28Cubic.c1 : ZMod 544631) ≠ 0 := by decide
theorem hpExp544631 : ¬ 544631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544667 : Nat.Prime 544667 := by norm_num
theorem hc1544667 : (K28Cubic.c1 : ZMod 544667) ≠ 0 := by decide
theorem hpExp544667 : ¬ 544667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544699 : Nat.Prime 544699 := by norm_num
theorem hc1544699 : (K28Cubic.c1 : ZMod 544699) ≠ 0 := by decide
theorem hpExp544699 : ¬ 544699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544717 : Nat.Prime 544717 := by norm_num
theorem hc1544717 : (K28Cubic.c1 : ZMod 544717) ≠ 0 := by decide
theorem hpExp544717 : ¬ 544717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544721 : Nat.Prime 544721 := by norm_num
theorem hc1544721 : (K28Cubic.c1 : ZMod 544721) ≠ 0 := by decide
theorem hpExp544721 : ¬ 544721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544723 : Nat.Prime 544723 := by norm_num
theorem hc1544723 : (K28Cubic.c1 : ZMod 544723) ≠ 0 := by decide
theorem hpExp544723 : ¬ 544723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544727 : Nat.Prime 544727 := by norm_num
theorem hc1544727 : (K28Cubic.c1 : ZMod 544727) ≠ 0 := by decide
theorem hpExp544727 : ¬ 544727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544759 : Nat.Prime 544759 := by norm_num
theorem hc1544759 : (K28Cubic.c1 : ZMod 544759) ≠ 0 := by decide
theorem hpExp544759 : ¬ 544759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544771 : Nat.Prime 544771 := by norm_num
theorem hc1544771 : (K28Cubic.c1 : ZMod 544771) ≠ 0 := by decide
theorem hpExp544771 : ¬ 544771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544793 : Nat.Prime 544793 := by norm_num
theorem hc1544793 : (K28Cubic.c1 : ZMod 544793) ≠ 0 := by decide
theorem hpExp544793 : ¬ 544793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544837 : Nat.Prime 544837 := by norm_num
theorem hc1544837 : (K28Cubic.c1 : ZMod 544837) ≠ 0 := by decide
theorem hpExp544837 : ¬ 544837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544861 : Nat.Prime 544861 := by norm_num
theorem hc1544861 : (K28Cubic.c1 : ZMod 544861) ≠ 0 := by decide
theorem hpExp544861 : ¬ 544861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544879 : Nat.Prime 544879 := by norm_num
theorem hc1544879 : (K28Cubic.c1 : ZMod 544879) ≠ 0 := by decide
theorem hpExp544879 : ¬ 544879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544883 : Nat.Prime 544883 := by norm_num
theorem hc1544883 : (K28Cubic.c1 : ZMod 544883) ≠ 0 := by decide
theorem hpExp544883 : ¬ 544883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544889 : Nat.Prime 544889 := by norm_num
theorem hc1544889 : (K28Cubic.c1 : ZMod 544889) ≠ 0 := by decide
theorem hpExp544889 : ¬ 544889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544897 : Nat.Prime 544897 := by norm_num
theorem hc1544897 : (K28Cubic.c1 : ZMod 544897) ≠ 0 := by decide
theorem hpExp544897 : ¬ 544897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544903 : Nat.Prime 544903 := by norm_num
theorem hc1544903 : (K28Cubic.c1 : ZMod 544903) ≠ 0 := by decide
theorem hpExp544903 : ¬ 544903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544919 : Nat.Prime 544919 := by norm_num
theorem hc1544919 : (K28Cubic.c1 : ZMod 544919) ≠ 0 := by decide
theorem hpExp544919 : ¬ 544919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544927 : Nat.Prime 544927 := by norm_num
theorem hc1544927 : (K28Cubic.c1 : ZMod 544927) ≠ 0 := by decide
theorem hpExp544927 : ¬ 544927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544937 : Nat.Prime 544937 := by norm_num
theorem hc1544937 : (K28Cubic.c1 : ZMod 544937) ≠ 0 := by decide
theorem hpExp544937 : ¬ 544937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544961 : Nat.Prime 544961 := by norm_num
theorem hc1544961 : (K28Cubic.c1 : ZMod 544961) ≠ 0 := by decide
theorem hpExp544961 : ¬ 544961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp544979 : Nat.Prime 544979 := by norm_num
theorem hc1544979 : (K28Cubic.c1 : ZMod 544979) ≠ 0 := by decide
theorem hpExp544979 : ¬ 544979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 544979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545023 : Nat.Prime 545023 := by norm_num
theorem hc1545023 : (K28Cubic.c1 : ZMod 545023) ≠ 0 := by decide
theorem hpExp545023 : ¬ 545023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545063 : Nat.Prime 545063 := by norm_num
theorem hc1545063 : (K28Cubic.c1 : ZMod 545063) ≠ 0 := by decide
theorem hpExp545063 : ¬ 545063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545087 : Nat.Prime 545087 := by norm_num
theorem hc1545087 : (K28Cubic.c1 : ZMod 545087) ≠ 0 := by decide
theorem hpExp545087 : ¬ 545087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545093 : Nat.Prime 545093 := by norm_num
theorem hc1545093 : (K28Cubic.c1 : ZMod 545093) ≠ 0 := by decide
theorem hpExp545093 : ¬ 545093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545131 : Nat.Prime 545131 := by norm_num
theorem hc1545131 : (K28Cubic.c1 : ZMod 545131) ≠ 0 := by decide
theorem hpExp545131 : ¬ 545131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545141 : Nat.Prime 545141 := by norm_num
theorem hc1545141 : (K28Cubic.c1 : ZMod 545141) ≠ 0 := by decide
theorem hpExp545141 : ¬ 545141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545143 : Nat.Prime 545143 := by norm_num
theorem hc1545143 : (K28Cubic.c1 : ZMod 545143) ≠ 0 := by decide
theorem hpExp545143 : ¬ 545143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545161 : Nat.Prime 545161 := by norm_num
theorem hc1545161 : (K28Cubic.c1 : ZMod 545161) ≠ 0 := by decide
theorem hpExp545161 : ¬ 545161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545189 : Nat.Prime 545189 := by norm_num
theorem hc1545189 : (K28Cubic.c1 : ZMod 545189) ≠ 0 := by decide
theorem hpExp545189 : ¬ 545189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545203 : Nat.Prime 545203 := by norm_num
theorem hc1545203 : (K28Cubic.c1 : ZMod 545203) ≠ 0 := by decide
theorem hpExp545203 : ¬ 545203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545213 : Nat.Prime 545213 := by norm_num
theorem hc1545213 : (K28Cubic.c1 : ZMod 545213) ≠ 0 := by decide
theorem hpExp545213 : ¬ 545213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545257 : Nat.Prime 545257 := by norm_num
theorem hc1545257 : (K28Cubic.c1 : ZMod 545257) ≠ 0 := by decide
theorem hpExp545257 : ¬ 545257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545267 : Nat.Prime 545267 := by norm_num
theorem hc1545267 : (K28Cubic.c1 : ZMod 545267) ≠ 0 := by decide
theorem hpExp545267 : ¬ 545267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545291 : Nat.Prime 545291 := by norm_num
theorem hc1545291 : (K28Cubic.c1 : ZMod 545291) ≠ 0 := by decide
theorem hpExp545291 : ¬ 545291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545387 : Nat.Prime 545387 := by norm_num
theorem hc1545387 : (K28Cubic.c1 : ZMod 545387) ≠ 0 := by decide
theorem hpExp545387 : ¬ 545387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545449 : Nat.Prime 545449 := by norm_num
theorem hc1545449 : (K28Cubic.c1 : ZMod 545449) ≠ 0 := by decide
theorem hpExp545449 : ¬ 545449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545473 : Nat.Prime 545473 := by norm_num
theorem hc1545473 : (K28Cubic.c1 : ZMod 545473) ≠ 0 := by decide
theorem hpExp545473 : ¬ 545473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545483 : Nat.Prime 545483 := by norm_num
theorem hc1545483 : (K28Cubic.c1 : ZMod 545483) ≠ 0 := by decide
theorem hpExp545483 : ¬ 545483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545521 : Nat.Prime 545521 := by norm_num
theorem hc1545521 : (K28Cubic.c1 : ZMod 545521) ≠ 0 := by decide
theorem hpExp545521 : ¬ 545521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545527 : Nat.Prime 545527 := by norm_num
theorem hc1545527 : (K28Cubic.c1 : ZMod 545527) ≠ 0 := by decide
theorem hpExp545527 : ¬ 545527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545533 : Nat.Prime 545533 := by norm_num
theorem hc1545533 : (K28Cubic.c1 : ZMod 545533) ≠ 0 := by decide
theorem hpExp545533 : ¬ 545533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545549 : Nat.Prime 545549 := by norm_num
theorem hc1545549 : (K28Cubic.c1 : ZMod 545549) ≠ 0 := by decide
theorem hpExp545549 : ¬ 545549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545599 : Nat.Prime 545599 := by norm_num
theorem hc1545599 : (K28Cubic.c1 : ZMod 545599) ≠ 0 := by decide
theorem hpExp545599 : ¬ 545599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545609 : Nat.Prime 545609 := by norm_num
theorem hc1545609 : (K28Cubic.c1 : ZMod 545609) ≠ 0 := by decide
theorem hpExp545609 : ¬ 545609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545617 : Nat.Prime 545617 := by norm_num
theorem hc1545617 : (K28Cubic.c1 : ZMod 545617) ≠ 0 := by decide
theorem hpExp545617 : ¬ 545617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545641 : Nat.Prime 545641 := by norm_num
theorem hc1545641 : (K28Cubic.c1 : ZMod 545641) ≠ 0 := by decide
theorem hpExp545641 : ¬ 545641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545647 : Nat.Prime 545647 := by norm_num
theorem hc1545647 : (K28Cubic.c1 : ZMod 545647) ≠ 0 := by decide
theorem hpExp545647 : ¬ 545647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545651 : Nat.Prime 545651 := by norm_num
theorem hc1545651 : (K28Cubic.c1 : ZMod 545651) ≠ 0 := by decide
theorem hpExp545651 : ¬ 545651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545663 : Nat.Prime 545663 := by norm_num
theorem hc1545663 : (K28Cubic.c1 : ZMod 545663) ≠ 0 := by decide
theorem hpExp545663 : ¬ 545663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545711 : Nat.Prime 545711 := by norm_num
theorem hc1545711 : (K28Cubic.c1 : ZMod 545711) ≠ 0 := by decide
theorem hpExp545711 : ¬ 545711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545731 : Nat.Prime 545731 := by norm_num
theorem hc1545731 : (K28Cubic.c1 : ZMod 545731) ≠ 0 := by decide
theorem hpExp545731 : ¬ 545731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545747 : Nat.Prime 545747 := by norm_num
theorem hc1545747 : (K28Cubic.c1 : ZMod 545747) ≠ 0 := by decide
theorem hpExp545747 : ¬ 545747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545759 : Nat.Prime 545759 := by norm_num
theorem hc1545759 : (K28Cubic.c1 : ZMod 545759) ≠ 0 := by decide
theorem hpExp545759 : ¬ 545759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545791 : Nat.Prime 545791 := by norm_num
theorem hc1545791 : (K28Cubic.c1 : ZMod 545791) ≠ 0 := by decide
theorem hpExp545791 : ¬ 545791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545893 : Nat.Prime 545893 := by norm_num
theorem hc1545893 : (K28Cubic.c1 : ZMod 545893) ≠ 0 := by decide
theorem hpExp545893 : ¬ 545893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545899 : Nat.Prime 545899 := by norm_num
theorem hc1545899 : (K28Cubic.c1 : ZMod 545899) ≠ 0 := by decide
theorem hpExp545899 : ¬ 545899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545911 : Nat.Prime 545911 := by norm_num
theorem hc1545911 : (K28Cubic.c1 : ZMod 545911) ≠ 0 := by decide
theorem hpExp545911 : ¬ 545911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545917 : Nat.Prime 545917 := by norm_num
theorem hc1545917 : (K28Cubic.c1 : ZMod 545917) ≠ 0 := by decide
theorem hpExp545917 : ¬ 545917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545933 : Nat.Prime 545933 := by norm_num
theorem hc1545933 : (K28Cubic.c1 : ZMod 545933) ≠ 0 := by decide
theorem hpExp545933 : ¬ 545933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545947 : Nat.Prime 545947 := by norm_num
theorem hc1545947 : (K28Cubic.c1 : ZMod 545947) ≠ 0 := by decide
theorem hpExp545947 : ¬ 545947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp545959 : Nat.Prime 545959 := by norm_num
theorem hc1545959 : (K28Cubic.c1 : ZMod 545959) ≠ 0 := by decide
theorem hpExp545959 : ¬ 545959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 545959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546001 : Nat.Prime 546001 := by norm_num
theorem hc1546001 : (K28Cubic.c1 : ZMod 546001) ≠ 0 := by decide
theorem hpExp546001 : ¬ 546001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546017 : Nat.Prime 546017 := by norm_num
theorem hc1546017 : (K28Cubic.c1 : ZMod 546017) ≠ 0 := by decide
theorem hpExp546017 : ¬ 546017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546031 : Nat.Prime 546031 := by norm_num
theorem hc1546031 : (K28Cubic.c1 : ZMod 546031) ≠ 0 := by decide
theorem hpExp546031 : ¬ 546031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546067 : Nat.Prime 546067 := by norm_num
theorem hc1546067 : (K28Cubic.c1 : ZMod 546067) ≠ 0 := by decide
theorem hpExp546067 : ¬ 546067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546071 : Nat.Prime 546071 := by norm_num
theorem hc1546071 : (K28Cubic.c1 : ZMod 546071) ≠ 0 := by decide
theorem hpExp546071 : ¬ 546071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546097 : Nat.Prime 546097 := by norm_num
theorem hc1546097 : (K28Cubic.c1 : ZMod 546097) ≠ 0 := by decide
theorem hpExp546097 : ¬ 546097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546101 : Nat.Prime 546101 := by norm_num
theorem hc1546101 : (K28Cubic.c1 : ZMod 546101) ≠ 0 := by decide
theorem hpExp546101 : ¬ 546101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546137 : Nat.Prime 546137 := by norm_num
theorem hc1546137 : (K28Cubic.c1 : ZMod 546137) ≠ 0 := by decide
theorem hpExp546137 : ¬ 546137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546149 : Nat.Prime 546149 := by norm_num
theorem hc1546149 : (K28Cubic.c1 : ZMod 546149) ≠ 0 := by decide
theorem hpExp546149 : ¬ 546149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546151 : Nat.Prime 546151 := by norm_num
theorem hc1546151 : (K28Cubic.c1 : ZMod 546151) ≠ 0 := by decide
theorem hpExp546151 : ¬ 546151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546173 : Nat.Prime 546173 := by norm_num
theorem hc1546173 : (K28Cubic.c1 : ZMod 546173) ≠ 0 := by decide
theorem hpExp546173 : ¬ 546173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546179 : Nat.Prime 546179 := by norm_num
theorem hc1546179 : (K28Cubic.c1 : ZMod 546179) ≠ 0 := by decide
theorem hpExp546179 : ¬ 546179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546197 : Nat.Prime 546197 := by norm_num
theorem hc1546197 : (K28Cubic.c1 : ZMod 546197) ≠ 0 := by decide
theorem hpExp546197 : ¬ 546197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546211 : Nat.Prime 546211 := by norm_num
theorem hc1546211 : (K28Cubic.c1 : ZMod 546211) ≠ 0 := by decide
theorem hpExp546211 : ¬ 546211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546233 : Nat.Prime 546233 := by norm_num
theorem hc1546233 : (K28Cubic.c1 : ZMod 546233) ≠ 0 := by decide
theorem hpExp546233 : ¬ 546233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546253 : Nat.Prime 546253 := by norm_num
theorem hc1546253 : (K28Cubic.c1 : ZMod 546253) ≠ 0 := by decide
theorem hpExp546253 : ¬ 546253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546263 : Nat.Prime 546263 := by norm_num
theorem hc1546263 : (K28Cubic.c1 : ZMod 546263) ≠ 0 := by decide
theorem hpExp546263 : ¬ 546263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546283 : Nat.Prime 546283 := by norm_num
theorem hc1546283 : (K28Cubic.c1 : ZMod 546283) ≠ 0 := by decide
theorem hpExp546283 : ¬ 546283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546289 : Nat.Prime 546289 := by norm_num
theorem hc1546289 : (K28Cubic.c1 : ZMod 546289) ≠ 0 := by decide
theorem hpExp546289 : ¬ 546289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546317 : Nat.Prime 546317 := by norm_num
theorem hc1546317 : (K28Cubic.c1 : ZMod 546317) ≠ 0 := by decide
theorem hpExp546317 : ¬ 546317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546323 : Nat.Prime 546323 := by norm_num
theorem hc1546323 : (K28Cubic.c1 : ZMod 546323) ≠ 0 := by decide
theorem hpExp546323 : ¬ 546323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546349 : Nat.Prime 546349 := by norm_num
theorem hc1546349 : (K28Cubic.c1 : ZMod 546349) ≠ 0 := by decide
theorem hpExp546349 : ¬ 546349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546353 : Nat.Prime 546353 := by norm_num
theorem hc1546353 : (K28Cubic.c1 : ZMod 546353) ≠ 0 := by decide
theorem hpExp546353 : ¬ 546353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546361 : Nat.Prime 546361 := by norm_num
theorem hc1546361 : (K28Cubic.c1 : ZMod 546361) ≠ 0 := by decide
theorem hpExp546361 : ¬ 546361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546367 : Nat.Prime 546367 := by norm_num
theorem hc1546367 : (K28Cubic.c1 : ZMod 546367) ≠ 0 := by decide
theorem hpExp546367 : ¬ 546367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546373 : Nat.Prime 546373 := by norm_num
theorem hc1546373 : (K28Cubic.c1 : ZMod 546373) ≠ 0 := by decide
theorem hpExp546373 : ¬ 546373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546391 : Nat.Prime 546391 := by norm_num
theorem hc1546391 : (K28Cubic.c1 : ZMod 546391) ≠ 0 := by decide
theorem hpExp546391 : ¬ 546391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546479 : Nat.Prime 546479 := by norm_num
theorem hc1546479 : (K28Cubic.c1 : ZMod 546479) ≠ 0 := by decide
theorem hpExp546479 : ¬ 546479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546547 : Nat.Prime 546547 := by norm_num
theorem hc1546547 : (K28Cubic.c1 : ZMod 546547) ≠ 0 := by decide
theorem hpExp546547 : ¬ 546547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546569 : Nat.Prime 546569 := by norm_num
theorem hc1546569 : (K28Cubic.c1 : ZMod 546569) ≠ 0 := by decide
theorem hpExp546569 : ¬ 546569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546583 : Nat.Prime 546583 := by norm_num
theorem hc1546583 : (K28Cubic.c1 : ZMod 546583) ≠ 0 := by decide
theorem hpExp546583 : ¬ 546583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546599 : Nat.Prime 546599 := by norm_num
theorem hc1546599 : (K28Cubic.c1 : ZMod 546599) ≠ 0 := by decide
theorem hpExp546599 : ¬ 546599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546613 : Nat.Prime 546613 := by norm_num
theorem hc1546613 : (K28Cubic.c1 : ZMod 546613) ≠ 0 := by decide
theorem hpExp546613 : ¬ 546613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546619 : Nat.Prime 546619 := by norm_num
theorem hc1546619 : (K28Cubic.c1 : ZMod 546619) ≠ 0 := by decide
theorem hpExp546619 : ¬ 546619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546677 : Nat.Prime 546677 := by norm_num
theorem hc1546677 : (K28Cubic.c1 : ZMod 546677) ≠ 0 := by decide
theorem hpExp546677 : ¬ 546677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546683 : Nat.Prime 546683 := by norm_num
theorem hc1546683 : (K28Cubic.c1 : ZMod 546683) ≠ 0 := by decide
theorem hpExp546683 : ¬ 546683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546691 : Nat.Prime 546691 := by norm_num
theorem hc1546691 : (K28Cubic.c1 : ZMod 546691) ≠ 0 := by decide
theorem hpExp546691 : ¬ 546691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546709 : Nat.Prime 546709 := by norm_num
theorem hc1546709 : (K28Cubic.c1 : ZMod 546709) ≠ 0 := by decide
theorem hpExp546709 : ¬ 546709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546719 : Nat.Prime 546719 := by norm_num
theorem hc1546719 : (K28Cubic.c1 : ZMod 546719) ≠ 0 := by decide
theorem hpExp546719 : ¬ 546719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546731 : Nat.Prime 546731 := by norm_num
theorem hc1546731 : (K28Cubic.c1 : ZMod 546731) ≠ 0 := by decide
theorem hpExp546731 : ¬ 546731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546739 : Nat.Prime 546739 := by norm_num
theorem hc1546739 : (K28Cubic.c1 : ZMod 546739) ≠ 0 := by decide
theorem hpExp546739 : ¬ 546739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546863 : Nat.Prime 546863 := by norm_num
theorem hc1546863 : (K28Cubic.c1 : ZMod 546863) ≠ 0 := by decide
theorem hpExp546863 : ¬ 546863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546947 : Nat.Prime 546947 := by norm_num
theorem hc1546947 : (K28Cubic.c1 : ZMod 546947) ≠ 0 := by decide
theorem hpExp546947 : ¬ 546947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546961 : Nat.Prime 546961 := by norm_num
theorem hc1546961 : (K28Cubic.c1 : ZMod 546961) ≠ 0 := by decide
theorem hpExp546961 : ¬ 546961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp546977 : Nat.Prime 546977 := by norm_num
theorem hc1546977 : (K28Cubic.c1 : ZMod 546977) ≠ 0 := by decide
theorem hpExp546977 : ¬ 546977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 546977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547007 : Nat.Prime 547007 := by norm_num
theorem hc1547007 : (K28Cubic.c1 : ZMod 547007) ≠ 0 := by decide
theorem hpExp547007 : ¬ 547007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547021 : Nat.Prime 547021 := by norm_num
theorem hc1547021 : (K28Cubic.c1 : ZMod 547021) ≠ 0 := by decide
theorem hpExp547021 : ¬ 547021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547061 : Nat.Prime 547061 := by norm_num
theorem hc1547061 : (K28Cubic.c1 : ZMod 547061) ≠ 0 := by decide
theorem hpExp547061 : ¬ 547061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547093 : Nat.Prime 547093 := by norm_num
theorem hc1547093 : (K28Cubic.c1 : ZMod 547093) ≠ 0 := by decide
theorem hpExp547093 : ¬ 547093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547097 : Nat.Prime 547097 := by norm_num
theorem hc1547097 : (K28Cubic.c1 : ZMod 547097) ≠ 0 := by decide
theorem hpExp547097 : ¬ 547097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547103 : Nat.Prime 547103 := by norm_num
theorem hc1547103 : (K28Cubic.c1 : ZMod 547103) ≠ 0 := by decide
theorem hpExp547103 : ¬ 547103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547133 : Nat.Prime 547133 := by norm_num
theorem hc1547133 : (K28Cubic.c1 : ZMod 547133) ≠ 0 := by decide
theorem hpExp547133 : ¬ 547133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547171 : Nat.Prime 547171 := by norm_num
theorem hc1547171 : (K28Cubic.c1 : ZMod 547171) ≠ 0 := by decide
theorem hpExp547171 : ¬ 547171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547223 : Nat.Prime 547223 := by norm_num
theorem hc1547223 : (K28Cubic.c1 : ZMod 547223) ≠ 0 := by decide
theorem hpExp547223 : ¬ 547223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547229 : Nat.Prime 547229 := by norm_num
theorem hc1547229 : (K28Cubic.c1 : ZMod 547229) ≠ 0 := by decide
theorem hpExp547229 : ¬ 547229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547237 : Nat.Prime 547237 := by norm_num
theorem hc1547237 : (K28Cubic.c1 : ZMod 547237) ≠ 0 := by decide
theorem hpExp547237 : ¬ 547237 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547237 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547249 : Nat.Prime 547249 := by norm_num
theorem hc1547249 : (K28Cubic.c1 : ZMod 547249) ≠ 0 := by decide
theorem hpExp547249 : ¬ 547249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547271 : Nat.Prime 547271 := by norm_num
theorem hc1547271 : (K28Cubic.c1 : ZMod 547271) ≠ 0 := by decide
theorem hpExp547271 : ¬ 547271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547291 : Nat.Prime 547291 := by norm_num
theorem hc1547291 : (K28Cubic.c1 : ZMod 547291) ≠ 0 := by decide
theorem hpExp547291 : ¬ 547291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547301 : Nat.Prime 547301 := by norm_num
theorem hc1547301 : (K28Cubic.c1 : ZMod 547301) ≠ 0 := by decide
theorem hpExp547301 : ¬ 547301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547373 : Nat.Prime 547373 := by norm_num
theorem hc1547373 : (K28Cubic.c1 : ZMod 547373) ≠ 0 := by decide
theorem hpExp547373 : ¬ 547373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547387 : Nat.Prime 547387 := by norm_num
theorem hc1547387 : (K28Cubic.c1 : ZMod 547387) ≠ 0 := by decide
theorem hpExp547387 : ¬ 547387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547397 : Nat.Prime 547397 := by norm_num
theorem hc1547397 : (K28Cubic.c1 : ZMod 547397) ≠ 0 := by decide
theorem hpExp547397 : ¬ 547397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547453 : Nat.Prime 547453 := by norm_num
theorem hc1547453 : (K28Cubic.c1 : ZMod 547453) ≠ 0 := by decide
theorem hpExp547453 : ¬ 547453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547483 : Nat.Prime 547483 := by norm_num
theorem hc1547483 : (K28Cubic.c1 : ZMod 547483) ≠ 0 := by decide
theorem hpExp547483 : ¬ 547483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547493 : Nat.Prime 547493 := by norm_num
theorem hc1547493 : (K28Cubic.c1 : ZMod 547493) ≠ 0 := by decide
theorem hpExp547493 : ¬ 547493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547499 : Nat.Prime 547499 := by norm_num
theorem hc1547499 : (K28Cubic.c1 : ZMod 547499) ≠ 0 := by decide
theorem hpExp547499 : ¬ 547499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547501 : Nat.Prime 547501 := by norm_num
theorem hc1547501 : (K28Cubic.c1 : ZMod 547501) ≠ 0 := by decide
theorem hpExp547501 : ¬ 547501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547513 : Nat.Prime 547513 := by norm_num
theorem hc1547513 : (K28Cubic.c1 : ZMod 547513) ≠ 0 := by decide
theorem hpExp547513 : ¬ 547513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547559 : Nat.Prime 547559 := by norm_num
theorem hc1547559 : (K28Cubic.c1 : ZMod 547559) ≠ 0 := by decide
theorem hpExp547559 : ¬ 547559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547577 : Nat.Prime 547577 := by norm_num
theorem hc1547577 : (K28Cubic.c1 : ZMod 547577) ≠ 0 := by decide
theorem hpExp547577 : ¬ 547577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547583 : Nat.Prime 547583 := by norm_num
theorem hc1547583 : (K28Cubic.c1 : ZMod 547583) ≠ 0 := by decide
theorem hpExp547583 : ¬ 547583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547609 : Nat.Prime 547609 := by norm_num
theorem hc1547609 : (K28Cubic.c1 : ZMod 547609) ≠ 0 := by decide
theorem hpExp547609 : ¬ 547609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547627 : Nat.Prime 547627 := by norm_num
theorem hc1547627 : (K28Cubic.c1 : ZMod 547627) ≠ 0 := by decide
theorem hpExp547627 : ¬ 547627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547639 : Nat.Prime 547639 := by norm_num
theorem hc1547639 : (K28Cubic.c1 : ZMod 547639) ≠ 0 := by decide
theorem hpExp547639 : ¬ 547639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547643 : Nat.Prime 547643 := by norm_num
theorem hc1547643 : (K28Cubic.c1 : ZMod 547643) ≠ 0 := by decide
theorem hpExp547643 : ¬ 547643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547661 : Nat.Prime 547661 := by norm_num
theorem hc1547661 : (K28Cubic.c1 : ZMod 547661) ≠ 0 := by decide
theorem hpExp547661 : ¬ 547661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547663 : Nat.Prime 547663 := by norm_num
theorem hc1547663 : (K28Cubic.c1 : ZMod 547663) ≠ 0 := by decide
theorem hpExp547663 : ¬ 547663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547681 : Nat.Prime 547681 := by norm_num
theorem hc1547681 : (K28Cubic.c1 : ZMod 547681) ≠ 0 := by decide
theorem hpExp547681 : ¬ 547681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547727 : Nat.Prime 547727 := by norm_num
theorem hc1547727 : (K28Cubic.c1 : ZMod 547727) ≠ 0 := by decide
theorem hpExp547727 : ¬ 547727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547741 : Nat.Prime 547741 := by norm_num
theorem hc1547741 : (K28Cubic.c1 : ZMod 547741) ≠ 0 := by decide
theorem hpExp547741 : ¬ 547741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp547747 : Nat.Prime 547747 := by norm_num
theorem hc1547747 : (K28Cubic.c1 : ZMod 547747) ≠ 0 := by decide
theorem hpExp547747 : ¬ 547747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 547747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block44800

/-- Raw-root certificates 44800 through 45055; original columns are stored explicitly. -/
def cert44800 : Fin 256 → RootCert := ![
  { original := ⟨44817, by norm_num⟩, p := 543911, hp := Block44800.hp543911, r := 472483, t := 467532, hrt := by decide, hc1 := Block44800.hc1543911, hpExp := Block44800.hpExp543911, ht := by decide },
  { original := ⟨44818, by norm_num⟩, p := 543929, hp := Block44800.hp543929, r := 208119, t := 21389, hrt := by decide, hc1 := Block44800.hc1543929, hpExp := Block44800.hpExp543929, ht := by decide },
  { original := ⟨44819, by norm_num⟩, p := 543967, hp := Block44800.hp543967, r := 112782, t := 367178, hrt := by decide, hc1 := Block44800.hc1543967, hpExp := Block44800.hpExp543967, ht := by decide },
  { original := ⟨44820, by norm_num⟩, p := 543967, hp := Block44800.hp543967, r := 486603, t := 410296, hrt := by decide, hc1 := Block44800.hc1543967, hpExp := Block44800.hpExp543967, ht := by decide },
  { original := ⟨44821, by norm_num⟩, p := 543967, hp := Block44800.hp543967, r := 496739, t := 310460, hrt := by decide, hc1 := Block44800.hc1543967, hpExp := Block44800.hpExp543967, ht := by decide },
  { original := ⟨44822, by norm_num⟩, p := 543971, hp := Block44800.hp543971, r := 314258, t := 32756, hrt := by decide, hc1 := Block44800.hc1543971, hpExp := Block44800.hpExp543971, ht := by decide },
  { original := ⟨44823, by norm_num⟩, p := 543997, hp := Block44800.hp543997, r := 27290, t := 298928, hrt := by decide, hc1 := Block44800.hc1543997, hpExp := Block44800.hpExp543997, ht := by decide },
  { original := ⟨44824, by norm_num⟩, p := 544001, hp := Block44800.hp544001, r := 226544, t := 213671, hrt := by decide, hc1 := Block44800.hc1544001, hpExp := Block44800.hpExp544001, ht := by decide },
  { original := ⟨44825, by norm_num⟩, p := 544001, hp := Block44800.hp544001, r := 272784, t := 339356, hrt := by decide, hc1 := Block44800.hc1544001, hpExp := Block44800.hpExp544001, ht := by decide },
  { original := ⟨44826, by norm_num⟩, p := 544001, hp := Block44800.hp544001, r := 461725, t := 534975, hrt := by decide, hc1 := Block44800.hc1544001, hpExp := Block44800.hpExp544001, ht := by decide },
  { original := ⟨44827, by norm_num⟩, p := 544007, hp := Block44800.hp544007, r := 131751, t := 33737, hrt := by decide, hc1 := Block44800.hc1544007, hpExp := Block44800.hpExp544007, ht := by decide },
  { original := ⟨44828, by norm_num⟩, p := 544007, hp := Block44800.hp544007, r := 245808, t := 198760, hrt := by decide, hc1 := Block44800.hc1544007, hpExp := Block44800.hpExp544007, ht := by decide },
  { original := ⟨44829, by norm_num⟩, p := 544007, hp := Block44800.hp544007, r := 539835, t := 311510, hrt := by decide, hc1 := Block44800.hc1544007, hpExp := Block44800.hpExp544007, ht := by decide },
  { original := ⟨44830, by norm_num⟩, p := 544009, hp := Block44800.hp544009, r := 505353, t := 72356, hrt := by decide, hc1 := Block44800.hc1544009, hpExp := Block44800.hpExp544009, ht := by decide },
  { original := ⟨44831, by norm_num⟩, p := 544021, hp := Block44800.hp544021, r := 473968, t := 312327, hrt := by decide, hc1 := Block44800.hc1544021, hpExp := Block44800.hpExp544021, ht := by decide },
  { original := ⟨44832, by norm_num⟩, p := 544031, hp := Block44800.hp544031, r := 106796, t := 534279, hrt := by decide, hc1 := Block44800.hc1544031, hpExp := Block44800.hpExp544031, ht := by decide },
  { original := ⟨44833, by norm_num⟩, p := 544031, hp := Block44800.hp544031, r := 363938, t := 300144, hrt := by decide, hc1 := Block44800.hc1544031, hpExp := Block44800.hpExp544031, ht := by decide },
  { original := ⟨44834, by norm_num⟩, p := 544031, hp := Block44800.hp544031, r := 462832, t := 253639, hrt := by decide, hc1 := Block44800.hc1544031, hpExp := Block44800.hpExp544031, ht := by decide },
  { original := ⟨44835, by norm_num⟩, p := 544109, hp := Block44800.hp544109, r := 81202, t := 35894, hrt := by decide, hc1 := Block44800.hc1544109, hpExp := Block44800.hpExp544109, ht := by decide },
  { original := ⟨44836, by norm_num⟩, p := 544129, hp := Block44800.hp544129, r := 374539, t := 452931, hrt := by decide, hc1 := Block44800.hc1544129, hpExp := Block44800.hpExp544129, ht := by decide },
  { original := ⟨44837, by norm_num⟩, p := 544133, hp := Block44800.hp544133, r := 136687, t := 402405, hrt := by decide, hc1 := Block44800.hc1544133, hpExp := Block44800.hpExp544133, ht := by decide },
  { original := ⟨44838, by norm_num⟩, p := 544139, hp := Block44800.hp544139, r := 395692, t := 386585, hrt := by decide, hc1 := Block44800.hc1544139, hpExp := Block44800.hpExp544139, ht := by decide },
  { original := ⟨44839, by norm_num⟩, p := 544171, hp := Block44800.hp544171, r := 25338, t := 265841, hrt := by decide, hc1 := Block44800.hc1544171, hpExp := Block44800.hpExp544171, ht := by decide },
  { original := ⟨44840, by norm_num⟩, p := 544177, hp := Block44800.hp544177, r := 334648, t := 292179, hrt := by decide, hc1 := Block44800.hc1544177, hpExp := Block44800.hpExp544177, ht := by decide },
  { original := ⟨44841, by norm_num⟩, p := 544177, hp := Block44800.hp544177, r := 337660, t := 464920, hrt := by decide, hc1 := Block44800.hc1544177, hpExp := Block44800.hpExp544177, ht := by decide },
  { original := ⟨44842, by norm_num⟩, p := 544177, hp := Block44800.hp544177, r := 478212, t := 331255, hrt := by decide, hc1 := Block44800.hc1544177, hpExp := Block44800.hpExp544177, ht := by decide },
  { original := ⟨44843, by norm_num⟩, p := 544183, hp := Block44800.hp544183, r := 266388, t := 3553, hrt := by decide, hc1 := Block44800.hc1544183, hpExp := Block44800.hpExp544183, ht := by decide },
  { original := ⟨44844, by norm_num⟩, p := 544199, hp := Block44800.hp544199, r := 518141, t := 40901, hrt := by decide, hc1 := Block44800.hc1544199, hpExp := Block44800.hpExp544199, ht := by decide },
  { original := ⟨44845, by norm_num⟩, p := 544259, hp := Block44800.hp544259, r := 56531, t := 397031, hrt := by decide, hc1 := Block44800.hc1544259, hpExp := Block44800.hpExp544259, ht := by decide },
  { original := ⟨44846, by norm_num⟩, p := 544259, hp := Block44800.hp544259, r := 139125, t := 421607, hrt := by decide, hc1 := Block44800.hc1544259, hpExp := Block44800.hpExp544259, ht := by decide },
  { original := ⟨44847, by norm_num⟩, p := 544259, hp := Block44800.hp544259, r := 235342, t := 269880, hrt := by decide, hc1 := Block44800.hc1544259, hpExp := Block44800.hpExp544259, ht := by decide },
  { original := ⟨44848, by norm_num⟩, p := 544277, hp := Block44800.hp544277, r := 218899, t := 84239, hrt := by decide, hc1 := Block44800.hc1544277, hpExp := Block44800.hpExp544277, ht := by decide },
  { original := ⟨44849, by norm_num⟩, p := 544279, hp := Block44800.hp544279, r := 235658, t := 434002, hrt := by decide, hc1 := Block44800.hc1544279, hpExp := Block44800.hpExp544279, ht := by decide },
  { original := ⟨44850, by norm_num⟩, p := 544279, hp := Block44800.hp544279, r := 341500, t := 189346, hrt := by decide, hc1 := Block44800.hc1544279, hpExp := Block44800.hpExp544279, ht := by decide },
  { original := ⟨44851, by norm_num⟩, p := 544279, hp := Block44800.hp544279, r := 368914, t := 465210, hrt := by decide, hc1 := Block44800.hc1544279, hpExp := Block44800.hpExp544279, ht := by decide },
  { original := ⟨44852, by norm_num⟩, p := 544429, hp := Block44800.hp544429, r := 209835, t := 335517, hrt := by decide, hc1 := Block44800.hc1544429, hpExp := Block44800.hpExp544429, ht := by decide },
  { original := ⟨44853, by norm_num⟩, p := 544471, hp := Block44800.hp544471, r := 50745, t := 417661, hrt := by decide, hc1 := Block44800.hc1544471, hpExp := Block44800.hpExp544471, ht := by decide },
  { original := ⟨44854, by norm_num⟩, p := 544471, hp := Block44800.hp544471, r := 86855, t := 532840, hrt := by decide, hc1 := Block44800.hc1544471, hpExp := Block44800.hpExp544471, ht := by decide },
  { original := ⟨44855, by norm_num⟩, p := 544471, hp := Block44800.hp544471, r := 168720, t := 138441, hrt := by decide, hc1 := Block44800.hc1544471, hpExp := Block44800.hpExp544471, ht := by decide },
  { original := ⟨44856, by norm_num⟩, p := 544477, hp := Block44800.hp544477, r := 4866, t := 411763, hrt := by decide, hc1 := Block44800.hc1544477, hpExp := Block44800.hpExp544477, ht := by decide },
  { original := ⟨44857, by norm_num⟩, p := 544477, hp := Block44800.hp544477, r := 8413, t := 133724, hrt := by decide, hc1 := Block44800.hc1544477, hpExp := Block44800.hpExp544477, ht := by decide },
  { original := ⟨44858, by norm_num⟩, p := 544477, hp := Block44800.hp544477, r := 404554, t := 543467, hrt := by decide, hc1 := Block44800.hc1544477, hpExp := Block44800.hpExp544477, ht := by decide },
  { original := ⟨44859, by norm_num⟩, p := 544487, hp := Block44800.hp544487, r := 81934, t := 220179, hrt := by decide, hc1 := Block44800.hc1544487, hpExp := Block44800.hpExp544487, ht := by decide },
  { original := ⟨44860, by norm_num⟩, p := 544487, hp := Block44800.hp544487, r := 200974, t := 63666, hrt := by decide, hc1 := Block44800.hc1544487, hpExp := Block44800.hpExp544487, ht := by decide },
  { original := ⟨44861, by norm_num⟩, p := 544487, hp := Block44800.hp544487, r := 369412, t := 260642, hrt := by decide, hc1 := Block44800.hc1544487, hpExp := Block44800.hpExp544487, ht := by decide },
  { original := ⟨44862, by norm_num⟩, p := 544513, hp := Block44800.hp544513, r := 90744, t := 503663, hrt := by decide, hc1 := Block44800.hc1544513, hpExp := Block44800.hpExp544513, ht := by decide },
  { original := ⟨44863, by norm_num⟩, p := 544513, hp := Block44800.hp544513, r := 286215, t := 444227, hrt := by decide, hc1 := Block44800.hc1544513, hpExp := Block44800.hpExp544513, ht := by decide },
  { original := ⟨44864, by norm_num⟩, p := 544513, hp := Block44800.hp544513, r := 349241, t := 141136, hrt := by decide, hc1 := Block44800.hc1544513, hpExp := Block44800.hpExp544513, ht := by decide },
  { original := ⟨44865, by norm_num⟩, p := 544517, hp := Block44800.hp544517, r := 324675, t := 511675, hrt := by decide, hc1 := Block44800.hc1544517, hpExp := Block44800.hpExp544517, ht := by decide },
  { original := ⟨44866, by norm_num⟩, p := 544543, hp := Block44800.hp544543, r := 3069, t := 146405, hrt := by decide, hc1 := Block44800.hc1544543, hpExp := Block44800.hpExp544543, ht := by decide },
  { original := ⟨44867, by norm_num⟩, p := 544549, hp := Block44800.hp544549, r := 295324, t := 368673, hrt := by decide, hc1 := Block44800.hc1544549, hpExp := Block44800.hpExp544549, ht := by decide },
  { original := ⟨44868, by norm_num⟩, p := 544613, hp := Block44800.hp544613, r := 496317, t := 444721, hrt := by decide, hc1 := Block44800.hc1544613, hpExp := Block44800.hpExp544613, ht := by decide },
  { original := ⟨44869, by norm_num⟩, p := 544627, hp := Block44800.hp544627, r := 214897, t := 412593, hrt := by decide, hc1 := Block44800.hc1544627, hpExp := Block44800.hpExp544627, ht := by decide },
  { original := ⟨44870, by norm_num⟩, p := 544631, hp := Block44800.hp544631, r := 24085, t := 370183, hrt := by decide, hc1 := Block44800.hc1544631, hpExp := Block44800.hpExp544631, ht := by decide },
  { original := ⟨44871, by norm_num⟩, p := 544667, hp := Block44800.hp544667, r := 55951, t := 426498, hrt := by decide, hc1 := Block44800.hc1544667, hpExp := Block44800.hpExp544667, ht := by decide },
  { original := ⟨44872, by norm_num⟩, p := 544667, hp := Block44800.hp544667, r := 331860, t := 69011, hrt := by decide, hc1 := Block44800.hc1544667, hpExp := Block44800.hpExp544667, ht := by decide },
  { original := ⟨44873, by norm_num⟩, p := 544667, hp := Block44800.hp544667, r := 442534, t := 49158, hrt := by decide, hc1 := Block44800.hc1544667, hpExp := Block44800.hpExp544667, ht := by decide },
  { original := ⟨44874, by norm_num⟩, p := 544699, hp := Block44800.hp544699, r := 269122, t := 297921, hrt := by decide, hc1 := Block44800.hc1544699, hpExp := Block44800.hpExp544699, ht := by decide },
  { original := ⟨44875, by norm_num⟩, p := 544717, hp := Block44800.hp544717, r := 390083, t := 380690, hrt := by decide, hc1 := Block44800.hc1544717, hpExp := Block44800.hpExp544717, ht := by decide },
  { original := ⟨44876, by norm_num⟩, p := 544721, hp := Block44800.hp544721, r := 434709, t := 251022, hrt := by decide, hc1 := Block44800.hc1544721, hpExp := Block44800.hpExp544721, ht := by decide },
  { original := ⟨44877, by norm_num⟩, p := 544723, hp := Block44800.hp544723, r := 277450, t := 236559, hrt := by decide, hc1 := Block44800.hc1544723, hpExp := Block44800.hpExp544723, ht := by decide },
  { original := ⟨44878, by norm_num⟩, p := 544727, hp := Block44800.hp544727, r := 15250, t := 10430, hrt := by decide, hc1 := Block44800.hc1544727, hpExp := Block44800.hpExp544727, ht := by decide },
  { original := ⟨44879, by norm_num⟩, p := 544727, hp := Block44800.hp544727, r := 149491, t := 57816, hrt := by decide, hc1 := Block44800.hc1544727, hpExp := Block44800.hpExp544727, ht := by decide },
  { original := ⟨44880, by norm_num⟩, p := 544727, hp := Block44800.hp544727, r := 303090, t := 476481, hrt := by decide, hc1 := Block44800.hc1544727, hpExp := Block44800.hpExp544727, ht := by decide },
  { original := ⟨44881, by norm_num⟩, p := 544759, hp := Block44800.hp544759, r := 446744, t := 46397, hrt := by decide, hc1 := Block44800.hc1544759, hpExp := Block44800.hpExp544759, ht := by decide },
  { original := ⟨44882, by norm_num⟩, p := 544771, hp := Block44800.hp544771, r := 258979, t := 333461, hrt := by decide, hc1 := Block44800.hc1544771, hpExp := Block44800.hpExp544771, ht := by decide },
  { original := ⟨44883, by norm_num⟩, p := 544793, hp := Block44800.hp544793, r := 127247, t := 137054, hrt := by decide, hc1 := Block44800.hc1544793, hpExp := Block44800.hpExp544793, ht := by decide },
  { original := ⟨44884, by norm_num⟩, p := 544837, hp := Block44800.hp544837, r := 83166, t := 464419, hrt := by decide, hc1 := Block44800.hc1544837, hpExp := Block44800.hpExp544837, ht := by decide },
  { original := ⟨44885, by norm_num⟩, p := 544837, hp := Block44800.hp544837, r := 443645, t := 440073, hrt := by decide, hc1 := Block44800.hc1544837, hpExp := Block44800.hpExp544837, ht := by decide },
  { original := ⟨44886, by norm_num⟩, p := 544837, hp := Block44800.hp544837, r := 474166, t := 185182, hrt := by decide, hc1 := Block44800.hc1544837, hpExp := Block44800.hpExp544837, ht := by decide },
  { original := ⟨44887, by norm_num⟩, p := 544861, hp := Block44800.hp544861, r := 473194, t := 135178, hrt := by decide, hc1 := Block44800.hc1544861, hpExp := Block44800.hpExp544861, ht := by decide },
  { original := ⟨44888, by norm_num⟩, p := 544879, hp := Block44800.hp544879, r := 113150, t := 281748, hrt := by decide, hc1 := Block44800.hc1544879, hpExp := Block44800.hpExp544879, ht := by decide },
  { original := ⟨44889, by norm_num⟩, p := 544883, hp := Block44800.hp544883, r := 299837, t := 396977, hrt := by decide, hc1 := Block44800.hc1544883, hpExp := Block44800.hpExp544883, ht := by decide },
  { original := ⟨44890, by norm_num⟩, p := 544889, hp := Block44800.hp544889, r := 476653, t := 115211, hrt := by decide, hc1 := Block44800.hc1544889, hpExp := Block44800.hpExp544889, ht := by decide },
  { original := ⟨44891, by norm_num⟩, p := 544897, hp := Block44800.hp544897, r := 518519, t := 330230, hrt := by decide, hc1 := Block44800.hc1544897, hpExp := Block44800.hpExp544897, ht := by decide },
  { original := ⟨44892, by norm_num⟩, p := 544903, hp := Block44800.hp544903, r := 88468, t := 240978, hrt := by decide, hc1 := Block44800.hc1544903, hpExp := Block44800.hpExp544903, ht := by decide },
  { original := ⟨44893, by norm_num⟩, p := 544919, hp := Block44800.hp544919, r := 449686, t := 210220, hrt := by decide, hc1 := Block44800.hc1544919, hpExp := Block44800.hpExp544919, ht := by decide },
  { original := ⟨44894, by norm_num⟩, p := 544927, hp := Block44800.hp544927, r := 464980, t := 40149, hrt := by decide, hc1 := Block44800.hc1544927, hpExp := Block44800.hpExp544927, ht := by decide },
  { original := ⟨44895, by norm_num⟩, p := 544937, hp := Block44800.hp544937, r := 280394, t := 343110, hrt := by decide, hc1 := Block44800.hc1544937, hpExp := Block44800.hpExp544937, ht := by decide },
  { original := ⟨44896, by norm_num⟩, p := 544937, hp := Block44800.hp544937, r := 324007, t := 374703, hrt := by decide, hc1 := Block44800.hc1544937, hpExp := Block44800.hpExp544937, ht := by decide },
  { original := ⟨44897, by norm_num⟩, p := 544937, hp := Block44800.hp544937, r := 369553, t := 372061, hrt := by decide, hc1 := Block44800.hc1544937, hpExp := Block44800.hpExp544937, ht := by decide },
  { original := ⟨44898, by norm_num⟩, p := 544961, hp := Block44800.hp544961, r := 170187, t := 404559, hrt := by decide, hc1 := Block44800.hc1544961, hpExp := Block44800.hpExp544961, ht := by decide },
  { original := ⟨44899, by norm_num⟩, p := 544979, hp := Block44800.hp544979, r := 141716, t := 469185, hrt := by decide, hc1 := Block44800.hc1544979, hpExp := Block44800.hpExp544979, ht := by decide },
  { original := ⟨44900, by norm_num⟩, p := 545023, hp := Block44800.hp545023, r := 424743, t := 182390, hrt := by decide, hc1 := Block44800.hc1545023, hpExp := Block44800.hpExp545023, ht := by decide },
  { original := ⟨44901, by norm_num⟩, p := 545063, hp := Block44800.hp545063, r := 123134, t := 184704, hrt := by decide, hc1 := Block44800.hc1545063, hpExp := Block44800.hpExp545063, ht := by decide },
  { original := ⟨44902, by norm_num⟩, p := 545087, hp := Block44800.hp545087, r := 482659, t := 254923, hrt := by decide, hc1 := Block44800.hc1545087, hpExp := Block44800.hpExp545087, ht := by decide },
  { original := ⟨44903, by norm_num⟩, p := 545093, hp := Block44800.hp545093, r := 71127, t := 468010, hrt := by decide, hc1 := Block44800.hc1545093, hpExp := Block44800.hpExp545093, ht := by decide },
  { original := ⟨44904, by norm_num⟩, p := 545093, hp := Block44800.hp545093, r := 137991, t := 48498, hrt := by decide, hc1 := Block44800.hc1545093, hpExp := Block44800.hpExp545093, ht := by decide },
  { original := ⟨44905, by norm_num⟩, p := 545093, hp := Block44800.hp545093, r := 382792, t := 28585, hrt := by decide, hc1 := Block44800.hc1545093, hpExp := Block44800.hpExp545093, ht := by decide },
  { original := ⟨44906, by norm_num⟩, p := 545131, hp := Block44800.hp545131, r := 116399, t := 150954, hrt := by decide, hc1 := Block44800.hc1545131, hpExp := Block44800.hpExp545131, ht := by decide },
  { original := ⟨44907, by norm_num⟩, p := 545131, hp := Block44800.hp545131, r := 247732, t := 223683, hrt := by decide, hc1 := Block44800.hc1545131, hpExp := Block44800.hpExp545131, ht := by decide },
  { original := ⟨44908, by norm_num⟩, p := 545131, hp := Block44800.hp545131, r := 490355, t := 170494, hrt := by decide, hc1 := Block44800.hc1545131, hpExp := Block44800.hpExp545131, ht := by decide },
  { original := ⟨44909, by norm_num⟩, p := 545141, hp := Block44800.hp545141, r := 118130, t := 509354, hrt := by decide, hc1 := Block44800.hc1545141, hpExp := Block44800.hpExp545141, ht := by decide },
  { original := ⟨44910, by norm_num⟩, p := 545143, hp := Block44800.hp545143, r := 27526, t := 521825, hrt := by decide, hc1 := Block44800.hc1545143, hpExp := Block44800.hpExp545143, ht := by decide },
  { original := ⟨44911, by norm_num⟩, p := 545161, hp := Block44800.hp545161, r := 175101, t := 133996, hrt := by decide, hc1 := Block44800.hc1545161, hpExp := Block44800.hpExp545161, ht := by decide },
  { original := ⟨44912, by norm_num⟩, p := 545161, hp := Block44800.hp545161, r := 329561, t := 279535, hrt := by decide, hc1 := Block44800.hc1545161, hpExp := Block44800.hpExp545161, ht := by decide },
  { original := ⟨44913, by norm_num⟩, p := 545161, hp := Block44800.hp545161, r := 359944, t := 131630, hrt := by decide, hc1 := Block44800.hc1545161, hpExp := Block44800.hpExp545161, ht := by decide },
  { original := ⟨44914, by norm_num⟩, p := 545189, hp := Block44800.hp545189, r := 85802, t := 504840, hrt := by decide, hc1 := Block44800.hc1545189, hpExp := Block44800.hpExp545189, ht := by decide },
  { original := ⟨44915, by norm_num⟩, p := 545203, hp := Block44800.hp545203, r := 376625, t := 294095, hrt := by decide, hc1 := Block44800.hc1545203, hpExp := Block44800.hpExp545203, ht := by decide },
  { original := ⟨44916, by norm_num⟩, p := 545213, hp := Block44800.hp545213, r := 236136, t := 379046, hrt := by decide, hc1 := Block44800.hc1545213, hpExp := Block44800.hpExp545213, ht := by decide },
  { original := ⟨44917, by norm_num⟩, p := 545257, hp := Block44800.hp545257, r := 316339, t := 172848, hrt := by decide, hc1 := Block44800.hc1545257, hpExp := Block44800.hpExp545257, ht := by decide },
  { original := ⟨44918, by norm_num⟩, p := 545267, hp := Block44800.hp545267, r := 498286, t := 242904, hrt := by decide, hc1 := Block44800.hc1545267, hpExp := Block44800.hpExp545267, ht := by decide },
  { original := ⟨44919, by norm_num⟩, p := 545291, hp := Block44800.hp545291, r := 224974, t := 490790, hrt := by decide, hc1 := Block44800.hc1545291, hpExp := Block44800.hpExp545291, ht := by decide },
  { original := ⟨44920, by norm_num⟩, p := 545387, hp := Block44800.hp545387, r := 290428, t := 374749, hrt := by decide, hc1 := Block44800.hc1545387, hpExp := Block44800.hpExp545387, ht := by decide },
  { original := ⟨44921, by norm_num⟩, p := 545449, hp := Block44800.hp545449, r := 168396, t := 179249, hrt := by decide, hc1 := Block44800.hc1545449, hpExp := Block44800.hpExp545449, ht := by decide },
  { original := ⟨44922, by norm_num⟩, p := 545449, hp := Block44800.hp545449, r := 442246, t := 270203, hrt := by decide, hc1 := Block44800.hc1545449, hpExp := Block44800.hpExp545449, ht := by decide },
  { original := ⟨44923, by norm_num⟩, p := 545449, hp := Block44800.hp545449, r := 492270, t := 95997, hrt := by decide, hc1 := Block44800.hc1545449, hpExp := Block44800.hpExp545449, ht := by decide },
  { original := ⟨44924, by norm_num⟩, p := 545473, hp := Block44800.hp545473, r := 524003, t := 476251, hrt := by decide, hc1 := Block44800.hc1545473, hpExp := Block44800.hpExp545473, ht := by decide },
  { original := ⟨44925, by norm_num⟩, p := 545483, hp := Block44800.hp545483, r := 77822, t := 518903, hrt := by decide, hc1 := Block44800.hc1545483, hpExp := Block44800.hpExp545483, ht := by decide },
  { original := ⟨44926, by norm_num⟩, p := 545521, hp := Block44800.hp545521, r := 121654, t := 56130, hrt := by decide, hc1 := Block44800.hc1545521, hpExp := Block44800.hpExp545521, ht := by decide },
  { original := ⟨44927, by norm_num⟩, p := 545527, hp := Block44800.hp545527, r := 13306, t := 108701, hrt := by decide, hc1 := Block44800.hc1545527, hpExp := Block44800.hpExp545527, ht := by decide },
  { original := ⟨44928, by norm_num⟩, p := 545527, hp := Block44800.hp545527, r := 86621, t := 321448, hrt := by decide, hc1 := Block44800.hc1545527, hpExp := Block44800.hpExp545527, ht := by decide },
  { original := ⟨44929, by norm_num⟩, p := 545527, hp := Block44800.hp545527, r := 475569, t := 115378, hrt := by decide, hc1 := Block44800.hc1545527, hpExp := Block44800.hpExp545527, ht := by decide },
  { original := ⟨44930, by norm_num⟩, p := 545533, hp := Block44800.hp545533, r := 330295, t := 279690, hrt := by decide, hc1 := Block44800.hc1545533, hpExp := Block44800.hpExp545533, ht := by decide },
  { original := ⟨44931, by norm_num⟩, p := 545549, hp := Block44800.hp545549, r := 61268, t := 230129, hrt := by decide, hc1 := Block44800.hc1545549, hpExp := Block44800.hpExp545549, ht := by decide },
  { original := ⟨44932, by norm_num⟩, p := 545549, hp := Block44800.hp545549, r := 346046, t := 460088, hrt := by decide, hc1 := Block44800.hc1545549, hpExp := Block44800.hpExp545549, ht := by decide },
  { original := ⟨44933, by norm_num⟩, p := 545549, hp := Block44800.hp545549, r := 400278, t := 400881, hrt := by decide, hc1 := Block44800.hc1545549, hpExp := Block44800.hpExp545549, ht := by decide },
  { original := ⟨44934, by norm_num⟩, p := 545599, hp := Block44800.hp545599, r := 270341, t := 256981, hrt := by decide, hc1 := Block44800.hc1545599, hpExp := Block44800.hpExp545599, ht := by decide },
  { original := ⟨44935, by norm_num⟩, p := 545609, hp := Block44800.hp545609, r := 344806, t := 410110, hrt := by decide, hc1 := Block44800.hc1545609, hpExp := Block44800.hpExp545609, ht := by decide },
  { original := ⟨44936, by norm_num⟩, p := 545617, hp := Block44800.hp545617, r := 158558, t := 6308, hrt := by decide, hc1 := Block44800.hc1545617, hpExp := Block44800.hpExp545617, ht := by decide },
  { original := ⟨44937, by norm_num⟩, p := 545641, hp := Block44800.hp545641, r := 204675, t := 338368, hrt := by decide, hc1 := Block44800.hc1545641, hpExp := Block44800.hpExp545641, ht := by decide },
  { original := ⟨44938, by norm_num⟩, p := 545647, hp := Block44800.hp545647, r := 189109, t := 127453, hrt := by decide, hc1 := Block44800.hc1545647, hpExp := Block44800.hpExp545647, ht := by decide },
  { original := ⟨44939, by norm_num⟩, p := 545651, hp := Block44800.hp545651, r := 63004, t := 379692, hrt := by decide, hc1 := Block44800.hc1545651, hpExp := Block44800.hpExp545651, ht := by decide },
  { original := ⟨44940, by norm_num⟩, p := 545651, hp := Block44800.hp545651, r := 112472, t := 207485, hrt := by decide, hc1 := Block44800.hc1545651, hpExp := Block44800.hpExp545651, ht := by decide },
  { original := ⟨44941, by norm_num⟩, p := 545651, hp := Block44800.hp545651, r := 226921, t := 504125, hrt := by decide, hc1 := Block44800.hc1545651, hpExp := Block44800.hpExp545651, ht := by decide },
  { original := ⟨44942, by norm_num⟩, p := 545663, hp := Block44800.hp545663, r := 281508, t := 172750, hrt := by decide, hc1 := Block44800.hc1545663, hpExp := Block44800.hpExp545663, ht := by decide },
  { original := ⟨44943, by norm_num⟩, p := 545711, hp := Block44800.hp545711, r := 332826, t := 136041, hrt := by decide, hc1 := Block44800.hc1545711, hpExp := Block44800.hpExp545711, ht := by decide },
  { original := ⟨44944, by norm_num⟩, p := 545731, hp := Block44800.hp545731, r := 417535, t := 395110, hrt := by decide, hc1 := Block44800.hc1545731, hpExp := Block44800.hpExp545731, ht := by decide },
  { original := ⟨44945, by norm_num⟩, p := 545747, hp := Block44800.hp545747, r := 60569, t := 113832, hrt := by decide, hc1 := Block44800.hc1545747, hpExp := Block44800.hpExp545747, ht := by decide },
  { original := ⟨44946, by norm_num⟩, p := 545759, hp := Block44800.hp545759, r := 327477, t := 111550, hrt := by decide, hc1 := Block44800.hc1545759, hpExp := Block44800.hpExp545759, ht := by decide },
  { original := ⟨44947, by norm_num⟩, p := 545791, hp := Block44800.hp545791, r := 430992, t := 269014, hrt := by decide, hc1 := Block44800.hc1545791, hpExp := Block44800.hpExp545791, ht := by decide },
  { original := ⟨44948, by norm_num⟩, p := 545893, hp := Block44800.hp545893, r := 188577, t := 252740, hrt := by decide, hc1 := Block44800.hc1545893, hpExp := Block44800.hpExp545893, ht := by decide },
  { original := ⟨44949, by norm_num⟩, p := 545893, hp := Block44800.hp545893, r := 442250, t := 464363, hrt := by decide, hc1 := Block44800.hc1545893, hpExp := Block44800.hpExp545893, ht := by decide },
  { original := ⟨44950, by norm_num⟩, p := 545893, hp := Block44800.hp545893, r := 480846, t := 374683, hrt := by decide, hc1 := Block44800.hc1545893, hpExp := Block44800.hpExp545893, ht := by decide },
  { original := ⟨44951, by norm_num⟩, p := 545899, hp := Block44800.hp545899, r := 479762, t := 72955, hrt := by decide, hc1 := Block44800.hc1545899, hpExp := Block44800.hpExp545899, ht := by decide },
  { original := ⟨44952, by norm_num⟩, p := 545911, hp := Block44800.hp545911, r := 178543, t := 78668, hrt := by decide, hc1 := Block44800.hc1545911, hpExp := Block44800.hpExp545911, ht := by decide },
  { original := ⟨44953, by norm_num⟩, p := 545917, hp := Block44800.hp545917, r := 263158, t := 77469, hrt := by decide, hc1 := Block44800.hc1545917, hpExp := Block44800.hpExp545917, ht := by decide },
  { original := ⟨44954, by norm_num⟩, p := 545933, hp := Block44800.hp545933, r := 451365, t := 44975, hrt := by decide, hc1 := Block44800.hc1545933, hpExp := Block44800.hpExp545933, ht := by decide },
  { original := ⟨44955, by norm_num⟩, p := 545947, hp := Block44800.hp545947, r := 123744, t := 144256, hrt := by decide, hc1 := Block44800.hc1545947, hpExp := Block44800.hpExp545947, ht := by decide },
  { original := ⟨44956, by norm_num⟩, p := 545959, hp := Block44800.hp545959, r := 162881, t := 12702, hrt := by decide, hc1 := Block44800.hc1545959, hpExp := Block44800.hpExp545959, ht := by decide },
  { original := ⟨44957, by norm_num⟩, p := 546001, hp := Block44800.hp546001, r := 294900, t := 267183, hrt := by decide, hc1 := Block44800.hc1546001, hpExp := Block44800.hpExp546001, ht := by decide },
  { original := ⟨44958, by norm_num⟩, p := 546017, hp := Block44800.hp546017, r := 204547, t := 440866, hrt := by decide, hc1 := Block44800.hc1546017, hpExp := Block44800.hpExp546017, ht := by decide },
  { original := ⟨44959, by norm_num⟩, p := 546017, hp := Block44800.hp546017, r := 268659, t := 78000, hrt := by decide, hc1 := Block44800.hc1546017, hpExp := Block44800.hpExp546017, ht := by decide },
  { original := ⟨44960, by norm_num⟩, p := 546017, hp := Block44800.hp546017, r := 290954, t := 27151, hrt := by decide, hc1 := Block44800.hc1546017, hpExp := Block44800.hpExp546017, ht := by decide },
  { original := ⟨44961, by norm_num⟩, p := 546031, hp := Block44800.hp546031, r := 504150, t := 201764, hrt := by decide, hc1 := Block44800.hc1546031, hpExp := Block44800.hpExp546031, ht := by decide },
  { original := ⟨44962, by norm_num⟩, p := 546067, hp := Block44800.hp546067, r := 199780, t := 346242, hrt := by decide, hc1 := Block44800.hc1546067, hpExp := Block44800.hpExp546067, ht := by decide },
  { original := ⟨44963, by norm_num⟩, p := 546071, hp := Block44800.hp546071, r := 25379, t := 312636, hrt := by decide, hc1 := Block44800.hc1546071, hpExp := Block44800.hpExp546071, ht := by decide },
  { original := ⟨44964, by norm_num⟩, p := 546071, hp := Block44800.hp546071, r := 142253, t := 363623, hrt := by decide, hc1 := Block44800.hc1546071, hpExp := Block44800.hpExp546071, ht := by decide },
  { original := ⟨44965, by norm_num⟩, p := 546071, hp := Block44800.hp546071, r := 450766, t := 415883, hrt := by decide, hc1 := Block44800.hc1546071, hpExp := Block44800.hpExp546071, ht := by decide },
  { original := ⟨44966, by norm_num⟩, p := 546097, hp := Block44800.hp546097, r := 122955, t := 417526, hrt := by decide, hc1 := Block44800.hc1546097, hpExp := Block44800.hpExp546097, ht := by decide },
  { original := ⟨44967, by norm_num⟩, p := 546101, hp := Block44800.hp546101, r := 223005, t := 100719, hrt := by decide, hc1 := Block44800.hc1546101, hpExp := Block44800.hpExp546101, ht := by decide },
  { original := ⟨44968, by norm_num⟩, p := 546137, hp := Block44800.hp546137, r := 324663, t := 333458, hrt := by decide, hc1 := Block44800.hc1546137, hpExp := Block44800.hpExp546137, ht := by decide },
  { original := ⟨44969, by norm_num⟩, p := 546149, hp := Block44800.hp546149, r := 339384, t := 370650, hrt := by decide, hc1 := Block44800.hc1546149, hpExp := Block44800.hpExp546149, ht := by decide },
  { original := ⟨44970, by norm_num⟩, p := 546151, hp := Block44800.hp546151, r := 122067, t := 6643, hrt := by decide, hc1 := Block44800.hc1546151, hpExp := Block44800.hpExp546151, ht := by decide },
  { original := ⟨44971, by norm_num⟩, p := 546151, hp := Block44800.hp546151, r := 453242, t := 239409, hrt := by decide, hc1 := Block44800.hc1546151, hpExp := Block44800.hpExp546151, ht := by decide },
  { original := ⟨44972, by norm_num⟩, p := 546151, hp := Block44800.hp546151, r := 533781, t := 300099, hrt := by decide, hc1 := Block44800.hc1546151, hpExp := Block44800.hpExp546151, ht := by decide },
  { original := ⟨44973, by norm_num⟩, p := 546173, hp := Block44800.hp546173, r := 434008, t := 289816, hrt := by decide, hc1 := Block44800.hc1546173, hpExp := Block44800.hpExp546173, ht := by decide },
  { original := ⟨44974, by norm_num⟩, p := 546173, hp := Block44800.hp546173, r := 465633, t := 338388, hrt := by decide, hc1 := Block44800.hc1546173, hpExp := Block44800.hpExp546173, ht := by decide },
  { original := ⟨44975, by norm_num⟩, p := 546173, hp := Block44800.hp546173, r := 487757, t := 464142, hrt := by decide, hc1 := Block44800.hc1546173, hpExp := Block44800.hpExp546173, ht := by decide },
  { original := ⟨44976, by norm_num⟩, p := 546179, hp := Block44800.hp546179, r := 310956, t := 213277, hrt := by decide, hc1 := Block44800.hc1546179, hpExp := Block44800.hpExp546179, ht := by decide },
  { original := ⟨44977, by norm_num⟩, p := 546197, hp := Block44800.hp546197, r := 454086, t := 358198, hrt := by decide, hc1 := Block44800.hc1546197, hpExp := Block44800.hpExp546197, ht := by decide },
  { original := ⟨44978, by norm_num⟩, p := 546211, hp := Block44800.hp546211, r := 32374, t := 539083, hrt := by decide, hc1 := Block44800.hc1546211, hpExp := Block44800.hpExp546211, ht := by decide },
  { original := ⟨44979, by norm_num⟩, p := 546233, hp := Block44800.hp546233, r := 36220, t := 62016, hrt := by decide, hc1 := Block44800.hc1546233, hpExp := Block44800.hpExp546233, ht := by decide },
  { original := ⟨44980, by norm_num⟩, p := 546253, hp := Block44800.hp546253, r := 30847, t := 147313, hrt := by decide, hc1 := Block44800.hc1546253, hpExp := Block44800.hpExp546253, ht := by decide },
  { original := ⟨44981, by norm_num⟩, p := 546253, hp := Block44800.hp546253, r := 111465, t := 96812, hrt := by decide, hc1 := Block44800.hc1546253, hpExp := Block44800.hpExp546253, ht := by decide },
  { original := ⟨44982, by norm_num⟩, p := 546253, hp := Block44800.hp546253, r := 498050, t := 302128, hrt := by decide, hc1 := Block44800.hc1546253, hpExp := Block44800.hpExp546253, ht := by decide },
  { original := ⟨44983, by norm_num⟩, p := 546263, hp := Block44800.hp546263, r := 394732, t := 8343, hrt := by decide, hc1 := Block44800.hc1546263, hpExp := Block44800.hpExp546263, ht := by decide },
  { original := ⟨44984, by norm_num⟩, p := 546283, hp := Block44800.hp546283, r := 267189, t := 502998, hrt := by decide, hc1 := Block44800.hc1546283, hpExp := Block44800.hpExp546283, ht := by decide },
  { original := ⟨44985, by norm_num⟩, p := 546289, hp := Block44800.hp546289, r := 38002, t := 368779, hrt := by decide, hc1 := Block44800.hc1546289, hpExp := Block44800.hpExp546289, ht := by decide },
  { original := ⟨44986, by norm_num⟩, p := 546317, hp := Block44800.hp546317, r := 159072, t := 270540, hrt := by decide, hc1 := Block44800.hc1546317, hpExp := Block44800.hpExp546317, ht := by decide },
  { original := ⟨44987, by norm_num⟩, p := 546317, hp := Block44800.hp546317, r := 331423, t := 408159, hrt := by decide, hc1 := Block44800.hc1546317, hpExp := Block44800.hpExp546317, ht := by decide },
  { original := ⟨44988, by norm_num⟩, p := 546317, hp := Block44800.hp546317, r := 383809, t := 413935, hrt := by decide, hc1 := Block44800.hc1546317, hpExp := Block44800.hpExp546317, ht := by decide },
  { original := ⟨44989, by norm_num⟩, p := 546323, hp := Block44800.hp546323, r := 272372, t := 396240, hrt := by decide, hc1 := Block44800.hc1546323, hpExp := Block44800.hpExp546323, ht := by decide },
  { original := ⟨44990, by norm_num⟩, p := 546349, hp := Block44800.hp546349, r := 461965, t := 44442, hrt := by decide, hc1 := Block44800.hc1546349, hpExp := Block44800.hpExp546349, ht := by decide },
  { original := ⟨44991, by norm_num⟩, p := 546353, hp := Block44800.hp546353, r := 474772, t := 17990, hrt := by decide, hc1 := Block44800.hc1546353, hpExp := Block44800.hpExp546353, ht := by decide },
  { original := ⟨44992, by norm_num⟩, p := 546361, hp := Block44800.hp546361, r := 175918, t := 23650, hrt := by decide, hc1 := Block44800.hc1546361, hpExp := Block44800.hpExp546361, ht := by decide },
  { original := ⟨44993, by norm_num⟩, p := 546367, hp := Block44800.hp546367, r := 318230, t := 273665, hrt := by decide, hc1 := Block44800.hc1546367, hpExp := Block44800.hpExp546367, ht := by decide },
  { original := ⟨44994, by norm_num⟩, p := 546373, hp := Block44800.hp546373, r := 37674, t := 164128, hrt := by decide, hc1 := Block44800.hc1546373, hpExp := Block44800.hpExp546373, ht := by decide },
  { original := ⟨44995, by norm_num⟩, p := 546373, hp := Block44800.hp546373, r := 210538, t := 172807, hrt := by decide, hc1 := Block44800.hc1546373, hpExp := Block44800.hpExp546373, ht := by decide },
  { original := ⟨44996, by norm_num⟩, p := 546373, hp := Block44800.hp546373, r := 499273, t := 209438, hrt := by decide, hc1 := Block44800.hc1546373, hpExp := Block44800.hpExp546373, ht := by decide },
  { original := ⟨44997, by norm_num⟩, p := 546391, hp := Block44800.hp546391, r := 470572, t := 109449, hrt := by decide, hc1 := Block44800.hc1546391, hpExp := Block44800.hpExp546391, ht := by decide },
  { original := ⟨44998, by norm_num⟩, p := 546479, hp := Block44800.hp546479, r := 126523, t := 351278, hrt := by decide, hc1 := Block44800.hc1546479, hpExp := Block44800.hpExp546479, ht := by decide },
  { original := ⟨44999, by norm_num⟩, p := 546547, hp := Block44800.hp546547, r := 291110, t := 10957, hrt := by decide, hc1 := Block44800.hc1546547, hpExp := Block44800.hpExp546547, ht := by decide },
  { original := ⟨45000, by norm_num⟩, p := 546569, hp := Block44800.hp546569, r := 57320, t := 80337, hrt := by decide, hc1 := Block44800.hc1546569, hpExp := Block44800.hpExp546569, ht := by decide },
  { original := ⟨45001, by norm_num⟩, p := 546583, hp := Block44800.hp546583, r := 526667, t := 194317, hrt := by decide, hc1 := Block44800.hc1546583, hpExp := Block44800.hpExp546583, ht := by decide },
  { original := ⟨45002, by norm_num⟩, p := 546599, hp := Block44800.hp546599, r := 431401, t := 534988, hrt := by decide, hc1 := Block44800.hc1546599, hpExp := Block44800.hpExp546599, ht := by decide },
  { original := ⟨45003, by norm_num⟩, p := 546613, hp := Block44800.hp546613, r := 409974, t := 320287, hrt := by decide, hc1 := Block44800.hc1546613, hpExp := Block44800.hpExp546613, ht := by decide },
  { original := ⟨45004, by norm_num⟩, p := 546619, hp := Block44800.hp546619, r := 472711, t := 451843, hrt := by decide, hc1 := Block44800.hc1546619, hpExp := Block44800.hpExp546619, ht := by decide },
  { original := ⟨45005, by norm_num⟩, p := 546677, hp := Block44800.hp546677, r := 345769, t := 162216, hrt := by decide, hc1 := Block44800.hc1546677, hpExp := Block44800.hpExp546677, ht := by decide },
  { original := ⟨45006, by norm_num⟩, p := 546683, hp := Block44800.hp546683, r := 432029, t := 254107, hrt := by decide, hc1 := Block44800.hc1546683, hpExp := Block44800.hpExp546683, ht := by decide },
  { original := ⟨45007, by norm_num⟩, p := 546691, hp := Block44800.hp546691, r := 251679, t := 84276, hrt := by decide, hc1 := Block44800.hc1546691, hpExp := Block44800.hpExp546691, ht := by decide },
  { original := ⟨45008, by norm_num⟩, p := 546691, hp := Block44800.hp546691, r := 373405, t := 204909, hrt := by decide, hc1 := Block44800.hc1546691, hpExp := Block44800.hpExp546691, ht := by decide },
  { original := ⟨45009, by norm_num⟩, p := 546691, hp := Block44800.hp546691, r := 474915, t := 257506, hrt := by decide, hc1 := Block44800.hc1546691, hpExp := Block44800.hpExp546691, ht := by decide },
  { original := ⟨45010, by norm_num⟩, p := 546709, hp := Block44800.hp546709, r := 459207, t := 10713, hrt := by decide, hc1 := Block44800.hc1546709, hpExp := Block44800.hpExp546709, ht := by decide },
  { original := ⟨45011, by norm_num⟩, p := 546719, hp := Block44800.hp546719, r := 129863, t := 179107, hrt := by decide, hc1 := Block44800.hc1546719, hpExp := Block44800.hpExp546719, ht := by decide },
  { original := ⟨45012, by norm_num⟩, p := 546731, hp := Block44800.hp546731, r := 416055, t := 72767, hrt := by decide, hc1 := Block44800.hc1546731, hpExp := Block44800.hpExp546731, ht := by decide },
  { original := ⟨45013, by norm_num⟩, p := 546739, hp := Block44800.hp546739, r := 193966, t := 531044, hrt := by decide, hc1 := Block44800.hc1546739, hpExp := Block44800.hpExp546739, ht := by decide },
  { original := ⟨45014, by norm_num⟩, p := 546863, hp := Block44800.hp546863, r := 253311, t := 111218, hrt := by decide, hc1 := Block44800.hc1546863, hpExp := Block44800.hpExp546863, ht := by decide },
  { original := ⟨45015, by norm_num⟩, p := 546947, hp := Block44800.hp546947, r := 75221, t := 201029, hrt := by decide, hc1 := Block44800.hc1546947, hpExp := Block44800.hpExp546947, ht := by decide },
  { original := ⟨45016, by norm_num⟩, p := 546961, hp := Block44800.hp546961, r := 99994, t := 186452, hrt := by decide, hc1 := Block44800.hc1546961, hpExp := Block44800.hpExp546961, ht := by decide },
  { original := ⟨45017, by norm_num⟩, p := 546977, hp := Block44800.hp546977, r := 532434, t := 277511, hrt := by decide, hc1 := Block44800.hc1546977, hpExp := Block44800.hpExp546977, ht := by decide },
  { original := ⟨45018, by norm_num⟩, p := 547007, hp := Block44800.hp547007, r := 72183, t := 23966, hrt := by decide, hc1 := Block44800.hc1547007, hpExp := Block44800.hpExp547007, ht := by decide },
  { original := ⟨45019, by norm_num⟩, p := 547007, hp := Block44800.hp547007, r := 212444, t := 110934, hrt := by decide, hc1 := Block44800.hc1547007, hpExp := Block44800.hpExp547007, ht := by decide },
  { original := ⟨45020, by norm_num⟩, p := 547007, hp := Block44800.hp547007, r := 390786, t := 412107, hrt := by decide, hc1 := Block44800.hc1547007, hpExp := Block44800.hpExp547007, ht := by decide },
  { original := ⟨45021, by norm_num⟩, p := 547021, hp := Block44800.hp547021, r := 137677, t := 469082, hrt := by decide, hc1 := Block44800.hc1547021, hpExp := Block44800.hpExp547021, ht := by decide },
  { original := ⟨45022, by norm_num⟩, p := 547061, hp := Block44800.hp547061, r := 465676, t := 288011, hrt := by decide, hc1 := Block44800.hc1547061, hpExp := Block44800.hpExp547061, ht := by decide },
  { original := ⟨45023, by norm_num⟩, p := 547061, hp := Block44800.hp547061, r := 477116, t := 484488, hrt := by decide, hc1 := Block44800.hc1547061, hpExp := Block44800.hpExp547061, ht := by decide },
  { original := ⟨45024, by norm_num⟩, p := 547061, hp := Block44800.hp547061, r := 490707, t := 321623, hrt := by decide, hc1 := Block44800.hc1547061, hpExp := Block44800.hpExp547061, ht := by decide },
  { original := ⟨45025, by norm_num⟩, p := 547093, hp := Block44800.hp547093, r := 239049, t := 256815, hrt := by decide, hc1 := Block44800.hc1547093, hpExp := Block44800.hpExp547093, ht := by decide },
  { original := ⟨45026, by norm_num⟩, p := 547097, hp := Block44800.hp547097, r := 307476, t := 287087, hrt := by decide, hc1 := Block44800.hc1547097, hpExp := Block44800.hpExp547097, ht := by decide },
  { original := ⟨45027, by norm_num⟩, p := 547103, hp := Block44800.hp547103, r := 392705, t := 199003, hrt := by decide, hc1 := Block44800.hc1547103, hpExp := Block44800.hpExp547103, ht := by decide },
  { original := ⟨45028, by norm_num⟩, p := 547133, hp := Block44800.hp547133, r := 493094, t := 539100, hrt := by decide, hc1 := Block44800.hc1547133, hpExp := Block44800.hpExp547133, ht := by decide },
  { original := ⟨45029, by norm_num⟩, p := 547171, hp := Block44800.hp547171, r := 237528, t := 293517, hrt := by decide, hc1 := Block44800.hc1547171, hpExp := Block44800.hpExp547171, ht := by decide },
  { original := ⟨45030, by norm_num⟩, p := 547223, hp := Block44800.hp547223, r := 332878, t := 375894, hrt := by decide, hc1 := Block44800.hc1547223, hpExp := Block44800.hpExp547223, ht := by decide },
  { original := ⟨45031, by norm_num⟩, p := 547229, hp := Block44800.hp547229, r := 541032, t := 271191, hrt := by decide, hc1 := Block44800.hc1547229, hpExp := Block44800.hpExp547229, ht := by decide },
  { original := ⟨45032, by norm_num⟩, p := 547237, hp := Block44800.hp547237, r := 248840, t := 218032, hrt := by decide, hc1 := Block44800.hc1547237, hpExp := Block44800.hpExp547237, ht := by decide },
  { original := ⟨45033, by norm_num⟩, p := 547249, hp := Block44800.hp547249, r := 342061, t := 507238, hrt := by decide, hc1 := Block44800.hc1547249, hpExp := Block44800.hpExp547249, ht := by decide },
  { original := ⟨45034, by norm_num⟩, p := 547271, hp := Block44800.hp547271, r := 64376, t := 486740, hrt := by decide, hc1 := Block44800.hc1547271, hpExp := Block44800.hpExp547271, ht := by decide },
  { original := ⟨45035, by norm_num⟩, p := 547291, hp := Block44800.hp547291, r := 111611, t := 138994, hrt := by decide, hc1 := Block44800.hc1547291, hpExp := Block44800.hpExp547291, ht := by decide },
  { original := ⟨45036, by norm_num⟩, p := 547291, hp := Block44800.hp547291, r := 309595, t := 187079, hrt := by decide, hc1 := Block44800.hc1547291, hpExp := Block44800.hpExp547291, ht := by decide },
  { original := ⟨45037, by norm_num⟩, p := 547291, hp := Block44800.hp547291, r := 419416, t := 221218, hrt := by decide, hc1 := Block44800.hc1547291, hpExp := Block44800.hpExp547291, ht := by decide },
  { original := ⟨45038, by norm_num⟩, p := 547301, hp := Block44800.hp547301, r := 86257, t := 475476, hrt := by decide, hc1 := Block44800.hc1547301, hpExp := Block44800.hpExp547301, ht := by decide },
  { original := ⟨45039, by norm_num⟩, p := 547301, hp := Block44800.hp547301, r := 376975, t := 341920, hrt := by decide, hc1 := Block44800.hc1547301, hpExp := Block44800.hpExp547301, ht := by decide },
  { original := ⟨45040, by norm_num⟩, p := 547301, hp := Block44800.hp547301, r := 474600, t := 277206, hrt := by decide, hc1 := Block44800.hc1547301, hpExp := Block44800.hpExp547301, ht := by decide },
  { original := ⟨45041, by norm_num⟩, p := 547373, hp := Block44800.hp547373, r := 70280, t := 207656, hrt := by decide, hc1 := Block44800.hc1547373, hpExp := Block44800.hpExp547373, ht := by decide },
  { original := ⟨45042, by norm_num⟩, p := 547373, hp := Block44800.hp547373, r := 251729, t := 465112, hrt := by decide, hc1 := Block44800.hc1547373, hpExp := Block44800.hpExp547373, ht := by decide },
  { original := ⟨45043, by norm_num⟩, p := 547373, hp := Block44800.hp547373, r := 274477, t := 421978, hrt := by decide, hc1 := Block44800.hc1547373, hpExp := Block44800.hpExp547373, ht := by decide },
  { original := ⟨45044, by norm_num⟩, p := 547387, hp := Block44800.hp547387, r := 303002, t := 322210, hrt := by decide, hc1 := Block44800.hc1547387, hpExp := Block44800.hpExp547387, ht := by decide },
  { original := ⟨45045, by norm_num⟩, p := 547397, hp := Block44800.hp547397, r := 26810, t := 461107, hrt := by decide, hc1 := Block44800.hc1547397, hpExp := Block44800.hpExp547397, ht := by decide },
  { original := ⟨45046, by norm_num⟩, p := 547453, hp := Block44800.hp547453, r := 472973, t := 261187, hrt := by decide, hc1 := Block44800.hc1547453, hpExp := Block44800.hpExp547453, ht := by decide },
  { original := ⟨45047, by norm_num⟩, p := 547483, hp := Block44800.hp547483, r := 531614, t := 59889, hrt := by decide, hc1 := Block44800.hc1547483, hpExp := Block44800.hpExp547483, ht := by decide },
  { original := ⟨45048, by norm_num⟩, p := 547493, hp := Block44800.hp547493, r := 6986, t := 20229, hrt := by decide, hc1 := Block44800.hc1547493, hpExp := Block44800.hpExp547493, ht := by decide },
  { original := ⟨45049, by norm_num⟩, p := 547499, hp := Block44800.hp547499, r := 321383, t := 108362, hrt := by decide, hc1 := Block44800.hc1547499, hpExp := Block44800.hpExp547499, ht := by decide },
  { original := ⟨45050, by norm_num⟩, p := 547501, hp := Block44800.hp547501, r := 238309, t := 68304, hrt := by decide, hc1 := Block44800.hc1547501, hpExp := Block44800.hpExp547501, ht := by decide },
  { original := ⟨45051, by norm_num⟩, p := 547513, hp := Block44800.hp547513, r := 97024, t := 251640, hrt := by decide, hc1 := Block44800.hc1547513, hpExp := Block44800.hpExp547513, ht := by decide },
  { original := ⟨45052, by norm_num⟩, p := 547559, hp := Block44800.hp547559, r := 255114, t := 496154, hrt := by decide, hc1 := Block44800.hc1547559, hpExp := Block44800.hpExp547559, ht := by decide },
  { original := ⟨45053, by norm_num⟩, p := 547577, hp := Block44800.hp547577, r := 131412, t := 499641, hrt := by decide, hc1 := Block44800.hc1547577, hpExp := Block44800.hpExp547577, ht := by decide },
  { original := ⟨45054, by norm_num⟩, p := 547583, hp := Block44800.hp547583, r := 298005, t := 131327, hrt := by decide, hc1 := Block44800.hc1547583, hpExp := Block44800.hpExp547583, ht := by decide },
  { original := ⟨45055, by norm_num⟩, p := 547609, hp := Block44800.hp547609, r := 462255, t := 405487, hrt := by decide, hc1 := Block44800.hc1547609, hpExp := Block44800.hpExp547609, ht := by decide },
  { original := ⟨45056, by norm_num⟩, p := 547627, hp := Block44800.hp547627, r := 184295, t := 361249, hrt := by decide, hc1 := Block44800.hc1547627, hpExp := Block44800.hpExp547627, ht := by decide },
  { original := ⟨45057, by norm_num⟩, p := 547639, hp := Block44800.hp547639, r := 370400, t := 368662, hrt := by decide, hc1 := Block44800.hc1547639, hpExp := Block44800.hpExp547639, ht := by decide },
  { original := ⟨45058, by norm_num⟩, p := 547643, hp := Block44800.hp547643, r := 125060, t := 175278, hrt := by decide, hc1 := Block44800.hc1547643, hpExp := Block44800.hpExp547643, ht := by decide },
  { original := ⟨45059, by norm_num⟩, p := 547643, hp := Block44800.hp547643, r := 197997, t := 134187, hrt := by decide, hc1 := Block44800.hc1547643, hpExp := Block44800.hpExp547643, ht := by decide },
  { original := ⟨45060, by norm_num⟩, p := 547643, hp := Block44800.hp547643, r := 357956, t := 238178, hrt := by decide, hc1 := Block44800.hc1547643, hpExp := Block44800.hpExp547643, ht := by decide },
  { original := ⟨45061, by norm_num⟩, p := 547661, hp := Block44800.hp547661, r := 492428, t := 85630, hrt := by decide, hc1 := Block44800.hc1547661, hpExp := Block44800.hpExp547661, ht := by decide },
  { original := ⟨45062, by norm_num⟩, p := 547661, hp := Block44800.hp547661, r := 511913, t := 334074, hrt := by decide, hc1 := Block44800.hc1547661, hpExp := Block44800.hpExp547661, ht := by decide },
  { original := ⟨45063, by norm_num⟩, p := 547661, hp := Block44800.hp547661, r := 524627, t := 127957, hrt := by decide, hc1 := Block44800.hc1547661, hpExp := Block44800.hpExp547661, ht := by decide },
  { original := ⟨45064, by norm_num⟩, p := 547663, hp := Block44800.hp547663, r := 257155, t := 194173, hrt := by decide, hc1 := Block44800.hc1547663, hpExp := Block44800.hpExp547663, ht := by decide },
  { original := ⟨45065, by norm_num⟩, p := 547681, hp := Block44800.hp547681, r := 291642, t := 20374, hrt := by decide, hc1 := Block44800.hc1547681, hpExp := Block44800.hpExp547681, ht := by decide },
  { original := ⟨45066, by norm_num⟩, p := 547681, hp := Block44800.hp547681, r := 432138, t := 381291, hrt := by decide, hc1 := Block44800.hc1547681, hpExp := Block44800.hpExp547681, ht := by decide },
  { original := ⟨45067, by norm_num⟩, p := 547681, hp := Block44800.hp547681, r := 490702, t := 146016, hrt := by decide, hc1 := Block44800.hc1547681, hpExp := Block44800.hpExp547681, ht := by decide },
  { original := ⟨45068, by norm_num⟩, p := 547727, hp := Block44800.hp547727, r := 353695, t := 527181, hrt := by decide, hc1 := Block44800.hc1547727, hpExp := Block44800.hpExp547727, ht := by decide },
  { original := ⟨45069, by norm_num⟩, p := 547741, hp := Block44800.hp547741, r := 258540, t := 446208, hrt := by decide, hc1 := Block44800.hc1547741, hpExp := Block44800.hpExp547741, ht := by decide },
  { original := ⟨45070, by norm_num⟩, p := 547747, hp := Block44800.hp547747, r := 138006, t := 88814, hrt := by decide, hc1 := Block44800.hc1547747, hpExp := Block44800.hpExp547747, ht := by decide },
  { original := ⟨45071, by norm_num⟩, p := 547747, hp := Block44800.hp547747, r := 180274, t := 377955, hrt := by decide, hc1 := Block44800.hc1547747, hpExp := Block44800.hpExp547747, ht := by decide },
  { original := ⟨45072, by norm_num⟩, p := 547747, hp := Block44800.hp547747, r := 347591, t := 80978, hrt := by decide, hc1 := Block44800.hc1547747, hpExp := Block44800.hpExp547747, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime44800 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert44800 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert44800_original : CertSeq 44800 cert44800 := by intro i; fin_cases i <;> rfl

theorem cert44800_rawRoot (i : Fin 256) : rawEval (cert44800 i).p (cert44800 i).r = 0 := by
  exact cert_rawRoot (cert44800 i)

@[simp] theorem prime44800_absNorm (i : Fin 256) :
    (prime44800 i).asIdeal.absNorm = (cert44800 i).p := by
  simp [prime44800]

@[simp] theorem prime44800_inertiaDeg (i : Fin 256) :
    (prime44800 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime44800]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert44800_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert44800_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime44800_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime44800_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
