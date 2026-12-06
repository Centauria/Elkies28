import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block67328
theorem hp848227 : Nat.Prime 848227 := by norm_num
theorem hc1848227 : (K28Cubic.c1 : ZMod 848227) ≠ 0 := by decide
theorem hpExp848227 : ¬ 848227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848269 : Nat.Prime 848269 := by norm_num
theorem hc1848269 : (K28Cubic.c1 : ZMod 848269) ≠ 0 := by decide
theorem hpExp848269 : ¬ 848269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848273 : Nat.Prime 848273 := by norm_num
theorem hc1848273 : (K28Cubic.c1 : ZMod 848273) ≠ 0 := by decide
theorem hpExp848273 : ¬ 848273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848297 : Nat.Prime 848297 := by norm_num
theorem hc1848297 : (K28Cubic.c1 : ZMod 848297) ≠ 0 := by decide
theorem hpExp848297 : ¬ 848297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848321 : Nat.Prime 848321 := by norm_num
theorem hc1848321 : (K28Cubic.c1 : ZMod 848321) ≠ 0 := by decide
theorem hpExp848321 : ¬ 848321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848359 : Nat.Prime 848359 := by norm_num
theorem hc1848359 : (K28Cubic.c1 : ZMod 848359) ≠ 0 := by decide
theorem hpExp848359 : ¬ 848359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848363 : Nat.Prime 848363 := by norm_num
theorem hc1848363 : (K28Cubic.c1 : ZMod 848363) ≠ 0 := by decide
theorem hpExp848363 : ¬ 848363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848383 : Nat.Prime 848383 := by norm_num
theorem hc1848383 : (K28Cubic.c1 : ZMod 848383) ≠ 0 := by decide
theorem hpExp848383 : ¬ 848383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848387 : Nat.Prime 848387 := by norm_num
theorem hc1848387 : (K28Cubic.c1 : ZMod 848387) ≠ 0 := by decide
theorem hpExp848387 : ¬ 848387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848423 : Nat.Prime 848423 := by norm_num
theorem hc1848423 : (K28Cubic.c1 : ZMod 848423) ≠ 0 := by decide
theorem hpExp848423 : ¬ 848423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848429 : Nat.Prime 848429 := by norm_num
theorem hc1848429 : (K28Cubic.c1 : ZMod 848429) ≠ 0 := by decide
theorem hpExp848429 : ¬ 848429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848461 : Nat.Prime 848461 := by norm_num
theorem hc1848461 : (K28Cubic.c1 : ZMod 848461) ≠ 0 := by decide
theorem hpExp848461 : ¬ 848461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848467 : Nat.Prime 848467 := by norm_num
theorem hc1848467 : (K28Cubic.c1 : ZMod 848467) ≠ 0 := by decide
theorem hpExp848467 : ¬ 848467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848473 : Nat.Prime 848473 := by norm_num
theorem hc1848473 : (K28Cubic.c1 : ZMod 848473) ≠ 0 := by decide
theorem hpExp848473 : ¬ 848473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848489 : Nat.Prime 848489 := by norm_num
theorem hc1848489 : (K28Cubic.c1 : ZMod 848489) ≠ 0 := by decide
theorem hpExp848489 : ¬ 848489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848531 : Nat.Prime 848531 := by norm_num
theorem hc1848531 : (K28Cubic.c1 : ZMod 848531) ≠ 0 := by decide
theorem hpExp848531 : ¬ 848531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848567 : Nat.Prime 848567 := by norm_num
theorem hc1848567 : (K28Cubic.c1 : ZMod 848567) ≠ 0 := by decide
theorem hpExp848567 : ¬ 848567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848579 : Nat.Prime 848579 := by norm_num
theorem hc1848579 : (K28Cubic.c1 : ZMod 848579) ≠ 0 := by decide
theorem hpExp848579 : ¬ 848579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848593 : Nat.Prime 848593 := by norm_num
theorem hc1848593 : (K28Cubic.c1 : ZMod 848593) ≠ 0 := by decide
theorem hpExp848593 : ¬ 848593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848599 : Nat.Prime 848599 := by norm_num
theorem hc1848599 : (K28Cubic.c1 : ZMod 848599) ≠ 0 := by decide
theorem hpExp848599 : ¬ 848599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848611 : Nat.Prime 848611 := by norm_num
theorem hc1848611 : (K28Cubic.c1 : ZMod 848611) ≠ 0 := by decide
theorem hpExp848611 : ¬ 848611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848671 : Nat.Prime 848671 := by norm_num
theorem hc1848671 : (K28Cubic.c1 : ZMod 848671) ≠ 0 := by decide
theorem hpExp848671 : ¬ 848671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848681 : Nat.Prime 848681 := by norm_num
theorem hc1848681 : (K28Cubic.c1 : ZMod 848681) ≠ 0 := by decide
theorem hpExp848681 : ¬ 848681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848699 : Nat.Prime 848699 := by norm_num
theorem hc1848699 : (K28Cubic.c1 : ZMod 848699) ≠ 0 := by decide
theorem hpExp848699 : ¬ 848699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848713 : Nat.Prime 848713 := by norm_num
theorem hc1848713 : (K28Cubic.c1 : ZMod 848713) ≠ 0 := by decide
theorem hpExp848713 : ¬ 848713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848747 : Nat.Prime 848747 := by norm_num
theorem hc1848747 : (K28Cubic.c1 : ZMod 848747) ≠ 0 := by decide
theorem hpExp848747 : ¬ 848747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848761 : Nat.Prime 848761 := by norm_num
theorem hc1848761 : (K28Cubic.c1 : ZMod 848761) ≠ 0 := by decide
theorem hpExp848761 : ¬ 848761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848791 : Nat.Prime 848791 := by norm_num
theorem hc1848791 : (K28Cubic.c1 : ZMod 848791) ≠ 0 := by decide
theorem hpExp848791 : ¬ 848791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848797 : Nat.Prime 848797 := by norm_num
theorem hc1848797 : (K28Cubic.c1 : ZMod 848797) ≠ 0 := by decide
theorem hpExp848797 : ¬ 848797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848803 : Nat.Prime 848803 := by norm_num
theorem hc1848803 : (K28Cubic.c1 : ZMod 848803) ≠ 0 := by decide
theorem hpExp848803 : ¬ 848803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848807 : Nat.Prime 848807 := by norm_num
theorem hc1848807 : (K28Cubic.c1 : ZMod 848807) ≠ 0 := by decide
theorem hpExp848807 : ¬ 848807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848839 : Nat.Prime 848839 := by norm_num
theorem hc1848839 : (K28Cubic.c1 : ZMod 848839) ≠ 0 := by decide
theorem hpExp848839 : ¬ 848839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848843 : Nat.Prime 848843 := by norm_num
theorem hc1848843 : (K28Cubic.c1 : ZMod 848843) ≠ 0 := by decide
theorem hpExp848843 : ¬ 848843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848857 : Nat.Prime 848857 := by norm_num
theorem hc1848857 : (K28Cubic.c1 : ZMod 848857) ≠ 0 := by decide
theorem hpExp848857 : ¬ 848857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848879 : Nat.Prime 848879 := by norm_num
theorem hc1848879 : (K28Cubic.c1 : ZMod 848879) ≠ 0 := by decide
theorem hpExp848879 : ¬ 848879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848893 : Nat.Prime 848893 := by norm_num
theorem hc1848893 : (K28Cubic.c1 : ZMod 848893) ≠ 0 := by decide
theorem hpExp848893 : ¬ 848893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848909 : Nat.Prime 848909 := by norm_num
theorem hc1848909 : (K28Cubic.c1 : ZMod 848909) ≠ 0 := by decide
theorem hpExp848909 : ¬ 848909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848921 : Nat.Prime 848921 := by norm_num
theorem hc1848921 : (K28Cubic.c1 : ZMod 848921) ≠ 0 := by decide
theorem hpExp848921 : ¬ 848921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848927 : Nat.Prime 848927 := by norm_num
theorem hc1848927 : (K28Cubic.c1 : ZMod 848927) ≠ 0 := by decide
theorem hpExp848927 : ¬ 848927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848959 : Nat.Prime 848959 := by norm_num
theorem hc1848959 : (K28Cubic.c1 : ZMod 848959) ≠ 0 := by decide
theorem hpExp848959 : ¬ 848959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp848983 : Nat.Prime 848983 := by norm_num
theorem hc1848983 : (K28Cubic.c1 : ZMod 848983) ≠ 0 := by decide
theorem hpExp848983 : ¬ 848983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 848983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849047 : Nat.Prime 849047 := by norm_num
theorem hc1849047 : (K28Cubic.c1 : ZMod 849047) ≠ 0 := by decide
theorem hpExp849047 : ¬ 849047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849049 : Nat.Prime 849049 := by norm_num
theorem hc1849049 : (K28Cubic.c1 : ZMod 849049) ≠ 0 := by decide
theorem hpExp849049 : ¬ 849049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849083 : Nat.Prime 849083 := by norm_num
theorem hc1849083 : (K28Cubic.c1 : ZMod 849083) ≠ 0 := by decide
theorem hpExp849083 : ¬ 849083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849097 : Nat.Prime 849097 := by norm_num
theorem hc1849097 : (K28Cubic.c1 : ZMod 849097) ≠ 0 := by decide
theorem hpExp849097 : ¬ 849097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849103 : Nat.Prime 849103 := by norm_num
theorem hc1849103 : (K28Cubic.c1 : ZMod 849103) ≠ 0 := by decide
theorem hpExp849103 : ¬ 849103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849127 : Nat.Prime 849127 := by norm_num
theorem hc1849127 : (K28Cubic.c1 : ZMod 849127) ≠ 0 := by decide
theorem hpExp849127 : ¬ 849127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849131 : Nat.Prime 849131 := by norm_num
theorem hc1849131 : (K28Cubic.c1 : ZMod 849131) ≠ 0 := by decide
theorem hpExp849131 : ¬ 849131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849143 : Nat.Prime 849143 := by norm_num
theorem hc1849143 : (K28Cubic.c1 : ZMod 849143) ≠ 0 := by decide
theorem hpExp849143 : ¬ 849143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849161 : Nat.Prime 849161 := by norm_num
theorem hc1849161 : (K28Cubic.c1 : ZMod 849161) ≠ 0 := by decide
theorem hpExp849161 : ¬ 849161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849179 : Nat.Prime 849179 := by norm_num
theorem hc1849179 : (K28Cubic.c1 : ZMod 849179) ≠ 0 := by decide
theorem hpExp849179 : ¬ 849179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849197 : Nat.Prime 849197 := by norm_num
theorem hc1849197 : (K28Cubic.c1 : ZMod 849197) ≠ 0 := by decide
theorem hpExp849197 : ¬ 849197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849203 : Nat.Prime 849203 := by norm_num
theorem hc1849203 : (K28Cubic.c1 : ZMod 849203) ≠ 0 := by decide
theorem hpExp849203 : ¬ 849203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849271 : Nat.Prime 849271 := by norm_num
theorem hc1849271 : (K28Cubic.c1 : ZMod 849271) ≠ 0 := by decide
theorem hpExp849271 : ¬ 849271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849301 : Nat.Prime 849301 := by norm_num
theorem hc1849301 : (K28Cubic.c1 : ZMod 849301) ≠ 0 := by decide
theorem hpExp849301 : ¬ 849301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849311 : Nat.Prime 849311 := by norm_num
theorem hc1849311 : (K28Cubic.c1 : ZMod 849311) ≠ 0 := by decide
theorem hpExp849311 : ¬ 849311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849349 : Nat.Prime 849349 := by norm_num
theorem hc1849349 : (K28Cubic.c1 : ZMod 849349) ≠ 0 := by decide
theorem hpExp849349 : ¬ 849349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849353 : Nat.Prime 849353 := by norm_num
theorem hc1849353 : (K28Cubic.c1 : ZMod 849353) ≠ 0 := by decide
theorem hpExp849353 : ¬ 849353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849419 : Nat.Prime 849419 := by norm_num
theorem hc1849419 : (K28Cubic.c1 : ZMod 849419) ≠ 0 := by decide
theorem hpExp849419 : ¬ 849419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849427 : Nat.Prime 849427 := by norm_num
theorem hc1849427 : (K28Cubic.c1 : ZMod 849427) ≠ 0 := by decide
theorem hpExp849427 : ¬ 849427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849461 : Nat.Prime 849461 := by norm_num
theorem hc1849461 : (K28Cubic.c1 : ZMod 849461) ≠ 0 := by decide
theorem hpExp849461 : ¬ 849461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849533 : Nat.Prime 849533 := by norm_num
theorem hc1849533 : (K28Cubic.c1 : ZMod 849533) ≠ 0 := by decide
theorem hpExp849533 : ¬ 849533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849539 : Nat.Prime 849539 := by norm_num
theorem hc1849539 : (K28Cubic.c1 : ZMod 849539) ≠ 0 := by decide
theorem hpExp849539 : ¬ 849539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849571 : Nat.Prime 849571 := by norm_num
theorem hc1849571 : (K28Cubic.c1 : ZMod 849571) ≠ 0 := by decide
theorem hpExp849571 : ¬ 849571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849593 : Nat.Prime 849593 := by norm_num
theorem hc1849593 : (K28Cubic.c1 : ZMod 849593) ≠ 0 := by decide
theorem hpExp849593 : ¬ 849593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849601 : Nat.Prime 849601 := by norm_num
theorem hc1849601 : (K28Cubic.c1 : ZMod 849601) ≠ 0 := by decide
theorem hpExp849601 : ¬ 849601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849649 : Nat.Prime 849649 := by norm_num
theorem hc1849649 : (K28Cubic.c1 : ZMod 849649) ≠ 0 := by decide
theorem hpExp849649 : ¬ 849649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849691 : Nat.Prime 849691 := by norm_num
theorem hc1849691 : (K28Cubic.c1 : ZMod 849691) ≠ 0 := by decide
theorem hpExp849691 : ¬ 849691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849703 : Nat.Prime 849703 := by norm_num
theorem hc1849703 : (K28Cubic.c1 : ZMod 849703) ≠ 0 := by decide
theorem hpExp849703 : ¬ 849703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849727 : Nat.Prime 849727 := by norm_num
theorem hc1849727 : (K28Cubic.c1 : ZMod 849727) ≠ 0 := by decide
theorem hpExp849727 : ¬ 849727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849731 : Nat.Prime 849731 := by norm_num
theorem hc1849731 : (K28Cubic.c1 : ZMod 849731) ≠ 0 := by decide
theorem hpExp849731 : ¬ 849731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849733 : Nat.Prime 849733 := by norm_num
theorem hc1849733 : (K28Cubic.c1 : ZMod 849733) ≠ 0 := by decide
theorem hpExp849733 : ¬ 849733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849743 : Nat.Prime 849743 := by norm_num
theorem hc1849743 : (K28Cubic.c1 : ZMod 849743) ≠ 0 := by decide
theorem hpExp849743 : ¬ 849743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849763 : Nat.Prime 849763 := by norm_num
theorem hc1849763 : (K28Cubic.c1 : ZMod 849763) ≠ 0 := by decide
theorem hpExp849763 : ¬ 849763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849767 : Nat.Prime 849767 := by norm_num
theorem hc1849767 : (K28Cubic.c1 : ZMod 849767) ≠ 0 := by decide
theorem hpExp849767 : ¬ 849767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849833 : Nat.Prime 849833 := by norm_num
theorem hc1849833 : (K28Cubic.c1 : ZMod 849833) ≠ 0 := by decide
theorem hpExp849833 : ¬ 849833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849839 : Nat.Prime 849839 := by norm_num
theorem hc1849839 : (K28Cubic.c1 : ZMod 849839) ≠ 0 := by decide
theorem hpExp849839 : ¬ 849839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849883 : Nat.Prime 849883 := by norm_num
theorem hc1849883 : (K28Cubic.c1 : ZMod 849883) ≠ 0 := by decide
theorem hpExp849883 : ¬ 849883 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849883 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849923 : Nat.Prime 849923 := by norm_num
theorem hc1849923 : (K28Cubic.c1 : ZMod 849923) ≠ 0 := by decide
theorem hpExp849923 : ¬ 849923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849943 : Nat.Prime 849943 := by norm_num
theorem hc1849943 : (K28Cubic.c1 : ZMod 849943) ≠ 0 := by decide
theorem hpExp849943 : ¬ 849943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849967 : Nat.Prime 849967 := by norm_num
theorem hc1849967 : (K28Cubic.c1 : ZMod 849967) ≠ 0 := by decide
theorem hpExp849967 : ¬ 849967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849973 : Nat.Prime 849973 := by norm_num
theorem hc1849973 : (K28Cubic.c1 : ZMod 849973) ≠ 0 := by decide
theorem hpExp849973 : ¬ 849973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp849991 : Nat.Prime 849991 := by norm_num
theorem hc1849991 : (K28Cubic.c1 : ZMod 849991) ≠ 0 := by decide
theorem hpExp849991 : ¬ 849991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 849991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850027 : Nat.Prime 850027 := by norm_num
theorem hc1850027 : (K28Cubic.c1 : ZMod 850027) ≠ 0 := by decide
theorem hpExp850027 : ¬ 850027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850043 : Nat.Prime 850043 := by norm_num
theorem hc1850043 : (K28Cubic.c1 : ZMod 850043) ≠ 0 := by decide
theorem hpExp850043 : ¬ 850043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850061 : Nat.Prime 850061 := by norm_num
theorem hc1850061 : (K28Cubic.c1 : ZMod 850061) ≠ 0 := by decide
theorem hpExp850061 : ¬ 850061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850063 : Nat.Prime 850063 := by norm_num
theorem hc1850063 : (K28Cubic.c1 : ZMod 850063) ≠ 0 := by decide
theorem hpExp850063 : ¬ 850063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850081 : Nat.Prime 850081 := by norm_num
theorem hc1850081 : (K28Cubic.c1 : ZMod 850081) ≠ 0 := by decide
theorem hpExp850081 : ¬ 850081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850093 : Nat.Prime 850093 := by norm_num
theorem hc1850093 : (K28Cubic.c1 : ZMod 850093) ≠ 0 := by decide
theorem hpExp850093 : ¬ 850093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850121 : Nat.Prime 850121 := by norm_num
theorem hc1850121 : (K28Cubic.c1 : ZMod 850121) ≠ 0 := by decide
theorem hpExp850121 : ¬ 850121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850147 : Nat.Prime 850147 := by norm_num
theorem hc1850147 : (K28Cubic.c1 : ZMod 850147) ≠ 0 := by decide
theorem hpExp850147 : ¬ 850147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850177 : Nat.Prime 850177 := by norm_num
theorem hc1850177 : (K28Cubic.c1 : ZMod 850177) ≠ 0 := by decide
theorem hpExp850177 : ¬ 850177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850181 : Nat.Prime 850181 := by norm_num
theorem hc1850181 : (K28Cubic.c1 : ZMod 850181) ≠ 0 := by decide
theorem hpExp850181 : ¬ 850181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850189 : Nat.Prime 850189 := by norm_num
theorem hc1850189 : (K28Cubic.c1 : ZMod 850189) ≠ 0 := by decide
theorem hpExp850189 : ¬ 850189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850243 : Nat.Prime 850243 := by norm_num
theorem hc1850243 : (K28Cubic.c1 : ZMod 850243) ≠ 0 := by decide
theorem hpExp850243 : ¬ 850243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850271 : Nat.Prime 850271 := by norm_num
theorem hc1850271 : (K28Cubic.c1 : ZMod 850271) ≠ 0 := by decide
theorem hpExp850271 : ¬ 850271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850301 : Nat.Prime 850301 := by norm_num
theorem hc1850301 : (K28Cubic.c1 : ZMod 850301) ≠ 0 := by decide
theorem hpExp850301 : ¬ 850301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850303 : Nat.Prime 850303 := by norm_num
theorem hc1850303 : (K28Cubic.c1 : ZMod 850303) ≠ 0 := by decide
theorem hpExp850303 : ¬ 850303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850331 : Nat.Prime 850331 := by norm_num
theorem hc1850331 : (K28Cubic.c1 : ZMod 850331) ≠ 0 := by decide
theorem hpExp850331 : ¬ 850331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850337 : Nat.Prime 850337 := by norm_num
theorem hc1850337 : (K28Cubic.c1 : ZMod 850337) ≠ 0 := by decide
theorem hpExp850337 : ¬ 850337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850351 : Nat.Prime 850351 := by norm_num
theorem hc1850351 : (K28Cubic.c1 : ZMod 850351) ≠ 0 := by decide
theorem hpExp850351 : ¬ 850351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850397 : Nat.Prime 850397 := by norm_num
theorem hc1850397 : (K28Cubic.c1 : ZMod 850397) ≠ 0 := by decide
theorem hpExp850397 : ¬ 850397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850427 : Nat.Prime 850427 := by norm_num
theorem hc1850427 : (K28Cubic.c1 : ZMod 850427) ≠ 0 := by decide
theorem hpExp850427 : ¬ 850427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850433 : Nat.Prime 850433 := by norm_num
theorem hc1850433 : (K28Cubic.c1 : ZMod 850433) ≠ 0 := by decide
theorem hpExp850433 : ¬ 850433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850453 : Nat.Prime 850453 := by norm_num
theorem hc1850453 : (K28Cubic.c1 : ZMod 850453) ≠ 0 := by decide
theorem hpExp850453 : ¬ 850453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850457 : Nat.Prime 850457 := by norm_num
theorem hc1850457 : (K28Cubic.c1 : ZMod 850457) ≠ 0 := by decide
theorem hpExp850457 : ¬ 850457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850529 : Nat.Prime 850529 := by norm_num
theorem hc1850529 : (K28Cubic.c1 : ZMod 850529) ≠ 0 := by decide
theorem hpExp850529 : ¬ 850529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850567 : Nat.Prime 850567 := by norm_num
theorem hc1850567 : (K28Cubic.c1 : ZMod 850567) ≠ 0 := by decide
theorem hpExp850567 : ¬ 850567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850571 : Nat.Prime 850571 := by norm_num
theorem hc1850571 : (K28Cubic.c1 : ZMod 850571) ≠ 0 := by decide
theorem hpExp850571 : ¬ 850571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850613 : Nat.Prime 850613 := by norm_num
theorem hc1850613 : (K28Cubic.c1 : ZMod 850613) ≠ 0 := by decide
theorem hpExp850613 : ¬ 850613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850631 : Nat.Prime 850631 := by norm_num
theorem hc1850631 : (K28Cubic.c1 : ZMod 850631) ≠ 0 := by decide
theorem hpExp850631 : ¬ 850631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850637 : Nat.Prime 850637 := by norm_num
theorem hc1850637 : (K28Cubic.c1 : ZMod 850637) ≠ 0 := by decide
theorem hpExp850637 : ¬ 850637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850673 : Nat.Prime 850673 := by norm_num
theorem hc1850673 : (K28Cubic.c1 : ZMod 850673) ≠ 0 := by decide
theorem hpExp850673 : ¬ 850673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850691 : Nat.Prime 850691 := by norm_num
theorem hc1850691 : (K28Cubic.c1 : ZMod 850691) ≠ 0 := by decide
theorem hpExp850691 : ¬ 850691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850711 : Nat.Prime 850711 := by norm_num
theorem hc1850711 : (K28Cubic.c1 : ZMod 850711) ≠ 0 := by decide
theorem hpExp850711 : ¬ 850711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850727 : Nat.Prime 850727 := by norm_num
theorem hc1850727 : (K28Cubic.c1 : ZMod 850727) ≠ 0 := by decide
theorem hpExp850727 : ¬ 850727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850753 : Nat.Prime 850753 := by norm_num
theorem hc1850753 : (K28Cubic.c1 : ZMod 850753) ≠ 0 := by decide
theorem hpExp850753 : ¬ 850753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850807 : Nat.Prime 850807 := by norm_num
theorem hc1850807 : (K28Cubic.c1 : ZMod 850807) ≠ 0 := by decide
theorem hpExp850807 : ¬ 850807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850849 : Nat.Prime 850849 := by norm_num
theorem hc1850849 : (K28Cubic.c1 : ZMod 850849) ≠ 0 := by decide
theorem hpExp850849 : ¬ 850849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850853 : Nat.Prime 850853 := by norm_num
theorem hc1850853 : (K28Cubic.c1 : ZMod 850853) ≠ 0 := by decide
theorem hpExp850853 : ¬ 850853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850897 : Nat.Prime 850897 := by norm_num
theorem hc1850897 : (K28Cubic.c1 : ZMod 850897) ≠ 0 := by decide
theorem hpExp850897 : ¬ 850897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850943 : Nat.Prime 850943 := by norm_num
theorem hc1850943 : (K28Cubic.c1 : ZMod 850943) ≠ 0 := by decide
theorem hpExp850943 : ¬ 850943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850951 : Nat.Prime 850951 := by norm_num
theorem hc1850951 : (K28Cubic.c1 : ZMod 850951) ≠ 0 := by decide
theorem hpExp850951 : ¬ 850951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp850979 : Nat.Prime 850979 := by norm_num
theorem hc1850979 : (K28Cubic.c1 : ZMod 850979) ≠ 0 := by decide
theorem hpExp850979 : ¬ 850979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 850979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851009 : Nat.Prime 851009 := by norm_num
theorem hc1851009 : (K28Cubic.c1 : ZMod 851009) ≠ 0 := by decide
theorem hpExp851009 : ¬ 851009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851017 : Nat.Prime 851017 := by norm_num
theorem hc1851017 : (K28Cubic.c1 : ZMod 851017) ≠ 0 := by decide
theorem hpExp851017 : ¬ 851017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851033 : Nat.Prime 851033 := by norm_num
theorem hc1851033 : (K28Cubic.c1 : ZMod 851033) ≠ 0 := by decide
theorem hpExp851033 : ¬ 851033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851041 : Nat.Prime 851041 := by norm_num
theorem hc1851041 : (K28Cubic.c1 : ZMod 851041) ≠ 0 := by decide
theorem hpExp851041 : ¬ 851041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851057 : Nat.Prime 851057 := by norm_num
theorem hc1851057 : (K28Cubic.c1 : ZMod 851057) ≠ 0 := by decide
theorem hpExp851057 : ¬ 851057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851087 : Nat.Prime 851087 := by norm_num
theorem hc1851087 : (K28Cubic.c1 : ZMod 851087) ≠ 0 := by decide
theorem hpExp851087 : ¬ 851087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851093 : Nat.Prime 851093 := by norm_num
theorem hc1851093 : (K28Cubic.c1 : ZMod 851093) ≠ 0 := by decide
theorem hpExp851093 : ¬ 851093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851113 : Nat.Prime 851113 := by norm_num
theorem hc1851113 : (K28Cubic.c1 : ZMod 851113) ≠ 0 := by decide
theorem hpExp851113 : ¬ 851113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851117 : Nat.Prime 851117 := by norm_num
theorem hc1851117 : (K28Cubic.c1 : ZMod 851117) ≠ 0 := by decide
theorem hpExp851117 : ¬ 851117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851131 : Nat.Prime 851131 := by norm_num
theorem hc1851131 : (K28Cubic.c1 : ZMod 851131) ≠ 0 := by decide
theorem hpExp851131 : ¬ 851131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851159 : Nat.Prime 851159 := by norm_num
theorem hc1851159 : (K28Cubic.c1 : ZMod 851159) ≠ 0 := by decide
theorem hpExp851159 : ¬ 851159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851171 : Nat.Prime 851171 := by norm_num
theorem hc1851171 : (K28Cubic.c1 : ZMod 851171) ≠ 0 := by decide
theorem hpExp851171 : ¬ 851171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851177 : Nat.Prime 851177 := by norm_num
theorem hc1851177 : (K28Cubic.c1 : ZMod 851177) ≠ 0 := by decide
theorem hpExp851177 : ¬ 851177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851197 : Nat.Prime 851197 := by norm_num
theorem hc1851197 : (K28Cubic.c1 : ZMod 851197) ≠ 0 := by decide
theorem hpExp851197 : ¬ 851197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851203 : Nat.Prime 851203 := by norm_num
theorem hc1851203 : (K28Cubic.c1 : ZMod 851203) ≠ 0 := by decide
theorem hpExp851203 : ¬ 851203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851273 : Nat.Prime 851273 := by norm_num
theorem hc1851273 : (K28Cubic.c1 : ZMod 851273) ≠ 0 := by decide
theorem hpExp851273 : ¬ 851273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851293 : Nat.Prime 851293 := by norm_num
theorem hc1851293 : (K28Cubic.c1 : ZMod 851293) ≠ 0 := by decide
theorem hpExp851293 : ¬ 851293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851321 : Nat.Prime 851321 := by norm_num
theorem hc1851321 : (K28Cubic.c1 : ZMod 851321) ≠ 0 := by decide
theorem hpExp851321 : ¬ 851321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851351 : Nat.Prime 851351 := by norm_num
theorem hc1851351 : (K28Cubic.c1 : ZMod 851351) ≠ 0 := by decide
theorem hpExp851351 : ¬ 851351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851359 : Nat.Prime 851359 := by norm_num
theorem hc1851359 : (K28Cubic.c1 : ZMod 851359) ≠ 0 := by decide
theorem hpExp851359 : ¬ 851359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851363 : Nat.Prime 851363 := by norm_num
theorem hc1851363 : (K28Cubic.c1 : ZMod 851363) ≠ 0 := by decide
theorem hpExp851363 : ¬ 851363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851381 : Nat.Prime 851381 := by norm_num
theorem hc1851381 : (K28Cubic.c1 : ZMod 851381) ≠ 0 := by decide
theorem hpExp851381 : ¬ 851381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851393 : Nat.Prime 851393 := by norm_num
theorem hc1851393 : (K28Cubic.c1 : ZMod 851393) ≠ 0 := by decide
theorem hpExp851393 : ¬ 851393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851401 : Nat.Prime 851401 := by norm_num
theorem hc1851401 : (K28Cubic.c1 : ZMod 851401) ≠ 0 := by decide
theorem hpExp851401 : ¬ 851401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851413 : Nat.Prime 851413 := by norm_num
theorem hc1851413 : (K28Cubic.c1 : ZMod 851413) ≠ 0 := by decide
theorem hpExp851413 : ¬ 851413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851491 : Nat.Prime 851491 := by norm_num
theorem hc1851491 : (K28Cubic.c1 : ZMod 851491) ≠ 0 := by decide
theorem hpExp851491 : ¬ 851491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851507 : Nat.Prime 851507 := by norm_num
theorem hc1851507 : (K28Cubic.c1 : ZMod 851507) ≠ 0 := by decide
theorem hpExp851507 : ¬ 851507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851537 : Nat.Prime 851537 := by norm_num
theorem hc1851537 : (K28Cubic.c1 : ZMod 851537) ≠ 0 := by decide
theorem hpExp851537 : ¬ 851537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851569 : Nat.Prime 851569 := by norm_num
theorem hc1851569 : (K28Cubic.c1 : ZMod 851569) ≠ 0 := by decide
theorem hpExp851569 : ¬ 851569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851573 : Nat.Prime 851573 := by norm_num
theorem hc1851573 : (K28Cubic.c1 : ZMod 851573) ≠ 0 := by decide
theorem hpExp851573 : ¬ 851573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851597 : Nat.Prime 851597 := by norm_num
theorem hc1851597 : (K28Cubic.c1 : ZMod 851597) ≠ 0 := by decide
theorem hpExp851597 : ¬ 851597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851603 : Nat.Prime 851603 := by norm_num
theorem hc1851603 : (K28Cubic.c1 : ZMod 851603) ≠ 0 := by decide
theorem hpExp851603 : ¬ 851603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851633 : Nat.Prime 851633 := by norm_num
theorem hc1851633 : (K28Cubic.c1 : ZMod 851633) ≠ 0 := by decide
theorem hpExp851633 : ¬ 851633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851639 : Nat.Prime 851639 := by norm_num
theorem hc1851639 : (K28Cubic.c1 : ZMod 851639) ≠ 0 := by decide
theorem hpExp851639 : ¬ 851639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851659 : Nat.Prime 851659 := by norm_num
theorem hc1851659 : (K28Cubic.c1 : ZMod 851659) ≠ 0 := by decide
theorem hpExp851659 : ¬ 851659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851671 : Nat.Prime 851671 := by norm_num
theorem hc1851671 : (K28Cubic.c1 : ZMod 851671) ≠ 0 := by decide
theorem hpExp851671 : ¬ 851671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851677 : Nat.Prime 851677 := by norm_num
theorem hc1851677 : (K28Cubic.c1 : ZMod 851677) ≠ 0 := by decide
theorem hpExp851677 : ¬ 851677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851723 : Nat.Prime 851723 := by norm_num
theorem hc1851723 : (K28Cubic.c1 : ZMod 851723) ≠ 0 := by decide
theorem hpExp851723 : ¬ 851723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851749 : Nat.Prime 851749 := by norm_num
theorem hc1851749 : (K28Cubic.c1 : ZMod 851749) ≠ 0 := by decide
theorem hpExp851749 : ¬ 851749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851761 : Nat.Prime 851761 := by norm_num
theorem hc1851761 : (K28Cubic.c1 : ZMod 851761) ≠ 0 := by decide
theorem hpExp851761 : ¬ 851761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851803 : Nat.Prime 851803 := by norm_num
theorem hc1851803 : (K28Cubic.c1 : ZMod 851803) ≠ 0 := by decide
theorem hpExp851803 : ¬ 851803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851813 : Nat.Prime 851813 := by norm_num
theorem hc1851813 : (K28Cubic.c1 : ZMod 851813) ≠ 0 := by decide
theorem hpExp851813 : ¬ 851813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851821 : Nat.Prime 851821 := by norm_num
theorem hc1851821 : (K28Cubic.c1 : ZMod 851821) ≠ 0 := by decide
theorem hpExp851821 : ¬ 851821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851831 : Nat.Prime 851831 := by norm_num
theorem hc1851831 : (K28Cubic.c1 : ZMod 851831) ≠ 0 := by decide
theorem hpExp851831 : ¬ 851831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851843 : Nat.Prime 851843 := by norm_num
theorem hc1851843 : (K28Cubic.c1 : ZMod 851843) ≠ 0 := by decide
theorem hpExp851843 : ¬ 851843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp851863 : Nat.Prime 851863 := by norm_num
theorem hc1851863 : (K28Cubic.c1 : ZMod 851863) ≠ 0 := by decide
theorem hpExp851863 : ¬ 851863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 851863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block67328

/-- Raw-root certificates 67328 through 67583; original columns are stored explicitly. -/
def cert67328 : Fin 256 → RootCert := ![
  { original := ⟨67345, by norm_num⟩, p := 848227, hp := Block67328.hp848227, r := 259645, t := 242503, hrt := by decide, hc1 := Block67328.hc1848227, hpExp := Block67328.hpExp848227, ht := by decide },
  { original := ⟨67346, by norm_num⟩, p := 848269, hp := Block67328.hp848269, r := 822387, t := 176469, hrt := by decide, hc1 := Block67328.hc1848269, hpExp := Block67328.hpExp848269, ht := by decide },
  { original := ⟨67347, by norm_num⟩, p := 848273, hp := Block67328.hp848273, r := 492425, t := 560290, hrt := by decide, hc1 := Block67328.hc1848273, hpExp := Block67328.hpExp848273, ht := by decide },
  { original := ⟨67348, by norm_num⟩, p := 848297, hp := Block67328.hp848297, r := 749625, t := 151893, hrt := by decide, hc1 := Block67328.hc1848297, hpExp := Block67328.hpExp848297, ht := by decide },
  { original := ⟨67349, by norm_num⟩, p := 848321, hp := Block67328.hp848321, r := 351880, t := 823156, hrt := by decide, hc1 := Block67328.hc1848321, hpExp := Block67328.hpExp848321, ht := by decide },
  { original := ⟨67350, by norm_num⟩, p := 848359, hp := Block67328.hp848359, r := 535906, t := 195553, hrt := by decide, hc1 := Block67328.hc1848359, hpExp := Block67328.hpExp848359, ht := by decide },
  { original := ⟨67351, by norm_num⟩, p := 848363, hp := Block67328.hp848363, r := 299560, t := 844199, hrt := by decide, hc1 := Block67328.hc1848363, hpExp := Block67328.hpExp848363, ht := by decide },
  { original := ⟨67352, by norm_num⟩, p := 848383, hp := Block67328.hp848383, r := 26763, t := 181277, hrt := by decide, hc1 := Block67328.hc1848383, hpExp := Block67328.hpExp848383, ht := by decide },
  { original := ⟨67353, by norm_num⟩, p := 848383, hp := Block67328.hp848383, r := 457998, t := 452364, hrt := by decide, hc1 := Block67328.hc1848383, hpExp := Block67328.hpExp848383, ht := by decide },
  { original := ⟨67354, by norm_num⟩, p := 848383, hp := Block67328.hp848383, r := 840797, t := 214742, hrt := by decide, hc1 := Block67328.hc1848383, hpExp := Block67328.hpExp848383, ht := by decide },
  { original := ⟨67355, by norm_num⟩, p := 848387, hp := Block67328.hp848387, r := 60762, t := 462218, hrt := by decide, hc1 := Block67328.hc1848387, hpExp := Block67328.hpExp848387, ht := by decide },
  { original := ⟨67356, by norm_num⟩, p := 848423, hp := Block67328.hp848423, r := 9462, t := 36726, hrt := by decide, hc1 := Block67328.hc1848423, hpExp := Block67328.hpExp848423, ht := by decide },
  { original := ⟨67357, by norm_num⟩, p := 848423, hp := Block67328.hp848423, r := 426021, t := 598955, hrt := by decide, hc1 := Block67328.hc1848423, hpExp := Block67328.hpExp848423, ht := by decide },
  { original := ⟨67358, by norm_num⟩, p := 848423, hp := Block67328.hp848423, r := 446144, t := 212742, hrt := by decide, hc1 := Block67328.hc1848423, hpExp := Block67328.hpExp848423, ht := by decide },
  { original := ⟨67359, by norm_num⟩, p := 848429, hp := Block67328.hp848429, r := 65519, t := 104608, hrt := by decide, hc1 := Block67328.hc1848429, hpExp := Block67328.hpExp848429, ht := by decide },
  { original := ⟨67360, by norm_num⟩, p := 848461, hp := Block67328.hp848461, r := 798272, t := 51295, hrt := by decide, hc1 := Block67328.hc1848461, hpExp := Block67328.hpExp848461, ht := by decide },
  { original := ⟨67361, by norm_num⟩, p := 848467, hp := Block67328.hp848467, r := 786535, t := 133144, hrt := by decide, hc1 := Block67328.hc1848467, hpExp := Block67328.hpExp848467, ht := by decide },
  { original := ⟨67362, by norm_num⟩, p := 848473, hp := Block67328.hp848473, r := 491673, t := 26210, hrt := by decide, hc1 := Block67328.hc1848473, hpExp := Block67328.hpExp848473, ht := by decide },
  { original := ⟨67363, by norm_num⟩, p := 848489, hp := Block67328.hp848489, r := 293935, t := 29882, hrt := by decide, hc1 := Block67328.hc1848489, hpExp := Block67328.hpExp848489, ht := by decide },
  { original := ⟨67364, by norm_num⟩, p := 848531, hp := Block67328.hp848531, r := 210811, t := 239948, hrt := by decide, hc1 := Block67328.hc1848531, hpExp := Block67328.hpExp848531, ht := by decide },
  { original := ⟨67365, by norm_num⟩, p := 848531, hp := Block67328.hp848531, r := 414093, t := 694129, hrt := by decide, hc1 := Block67328.hc1848531, hpExp := Block67328.hpExp848531, ht := by decide },
  { original := ⟨67366, by norm_num⟩, p := 848531, hp := Block67328.hp848531, r := 720038, t := 762985, hrt := by decide, hc1 := Block67328.hc1848531, hpExp := Block67328.hpExp848531, ht := by decide },
  { original := ⟨67367, by norm_num⟩, p := 848567, hp := Block67328.hp848567, r := 411565, t := 375336, hrt := by decide, hc1 := Block67328.hc1848567, hpExp := Block67328.hpExp848567, ht := by decide },
  { original := ⟨67368, by norm_num⟩, p := 848579, hp := Block67328.hp848579, r := 344478, t := 389692, hrt := by decide, hc1 := Block67328.hc1848579, hpExp := Block67328.hpExp848579, ht := by decide },
  { original := ⟨67369, by norm_num⟩, p := 848593, hp := Block67328.hp848593, r := 115518, t := 663480, hrt := by decide, hc1 := Block67328.hc1848593, hpExp := Block67328.hpExp848593, ht := by decide },
  { original := ⟨67370, by norm_num⟩, p := 848599, hp := Block67328.hp848599, r := 842739, t := 319030, hrt := by decide, hc1 := Block67328.hc1848599, hpExp := Block67328.hpExp848599, ht := by decide },
  { original := ⟨67371, by norm_num⟩, p := 848611, hp := Block67328.hp848611, r := 777953, t := 760055, hrt := by decide, hc1 := Block67328.hc1848611, hpExp := Block67328.hpExp848611, ht := by decide },
  { original := ⟨67372, by norm_num⟩, p := 848671, hp := Block67328.hp848671, r := 16830, t := 409510, hrt := by decide, hc1 := Block67328.hc1848671, hpExp := Block67328.hpExp848671, ht := by decide },
  { original := ⟨67373, by norm_num⟩, p := 848671, hp := Block67328.hp848671, r := 601777, t := 211773, hrt := by decide, hc1 := Block67328.hc1848671, hpExp := Block67328.hpExp848671, ht := by decide },
  { original := ⟨67374, by norm_num⟩, p := 848671, hp := Block67328.hp848671, r := 684840, t := 227388, hrt := by decide, hc1 := Block67328.hc1848671, hpExp := Block67328.hpExp848671, ht := by decide },
  { original := ⟨67375, by norm_num⟩, p := 848681, hp := Block67328.hp848681, r := 346733, t := 113350, hrt := by decide, hc1 := Block67328.hc1848681, hpExp := Block67328.hpExp848681, ht := by decide },
  { original := ⟨67376, by norm_num⟩, p := 848681, hp := Block67328.hp848681, r := 723855, t := 195971, hrt := by decide, hc1 := Block67328.hc1848681, hpExp := Block67328.hpExp848681, ht := by decide },
  { original := ⟨67377, by norm_num⟩, p := 848681, hp := Block67328.hp848681, r := 841430, t := 539360, hrt := by decide, hc1 := Block67328.hc1848681, hpExp := Block67328.hpExp848681, ht := by decide },
  { original := ⟨67378, by norm_num⟩, p := 848699, hp := Block67328.hp848699, r := 127958, t := 737328, hrt := by decide, hc1 := Block67328.hc1848699, hpExp := Block67328.hpExp848699, ht := by decide },
  { original := ⟨67379, by norm_num⟩, p := 848699, hp := Block67328.hp848699, r := 382627, t := 429756, hrt := by decide, hc1 := Block67328.hc1848699, hpExp := Block67328.hpExp848699, ht := by decide },
  { original := ⟨67380, by norm_num⟩, p := 848699, hp := Block67328.hp848699, r := 514291, t := 530314, hrt := by decide, hc1 := Block67328.hc1848699, hpExp := Block67328.hpExp848699, ht := by decide },
  { original := ⟨67381, by norm_num⟩, p := 848713, hp := Block67328.hp848713, r := 385072, t := 100881, hrt := by decide, hc1 := Block67328.hc1848713, hpExp := Block67328.hpExp848713, ht := by decide },
  { original := ⟨67382, by norm_num⟩, p := 848747, hp := Block67328.hp848747, r := 366060, t := 451027, hrt := by decide, hc1 := Block67328.hc1848747, hpExp := Block67328.hpExp848747, ht := by decide },
  { original := ⟨67383, by norm_num⟩, p := 848761, hp := Block67328.hp848761, r := 411688, t := 125309, hrt := by decide, hc1 := Block67328.hc1848761, hpExp := Block67328.hpExp848761, ht := by decide },
  { original := ⟨67384, by norm_num⟩, p := 848791, hp := Block67328.hp848791, r := 277774, t := 173606, hrt := by decide, hc1 := Block67328.hc1848791, hpExp := Block67328.hpExp848791, ht := by decide },
  { original := ⟨67385, by norm_num⟩, p := 848797, hp := Block67328.hp848797, r := 79409, t := 665532, hrt := by decide, hc1 := Block67328.hc1848797, hpExp := Block67328.hpExp848797, ht := by decide },
  { original := ⟨67386, by norm_num⟩, p := 848803, hp := Block67328.hp848803, r := 361294, t := 712953, hrt := by decide, hc1 := Block67328.hc1848803, hpExp := Block67328.hpExp848803, ht := by decide },
  { original := ⟨67387, by norm_num⟩, p := 848807, hp := Block67328.hp848807, r := 755981, t := 193485, hrt := by decide, hc1 := Block67328.hc1848807, hpExp := Block67328.hpExp848807, ht := by decide },
  { original := ⟨67388, by norm_num⟩, p := 848839, hp := Block67328.hp848839, r := 725266, t := 698221, hrt := by decide, hc1 := Block67328.hc1848839, hpExp := Block67328.hpExp848839, ht := by decide },
  { original := ⟨67389, by norm_num⟩, p := 848843, hp := Block67328.hp848843, r := 95173, t := 795860, hrt := by decide, hc1 := Block67328.hc1848843, hpExp := Block67328.hpExp848843, ht := by decide },
  { original := ⟨67390, by norm_num⟩, p := 848857, hp := Block67328.hp848857, r := 449043, t := 733069, hrt := by decide, hc1 := Block67328.hc1848857, hpExp := Block67328.hpExp848857, ht := by decide },
  { original := ⟨67391, by norm_num⟩, p := 848879, hp := Block67328.hp848879, r := 162561, t := 126581, hrt := by decide, hc1 := Block67328.hc1848879, hpExp := Block67328.hpExp848879, ht := by decide },
  { original := ⟨67392, by norm_num⟩, p := 848879, hp := Block67328.hp848879, r := 536236, t := 106481, hrt := by decide, hc1 := Block67328.hc1848879, hpExp := Block67328.hpExp848879, ht := by decide },
  { original := ⟨67393, by norm_num⟩, p := 848879, hp := Block67328.hp848879, r := 763922, t := 615817, hrt := by decide, hc1 := Block67328.hc1848879, hpExp := Block67328.hpExp848879, ht := by decide },
  { original := ⟨67394, by norm_num⟩, p := 848893, hp := Block67328.hp848893, r := 595709, t := 202860, hrt := by decide, hc1 := Block67328.hc1848893, hpExp := Block67328.hpExp848893, ht := by decide },
  { original := ⟨67395, by norm_num⟩, p := 848909, hp := Block67328.hp848909, r := 573531, t := 516167, hrt := by decide, hc1 := Block67328.hc1848909, hpExp := Block67328.hpExp848909, ht := by decide },
  { original := ⟨67396, by norm_num⟩, p := 848921, hp := Block67328.hp848921, r := 624183, t := 708796, hrt := by decide, hc1 := Block67328.hc1848921, hpExp := Block67328.hpExp848921, ht := by decide },
  { original := ⟨67397, by norm_num⟩, p := 848927, hp := Block67328.hp848927, r := 707404, t := 832872, hrt := by decide, hc1 := Block67328.hc1848927, hpExp := Block67328.hpExp848927, ht := by decide },
  { original := ⟨67398, by norm_num⟩, p := 848959, hp := Block67328.hp848959, r := 752553, t := 229053, hrt := by decide, hc1 := Block67328.hc1848959, hpExp := Block67328.hpExp848959, ht := by decide },
  { original := ⟨67399, by norm_num⟩, p := 848983, hp := Block67328.hp848983, r := 474276, t := 329299, hrt := by decide, hc1 := Block67328.hc1848983, hpExp := Block67328.hpExp848983, ht := by decide },
  { original := ⟨67400, by norm_num⟩, p := 848983, hp := Block67328.hp848983, r := 724023, t := 613125, hrt := by decide, hc1 := Block67328.hc1848983, hpExp := Block67328.hpExp848983, ht := by decide },
  { original := ⟨67401, by norm_num⟩, p := 848983, hp := Block67328.hp848983, r := 741468, t := 755542, hrt := by decide, hc1 := Block67328.hc1848983, hpExp := Block67328.hpExp848983, ht := by decide },
  { original := ⟨67402, by norm_num⟩, p := 849047, hp := Block67328.hp849047, r := 586656, t := 671445, hrt := by decide, hc1 := Block67328.hc1849047, hpExp := Block67328.hpExp849047, ht := by decide },
  { original := ⟨67403, by norm_num⟩, p := 849049, hp := Block67328.hp849049, r := 359018, t := 700279, hrt := by decide, hc1 := Block67328.hc1849049, hpExp := Block67328.hpExp849049, ht := by decide },
  { original := ⟨67404, by norm_num⟩, p := 849049, hp := Block67328.hp849049, r := 493044, t := 326643, hrt := by decide, hc1 := Block67328.hc1849049, hpExp := Block67328.hpExp849049, ht := by decide },
  { original := ⟨67405, by norm_num⟩, p := 849049, hp := Block67328.hp849049, r := 720729, t := 671176, hrt := by decide, hc1 := Block67328.hc1849049, hpExp := Block67328.hpExp849049, ht := by decide },
  { original := ⟨67406, by norm_num⟩, p := 849083, hp := Block67328.hp849083, r := 244081, t := 349326, hrt := by decide, hc1 := Block67328.hc1849083, hpExp := Block67328.hpExp849083, ht := by decide },
  { original := ⟨67407, by norm_num⟩, p := 849097, hp := Block67328.hp849097, r := 143452, t := 627295, hrt := by decide, hc1 := Block67328.hc1849097, hpExp := Block67328.hpExp849097, ht := by decide },
  { original := ⟨67408, by norm_num⟩, p := 849097, hp := Block67328.hp849097, r := 305227, t := 677376, hrt := by decide, hc1 := Block67328.hc1849097, hpExp := Block67328.hpExp849097, ht := by decide },
  { original := ⟨67409, by norm_num⟩, p := 849097, hp := Block67328.hp849097, r := 577798, t := 393523, hrt := by decide, hc1 := Block67328.hc1849097, hpExp := Block67328.hpExp849097, ht := by decide },
  { original := ⟨67410, by norm_num⟩, p := 849103, hp := Block67328.hp849103, r := 365581, t := 295600, hrt := by decide, hc1 := Block67328.hc1849103, hpExp := Block67328.hpExp849103, ht := by decide },
  { original := ⟨67411, by norm_num⟩, p := 849127, hp := Block67328.hp849127, r := 130339, t := 109888, hrt := by decide, hc1 := Block67328.hc1849127, hpExp := Block67328.hpExp849127, ht := by decide },
  { original := ⟨67412, by norm_num⟩, p := 849131, hp := Block67328.hp849131, r := 530697, t := 126253, hrt := by decide, hc1 := Block67328.hc1849131, hpExp := Block67328.hpExp849131, ht := by decide },
  { original := ⟨67413, by norm_num⟩, p := 849143, hp := Block67328.hp849143, r := 212047, t := 300443, hrt := by decide, hc1 := Block67328.hc1849143, hpExp := Block67328.hpExp849143, ht := by decide },
  { original := ⟨67414, by norm_num⟩, p := 849143, hp := Block67328.hp849143, r := 473247, t := 824809, hrt := by decide, hc1 := Block67328.hc1849143, hpExp := Block67328.hpExp849143, ht := by decide },
  { original := ⟨67415, by norm_num⟩, p := 849143, hp := Block67328.hp849143, r := 521224, t := 573034, hrt := by decide, hc1 := Block67328.hc1849143, hpExp := Block67328.hpExp849143, ht := by decide },
  { original := ⟨67416, by norm_num⟩, p := 849161, hp := Block67328.hp849161, r := 187305, t := 200327, hrt := by decide, hc1 := Block67328.hc1849161, hpExp := Block67328.hpExp849161, ht := by decide },
  { original := ⟨67417, by norm_num⟩, p := 849179, hp := Block67328.hp849179, r := 778020, t := 717726, hrt := by decide, hc1 := Block67328.hc1849179, hpExp := Block67328.hpExp849179, ht := by decide },
  { original := ⟨67418, by norm_num⟩, p := 849197, hp := Block67328.hp849197, r := 225220, t := 597601, hrt := by decide, hc1 := Block67328.hc1849197, hpExp := Block67328.hpExp849197, ht := by decide },
  { original := ⟨67419, by norm_num⟩, p := 849203, hp := Block67328.hp849203, r := 69897, t := 546447, hrt := by decide, hc1 := Block67328.hc1849203, hpExp := Block67328.hpExp849203, ht := by decide },
  { original := ⟨67420, by norm_num⟩, p := 849203, hp := Block67328.hp849203, r := 311229, t := 613794, hrt := by decide, hc1 := Block67328.hc1849203, hpExp := Block67328.hpExp849203, ht := by decide },
  { original := ⟨67421, by norm_num⟩, p := 849203, hp := Block67328.hp849203, r := 407757, t := 538165, hrt := by decide, hc1 := Block67328.hc1849203, hpExp := Block67328.hpExp849203, ht := by decide },
  { original := ⟨67422, by norm_num⟩, p := 849271, hp := Block67328.hp849271, r := 659099, t := 512566, hrt := by decide, hc1 := Block67328.hc1849271, hpExp := Block67328.hpExp849271, ht := by decide },
  { original := ⟨67423, by norm_num⟩, p := 849301, hp := Block67328.hp849301, r := 89799, t := 813403, hrt := by decide, hc1 := Block67328.hc1849301, hpExp := Block67328.hpExp849301, ht := by decide },
  { original := ⟨67424, by norm_num⟩, p := 849301, hp := Block67328.hp849301, r := 542451, t := 747926, hrt := by decide, hc1 := Block67328.hc1849301, hpExp := Block67328.hpExp849301, ht := by decide },
  { original := ⟨67425, by norm_num⟩, p := 849301, hp := Block67328.hp849301, r := 609015, t := 137273, hrt := by decide, hc1 := Block67328.hc1849301, hpExp := Block67328.hpExp849301, ht := by decide },
  { original := ⟨67426, by norm_num⟩, p := 849311, hp := Block67328.hp849311, r := 577006, t := 317715, hrt := by decide, hc1 := Block67328.hc1849311, hpExp := Block67328.hpExp849311, ht := by decide },
  { original := ⟨67427, by norm_num⟩, p := 849349, hp := Block67328.hp849349, r := 58840, t := 823693, hrt := by decide, hc1 := Block67328.hc1849349, hpExp := Block67328.hpExp849349, ht := by decide },
  { original := ⟨67428, by norm_num⟩, p := 849353, hp := Block67328.hp849353, r := 264741, t := 835610, hrt := by decide, hc1 := Block67328.hc1849353, hpExp := Block67328.hpExp849353, ht := by decide },
  { original := ⟨67429, by norm_num⟩, p := 849419, hp := Block67328.hp849419, r := 684801, t := 335019, hrt := by decide, hc1 := Block67328.hc1849419, hpExp := Block67328.hpExp849419, ht := by decide },
  { original := ⟨67430, by norm_num⟩, p := 849427, hp := Block67328.hp849427, r := 665393, t := 618881, hrt := by decide, hc1 := Block67328.hc1849427, hpExp := Block67328.hpExp849427, ht := by decide },
  { original := ⟨67431, by norm_num⟩, p := 849461, hp := Block67328.hp849461, r := 2347, t := 807966, hrt := by decide, hc1 := Block67328.hc1849461, hpExp := Block67328.hpExp849461, ht := by decide },
  { original := ⟨67432, by norm_num⟩, p := 849461, hp := Block67328.hp849461, r := 85743, t := 712473, hrt := by decide, hc1 := Block67328.hc1849461, hpExp := Block67328.hpExp849461, ht := by decide },
  { original := ⟨67433, by norm_num⟩, p := 849461, hp := Block67328.hp849461, r := 497629, t := 178483, hrt := by decide, hc1 := Block67328.hc1849461, hpExp := Block67328.hpExp849461, ht := by decide },
  { original := ⟨67434, by norm_num⟩, p := 849533, hp := Block67328.hp849533, r := 254861, t := 26186, hrt := by decide, hc1 := Block67328.hc1849533, hpExp := Block67328.hpExp849533, ht := by decide },
  { original := ⟨67435, by norm_num⟩, p := 849539, hp := Block67328.hp849539, r := 456754, t := 505937, hrt := by decide, hc1 := Block67328.hc1849539, hpExp := Block67328.hpExp849539, ht := by decide },
  { original := ⟨67436, by norm_num⟩, p := 849571, hp := Block67328.hp849571, r := 471561, t := 310574, hrt := by decide, hc1 := Block67328.hc1849571, hpExp := Block67328.hpExp849571, ht := by decide },
  { original := ⟨67437, by norm_num⟩, p := 849593, hp := Block67328.hp849593, r := 44140, t := 405044, hrt := by decide, hc1 := Block67328.hc1849593, hpExp := Block67328.hpExp849593, ht := by decide },
  { original := ⟨67438, by norm_num⟩, p := 849593, hp := Block67328.hp849593, r := 648971, t := 236902, hrt := by decide, hc1 := Block67328.hc1849593, hpExp := Block67328.hpExp849593, ht := by decide },
  { original := ⟨67439, by norm_num⟩, p := 849593, hp := Block67328.hp849593, r := 721357, t := 207647, hrt := by decide, hc1 := Block67328.hc1849593, hpExp := Block67328.hpExp849593, ht := by decide },
  { original := ⟨67440, by norm_num⟩, p := 849601, hp := Block67328.hp849601, r := 715590, t := 824404, hrt := by decide, hc1 := Block67328.hc1849601, hpExp := Block67328.hpExp849601, ht := by decide },
  { original := ⟨67441, by norm_num⟩, p := 849649, hp := Block67328.hp849649, r := 836807, t := 530181, hrt := by decide, hc1 := Block67328.hc1849649, hpExp := Block67328.hpExp849649, ht := by decide },
  { original := ⟨67442, by norm_num⟩, p := 849691, hp := Block67328.hp849691, r := 127212, t := 9613, hrt := by decide, hc1 := Block67328.hc1849691, hpExp := Block67328.hpExp849691, ht := by decide },
  { original := ⟨67443, by norm_num⟩, p := 849703, hp := Block67328.hp849703, r := 122018, t := 455543, hrt := by decide, hc1 := Block67328.hc1849703, hpExp := Block67328.hpExp849703, ht := by decide },
  { original := ⟨67444, by norm_num⟩, p := 849727, hp := Block67328.hp849727, r := 525011, t := 246196, hrt := by decide, hc1 := Block67328.hc1849727, hpExp := Block67328.hpExp849727, ht := by decide },
  { original := ⟨67445, by norm_num⟩, p := 849731, hp := Block67328.hp849731, r := 9475, t := 834861, hrt := by decide, hc1 := Block67328.hc1849731, hpExp := Block67328.hpExp849731, ht := by decide },
  { original := ⟨67446, by norm_num⟩, p := 849731, hp := Block67328.hp849731, r := 374572, t := 413869, hrt := by decide, hc1 := Block67328.hc1849731, hpExp := Block67328.hpExp849731, ht := by decide },
  { original := ⟨67447, by norm_num⟩, p := 849731, hp := Block67328.hp849731, r := 794913, t := 450732, hrt := by decide, hc1 := Block67328.hc1849731, hpExp := Block67328.hpExp849731, ht := by decide },
  { original := ⟨67448, by norm_num⟩, p := 849733, hp := Block67328.hp849733, r := 88632, t := 298335, hrt := by decide, hc1 := Block67328.hc1849733, hpExp := Block67328.hpExp849733, ht := by decide },
  { original := ⟨67449, by norm_num⟩, p := 849743, hp := Block67328.hp849743, r := 183749, t := 182077, hrt := by decide, hc1 := Block67328.hc1849743, hpExp := Block67328.hpExp849743, ht := by decide },
  { original := ⟨67450, by norm_num⟩, p := 849763, hp := Block67328.hp849763, r := 427086, t := 252651, hrt := by decide, hc1 := Block67328.hc1849763, hpExp := Block67328.hpExp849763, ht := by decide },
  { original := ⟨67451, by norm_num⟩, p := 849767, hp := Block67328.hp849767, r := 409811, t := 723400, hrt := by decide, hc1 := Block67328.hc1849767, hpExp := Block67328.hpExp849767, ht := by decide },
  { original := ⟨67452, by norm_num⟩, p := 849833, hp := Block67328.hp849833, r := 54081, t := 702934, hrt := by decide, hc1 := Block67328.hc1849833, hpExp := Block67328.hpExp849833, ht := by decide },
  { original := ⟨67453, by norm_num⟩, p := 849839, hp := Block67328.hp849839, r := 484581, t := 714038, hrt := by decide, hc1 := Block67328.hc1849839, hpExp := Block67328.hpExp849839, ht := by decide },
  { original := ⟨67454, by norm_num⟩, p := 849883, hp := Block67328.hp849883, r := 246162, t := 101048, hrt := by decide, hc1 := Block67328.hc1849883, hpExp := Block67328.hpExp849883, ht := by decide },
  { original := ⟨67455, by norm_num⟩, p := 849923, hp := Block67328.hp849923, r := 222716, t := 222222, hrt := by decide, hc1 := Block67328.hc1849923, hpExp := Block67328.hpExp849923, ht := by decide },
  { original := ⟨67456, by norm_num⟩, p := 849943, hp := Block67328.hp849943, r := 618567, t := 412463, hrt := by decide, hc1 := Block67328.hc1849943, hpExp := Block67328.hpExp849943, ht := by decide },
  { original := ⟨67457, by norm_num⟩, p := 849967, hp := Block67328.hp849967, r := 416337, t := 509998, hrt := by decide, hc1 := Block67328.hc1849967, hpExp := Block67328.hpExp849967, ht := by decide },
  { original := ⟨67458, by norm_num⟩, p := 849973, hp := Block67328.hp849973, r := 476152, t := 474056, hrt := by decide, hc1 := Block67328.hc1849973, hpExp := Block67328.hpExp849973, ht := by decide },
  { original := ⟨67459, by norm_num⟩, p := 849991, hp := Block67328.hp849991, r := 68073, t := 759274, hrt := by decide, hc1 := Block67328.hc1849991, hpExp := Block67328.hpExp849991, ht := by decide },
  { original := ⟨67460, by norm_num⟩, p := 850027, hp := Block67328.hp850027, r := 149245, t := 362765, hrt := by decide, hc1 := Block67328.hc1850027, hpExp := Block67328.hpExp850027, ht := by decide },
  { original := ⟨67461, by norm_num⟩, p := 850043, hp := Block67328.hp850043, r := 632396, t := 793644, hrt := by decide, hc1 := Block67328.hc1850043, hpExp := Block67328.hpExp850043, ht := by decide },
  { original := ⟨67462, by norm_num⟩, p := 850061, hp := Block67328.hp850061, r := 608486, t := 793557, hrt := by decide, hc1 := Block67328.hc1850061, hpExp := Block67328.hpExp850061, ht := by decide },
  { original := ⟨67463, by norm_num⟩, p := 850063, hp := Block67328.hp850063, r := 611343, t := 290376, hrt := by decide, hc1 := Block67328.hc1850063, hpExp := Block67328.hpExp850063, ht := by decide },
  { original := ⟨67464, by norm_num⟩, p := 850081, hp := Block67328.hp850081, r := 177657, t := 547023, hrt := by decide, hc1 := Block67328.hc1850081, hpExp := Block67328.hpExp850081, ht := by decide },
  { original := ⟨67465, by norm_num⟩, p := 850093, hp := Block67328.hp850093, r := 552648, t := 329244, hrt := by decide, hc1 := Block67328.hc1850093, hpExp := Block67328.hpExp850093, ht := by decide },
  { original := ⟨67466, by norm_num⟩, p := 850121, hp := Block67328.hp850121, r := 630745, t := 652084, hrt := by decide, hc1 := Block67328.hc1850121, hpExp := Block67328.hpExp850121, ht := by decide },
  { original := ⟨67467, by norm_num⟩, p := 850121, hp := Block67328.hp850121, r := 685167, t := 231866, hrt := by decide, hc1 := Block67328.hc1850121, hpExp := Block67328.hpExp850121, ht := by decide },
  { original := ⟨67468, by norm_num⟩, p := 850121, hp := Block67328.hp850121, r := 780592, t := 816292, hrt := by decide, hc1 := Block67328.hc1850121, hpExp := Block67328.hpExp850121, ht := by decide },
  { original := ⟨67469, by norm_num⟩, p := 850147, hp := Block67328.hp850147, r := 846642, t := 83798, hrt := by decide, hc1 := Block67328.hc1850147, hpExp := Block67328.hpExp850147, ht := by decide },
  { original := ⟨67470, by norm_num⟩, p := 850177, hp := Block67328.hp850177, r := 761349, t := 703994, hrt := by decide, hc1 := Block67328.hc1850177, hpExp := Block67328.hpExp850177, ht := by decide },
  { original := ⟨67471, by norm_num⟩, p := 850181, hp := Block67328.hp850181, r := 647006, t := 556293, hrt := by decide, hc1 := Block67328.hc1850181, hpExp := Block67328.hpExp850181, ht := by decide },
  { original := ⟨67472, by norm_num⟩, p := 850189, hp := Block67328.hp850189, r := 440987, t := 322407, hrt := by decide, hc1 := Block67328.hc1850189, hpExp := Block67328.hpExp850189, ht := by decide },
  { original := ⟨67473, by norm_num⟩, p := 850243, hp := Block67328.hp850243, r := 72816, t := 183061, hrt := by decide, hc1 := Block67328.hc1850243, hpExp := Block67328.hpExp850243, ht := by decide },
  { original := ⟨67474, by norm_num⟩, p := 850243, hp := Block67328.hp850243, r := 338577, t := 843231, hrt := by decide, hc1 := Block67328.hc1850243, hpExp := Block67328.hpExp850243, ht := by decide },
  { original := ⟨67475, by norm_num⟩, p := 850243, hp := Block67328.hp850243, r := 459207, t := 674194, hrt := by decide, hc1 := Block67328.hc1850243, hpExp := Block67328.hpExp850243, ht := by decide },
  { original := ⟨67476, by norm_num⟩, p := 850271, hp := Block67328.hp850271, r := 811944, t := 574846, hrt := by decide, hc1 := Block67328.hc1850271, hpExp := Block67328.hpExp850271, ht := by decide },
  { original := ⟨67477, by norm_num⟩, p := 850301, hp := Block67328.hp850301, r := 359034, t := 218978, hrt := by decide, hc1 := Block67328.hc1850301, hpExp := Block67328.hpExp850301, ht := by decide },
  { original := ⟨67478, by norm_num⟩, p := 850303, hp := Block67328.hp850303, r := 670706, t := 566366, hrt := by decide, hc1 := Block67328.hc1850303, hpExp := Block67328.hpExp850303, ht := by decide },
  { original := ⟨67479, by norm_num⟩, p := 850331, hp := Block67328.hp850331, r := 47916, t := 396632, hrt := by decide, hc1 := Block67328.hc1850331, hpExp := Block67328.hpExp850331, ht := by decide },
  { original := ⟨67480, by norm_num⟩, p := 850331, hp := Block67328.hp850331, r := 296904, t := 655599, hrt := by decide, hc1 := Block67328.hc1850331, hpExp := Block67328.hpExp850331, ht := by decide },
  { original := ⟨67481, by norm_num⟩, p := 850331, hp := Block67328.hp850331, r := 658722, t := 648431, hrt := by decide, hc1 := Block67328.hc1850331, hpExp := Block67328.hpExp850331, ht := by decide },
  { original := ⟨67482, by norm_num⟩, p := 850337, hp := Block67328.hp850337, r := 195712, t := 402299, hrt := by decide, hc1 := Block67328.hc1850337, hpExp := Block67328.hpExp850337, ht := by decide },
  { original := ⟨67483, by norm_num⟩, p := 850337, hp := Block67328.hp850337, r := 362048, t := 237438, hrt := by decide, hc1 := Block67328.hc1850337, hpExp := Block67328.hpExp850337, ht := by decide },
  { original := ⟨67484, by norm_num⟩, p := 850337, hp := Block67328.hp850337, r := 823241, t := 210600, hrt := by decide, hc1 := Block67328.hc1850337, hpExp := Block67328.hpExp850337, ht := by decide },
  { original := ⟨67485, by norm_num⟩, p := 850351, hp := Block67328.hp850351, r := 35736, t := 691555, hrt := by decide, hc1 := Block67328.hc1850351, hpExp := Block67328.hpExp850351, ht := by decide },
  { original := ⟨67486, by norm_num⟩, p := 850397, hp := Block67328.hp850397, r := 710645, t := 62755, hrt := by decide, hc1 := Block67328.hc1850397, hpExp := Block67328.hpExp850397, ht := by decide },
  { original := ⟨67487, by norm_num⟩, p := 850427, hp := Block67328.hp850427, r := 163762, t := 203585, hrt := by decide, hc1 := Block67328.hc1850427, hpExp := Block67328.hpExp850427, ht := by decide },
  { original := ⟨67488, by norm_num⟩, p := 850433, hp := Block67328.hp850433, r := 139175, t := 509667, hrt := by decide, hc1 := Block67328.hc1850433, hpExp := Block67328.hpExp850433, ht := by decide },
  { original := ⟨67489, by norm_num⟩, p := 850453, hp := Block67328.hp850453, r := 236260, t := 586993, hrt := by decide, hc1 := Block67328.hc1850453, hpExp := Block67328.hpExp850453, ht := by decide },
  { original := ⟨67490, by norm_num⟩, p := 850457, hp := Block67328.hp850457, r := 63602, t := 120271, hrt := by decide, hc1 := Block67328.hc1850457, hpExp := Block67328.hpExp850457, ht := by decide },
  { original := ⟨67491, by norm_num⟩, p := 850529, hp := Block67328.hp850529, r := 741911, t := 590367, hrt := by decide, hc1 := Block67328.hc1850529, hpExp := Block67328.hpExp850529, ht := by decide },
  { original := ⟨67492, by norm_num⟩, p := 850567, hp := Block67328.hp850567, r := 298500, t := 682732, hrt := by decide, hc1 := Block67328.hc1850567, hpExp := Block67328.hpExp850567, ht := by decide },
  { original := ⟨67493, by norm_num⟩, p := 850571, hp := Block67328.hp850571, r := 17118, t := 222712, hrt := by decide, hc1 := Block67328.hc1850571, hpExp := Block67328.hpExp850571, ht := by decide },
  { original := ⟨67494, by norm_num⟩, p := 850571, hp := Block67328.hp850571, r := 460729, t := 98679, hrt := by decide, hc1 := Block67328.hc1850571, hpExp := Block67328.hpExp850571, ht := by decide },
  { original := ⟨67495, by norm_num⟩, p := 850571, hp := Block67328.hp850571, r := 521785, t := 529180, hrt := by decide, hc1 := Block67328.hc1850571, hpExp := Block67328.hpExp850571, ht := by decide },
  { original := ⟨67496, by norm_num⟩, p := 850613, hp := Block67328.hp850613, r := 658436, t := 719291, hrt := by decide, hc1 := Block67328.hc1850613, hpExp := Block67328.hpExp850613, ht := by decide },
  { original := ⟨67497, by norm_num⟩, p := 850631, hp := Block67328.hp850631, r := 266658, t := 378784, hrt := by decide, hc1 := Block67328.hc1850631, hpExp := Block67328.hpExp850631, ht := by decide },
  { original := ⟨67498, by norm_num⟩, p := 850637, hp := Block67328.hp850637, r := 496212, t := 499924, hrt := by decide, hc1 := Block67328.hc1850637, hpExp := Block67328.hpExp850637, ht := by decide },
  { original := ⟨67499, by norm_num⟩, p := 850673, hp := Block67328.hp850673, r := 192070, t := 188875, hrt := by decide, hc1 := Block67328.hc1850673, hpExp := Block67328.hpExp850673, ht := by decide },
  { original := ⟨67500, by norm_num⟩, p := 850691, hp := Block67328.hp850691, r := 175691, t := 154612, hrt := by decide, hc1 := Block67328.hc1850691, hpExp := Block67328.hpExp850691, ht := by decide },
  { original := ⟨67501, by norm_num⟩, p := 850711, hp := Block67328.hp850711, r := 7149, t := 176330, hrt := by decide, hc1 := Block67328.hc1850711, hpExp := Block67328.hpExp850711, ht := by decide },
  { original := ⟨67502, by norm_num⟩, p := 850711, hp := Block67328.hp850711, r := 733455, t := 144770, hrt := by decide, hc1 := Block67328.hc1850711, hpExp := Block67328.hpExp850711, ht := by decide },
  { original := ⟨67503, by norm_num⟩, p := 850711, hp := Block67328.hp850711, r := 846743, t := 529611, hrt := by decide, hc1 := Block67328.hc1850711, hpExp := Block67328.hpExp850711, ht := by decide },
  { original := ⟨67504, by norm_num⟩, p := 850727, hp := Block67328.hp850727, r := 799317, t := 676386, hrt := by decide, hc1 := Block67328.hc1850727, hpExp := Block67328.hpExp850727, ht := by decide },
  { original := ⟨67505, by norm_num⟩, p := 850753, hp := Block67328.hp850753, r := 145522, t := 772423, hrt := by decide, hc1 := Block67328.hc1850753, hpExp := Block67328.hpExp850753, ht := by decide },
  { original := ⟨67506, by norm_num⟩, p := 850753, hp := Block67328.hp850753, r := 698849, t := 330767, hrt := by decide, hc1 := Block67328.hc1850753, hpExp := Block67328.hpExp850753, ht := by decide },
  { original := ⟨67507, by norm_num⟩, p := 850753, hp := Block67328.hp850753, r := 792863, t := 598316, hrt := by decide, hc1 := Block67328.hc1850753, hpExp := Block67328.hpExp850753, ht := by decide },
  { original := ⟨67508, by norm_num⟩, p := 850807, hp := Block67328.hp850807, r := 509800, t := 427583, hrt := by decide, hc1 := Block67328.hc1850807, hpExp := Block67328.hpExp850807, ht := by decide },
  { original := ⟨67509, by norm_num⟩, p := 850849, hp := Block67328.hp850849, r := 234807, t := 686797, hrt := by decide, hc1 := Block67328.hc1850849, hpExp := Block67328.hpExp850849, ht := by decide },
  { original := ⟨67510, by norm_num⟩, p := 850853, hp := Block67328.hp850853, r := 48728, t := 353699, hrt := by decide, hc1 := Block67328.hc1850853, hpExp := Block67328.hpExp850853, ht := by decide },
  { original := ⟨67511, by norm_num⟩, p := 850853, hp := Block67328.hp850853, r := 325864, t := 330166, hrt := by decide, hc1 := Block67328.hc1850853, hpExp := Block67328.hpExp850853, ht := by decide },
  { original := ⟨67512, by norm_num⟩, p := 850853, hp := Block67328.hp850853, r := 640513, t := 166988, hrt := by decide, hc1 := Block67328.hc1850853, hpExp := Block67328.hpExp850853, ht := by decide },
  { original := ⟨67513, by norm_num⟩, p := 850897, hp := Block67328.hp850897, r := 403596, t := 655734, hrt := by decide, hc1 := Block67328.hc1850897, hpExp := Block67328.hpExp850897, ht := by decide },
  { original := ⟨67514, by norm_num⟩, p := 850943, hp := Block67328.hp850943, r := 496538, t := 292637, hrt := by decide, hc1 := Block67328.hc1850943, hpExp := Block67328.hpExp850943, ht := by decide },
  { original := ⟨67515, by norm_num⟩, p := 850951, hp := Block67328.hp850951, r := 204250, t := 557829, hrt := by decide, hc1 := Block67328.hc1850951, hpExp := Block67328.hpExp850951, ht := by decide },
  { original := ⟨67516, by norm_num⟩, p := 850951, hp := Block67328.hp850951, r := 334133, t := 573063, hrt := by decide, hc1 := Block67328.hc1850951, hpExp := Block67328.hpExp850951, ht := by decide },
  { original := ⟨67517, by norm_num⟩, p := 850951, hp := Block67328.hp850951, r := 818743, t := 571010, hrt := by decide, hc1 := Block67328.hc1850951, hpExp := Block67328.hpExp850951, ht := by decide },
  { original := ⟨67518, by norm_num⟩, p := 850979, hp := Block67328.hp850979, r := 622219, t := 592238, hrt := by decide, hc1 := Block67328.hc1850979, hpExp := Block67328.hpExp850979, ht := by decide },
  { original := ⟨67519, by norm_num⟩, p := 851009, hp := Block67328.hp851009, r := 612663, t := 583266, hrt := by decide, hc1 := Block67328.hc1851009, hpExp := Block67328.hpExp851009, ht := by decide },
  { original := ⟨67520, by norm_num⟩, p := 851017, hp := Block67328.hp851017, r := 43810, t := 172211, hrt := by decide, hc1 := Block67328.hc1851017, hpExp := Block67328.hpExp851017, ht := by decide },
  { original := ⟨67521, by norm_num⟩, p := 851017, hp := Block67328.hp851017, r := 129811, t := 94762, hrt := by decide, hc1 := Block67328.hc1851017, hpExp := Block67328.hpExp851017, ht := by decide },
  { original := ⟨67522, by norm_num⟩, p := 851017, hp := Block67328.hp851017, r := 229811, t := 584044, hrt := by decide, hc1 := Block67328.hc1851017, hpExp := Block67328.hpExp851017, ht := by decide },
  { original := ⟨67523, by norm_num⟩, p := 851033, hp := Block67328.hp851033, r := 398962, t := 753481, hrt := by decide, hc1 := Block67328.hc1851033, hpExp := Block67328.hpExp851033, ht := by decide },
  { original := ⟨67524, by norm_num⟩, p := 851041, hp := Block67328.hp851041, r := 482096, t := 594383, hrt := by decide, hc1 := Block67328.hc1851041, hpExp := Block67328.hpExp851041, ht := by decide },
  { original := ⟨67525, by norm_num⟩, p := 851041, hp := Block67328.hp851041, r := 682119, t := 835867, hrt := by decide, hc1 := Block67328.hc1851041, hpExp := Block67328.hpExp851041, ht := by decide },
  { original := ⟨67526, by norm_num⟩, p := 851041, hp := Block67328.hp851041, r := 736131, t := 271832, hrt := by decide, hc1 := Block67328.hc1851041, hpExp := Block67328.hpExp851041, ht := by decide },
  { original := ⟨67527, by norm_num⟩, p := 851057, hp := Block67328.hp851057, r := 29747, t := 785301, hrt := by decide, hc1 := Block67328.hc1851057, hpExp := Block67328.hpExp851057, ht := by decide },
  { original := ⟨67528, by norm_num⟩, p := 851057, hp := Block67328.hp851057, r := 277406, t := 367367, hrt := by decide, hc1 := Block67328.hc1851057, hpExp := Block67328.hpExp851057, ht := by decide },
  { original := ⟨67529, by norm_num⟩, p := 851057, hp := Block67328.hp851057, r := 736894, t := 549446, hrt := by decide, hc1 := Block67328.hc1851057, hpExp := Block67328.hpExp851057, ht := by decide },
  { original := ⟨67530, by norm_num⟩, p := 851087, hp := Block67328.hp851087, r := 289972, t := 285217, hrt := by decide, hc1 := Block67328.hc1851087, hpExp := Block67328.hpExp851087, ht := by decide },
  { original := ⟨67531, by norm_num⟩, p := 851087, hp := Block67328.hp851087, r := 695728, t := 88956, hrt := by decide, hc1 := Block67328.hc1851087, hpExp := Block67328.hpExp851087, ht := by decide },
  { original := ⟨67532, by norm_num⟩, p := 851087, hp := Block67328.hp851087, r := 845311, t := 476914, hrt := by decide, hc1 := Block67328.hc1851087, hpExp := Block67328.hpExp851087, ht := by decide },
  { original := ⟨67533, by norm_num⟩, p := 851093, hp := Block67328.hp851093, r := 49384, t := 729957, hrt := by decide, hc1 := Block67328.hc1851093, hpExp := Block67328.hpExp851093, ht := by decide },
  { original := ⟨67534, by norm_num⟩, p := 851113, hp := Block67328.hp851113, r := 629185, t := 439473, hrt := by decide, hc1 := Block67328.hc1851113, hpExp := Block67328.hpExp851113, ht := by decide },
  { original := ⟨67535, by norm_num⟩, p := 851117, hp := Block67328.hp851117, r := 365673, t := 704380, hrt := by decide, hc1 := Block67328.hc1851117, hpExp := Block67328.hpExp851117, ht := by decide },
  { original := ⟨67536, by norm_num⟩, p := 851117, hp := Block67328.hp851117, r := 605549, t := 714280, hrt := by decide, hc1 := Block67328.hc1851117, hpExp := Block67328.hpExp851117, ht := by decide },
  { original := ⟨67537, by norm_num⟩, p := 851117, hp := Block67328.hp851117, r := 620959, t := 283574, hrt := by decide, hc1 := Block67328.hc1851117, hpExp := Block67328.hpExp851117, ht := by decide },
  { original := ⟨67538, by norm_num⟩, p := 851131, hp := Block67328.hp851131, r := 97210, t := 23533, hrt := by decide, hc1 := Block67328.hc1851131, hpExp := Block67328.hpExp851131, ht := by decide },
  { original := ⟨67539, by norm_num⟩, p := 851159, hp := Block67328.hp851159, r := 70956, t := 548945, hrt := by decide, hc1 := Block67328.hc1851159, hpExp := Block67328.hpExp851159, ht := by decide },
  { original := ⟨67540, by norm_num⟩, p := 851159, hp := Block67328.hp851159, r := 79189, t := 235993, hrt := by decide, hc1 := Block67328.hc1851159, hpExp := Block67328.hpExp851159, ht := by decide },
  { original := ⟨67541, by norm_num⟩, p := 851159, hp := Block67328.hp851159, r := 455405, t := 66221, hrt := by decide, hc1 := Block67328.hc1851159, hpExp := Block67328.hpExp851159, ht := by decide },
  { original := ⟨67542, by norm_num⟩, p := 851171, hp := Block67328.hp851171, r := 124435, t := 734652, hrt := by decide, hc1 := Block67328.hc1851171, hpExp := Block67328.hpExp851171, ht := by decide },
  { original := ⟨67543, by norm_num⟩, p := 851177, hp := Block67328.hp851177, r := 298628, t := 385812, hrt := by decide, hc1 := Block67328.hc1851177, hpExp := Block67328.hpExp851177, ht := by decide },
  { original := ⟨67544, by norm_num⟩, p := 851197, hp := Block67328.hp851197, r := 241394, t := 819083, hrt := by decide, hc1 := Block67328.hc1851197, hpExp := Block67328.hpExp851197, ht := by decide },
  { original := ⟨67545, by norm_num⟩, p := 851197, hp := Block67328.hp851197, r := 329737, t := 237387, hrt := by decide, hc1 := Block67328.hc1851197, hpExp := Block67328.hpExp851197, ht := by decide },
  { original := ⟨67546, by norm_num⟩, p := 851197, hp := Block67328.hp851197, r := 486618, t := 645924, hrt := by decide, hc1 := Block67328.hc1851197, hpExp := Block67328.hpExp851197, ht := by decide },
  { original := ⟨67547, by norm_num⟩, p := 851203, hp := Block67328.hp851203, r := 152389, t := 710825, hrt := by decide, hc1 := Block67328.hc1851203, hpExp := Block67328.hpExp851203, ht := by decide },
  { original := ⟨67548, by norm_num⟩, p := 851273, hp := Block67328.hp851273, r := 353847, t := 55595, hrt := by decide, hc1 := Block67328.hc1851273, hpExp := Block67328.hpExp851273, ht := by decide },
  { original := ⟨67549, by norm_num⟩, p := 851293, hp := Block67328.hp851293, r := 352163, t := 134142, hrt := by decide, hc1 := Block67328.hc1851293, hpExp := Block67328.hpExp851293, ht := by decide },
  { original := ⟨67550, by norm_num⟩, p := 851321, hp := Block67328.hp851321, r := 274543, t := 37454, hrt := by decide, hc1 := Block67328.hc1851321, hpExp := Block67328.hpExp851321, ht := by decide },
  { original := ⟨67551, by norm_num⟩, p := 851351, hp := Block67328.hp851351, r := 177464, t := 130996, hrt := by decide, hc1 := Block67328.hc1851351, hpExp := Block67328.hpExp851351, ht := by decide },
  { original := ⟨67552, by norm_num⟩, p := 851359, hp := Block67328.hp851359, r := 458828, t := 135490, hrt := by decide, hc1 := Block67328.hc1851359, hpExp := Block67328.hpExp851359, ht := by decide },
  { original := ⟨67553, by norm_num⟩, p := 851363, hp := Block67328.hp851363, r := 669974, t := 568234, hrt := by decide, hc1 := Block67328.hc1851363, hpExp := Block67328.hpExp851363, ht := by decide },
  { original := ⟨67554, by norm_num⟩, p := 851381, hp := Block67328.hp851381, r := 488581, t := 579913, hrt := by decide, hc1 := Block67328.hc1851381, hpExp := Block67328.hpExp851381, ht := by decide },
  { original := ⟨67555, by norm_num⟩, p := 851393, hp := Block67328.hp851393, r := 183438, t := 27631, hrt := by decide, hc1 := Block67328.hc1851393, hpExp := Block67328.hpExp851393, ht := by decide },
  { original := ⟨67556, by norm_num⟩, p := 851393, hp := Block67328.hp851393, r := 412768, t := 738396, hrt := by decide, hc1 := Block67328.hc1851393, hpExp := Block67328.hpExp851393, ht := by decide },
  { original := ⟨67557, by norm_num⟩, p := 851393, hp := Block67328.hp851393, r := 583565, t := 85366, hrt := by decide, hc1 := Block67328.hc1851393, hpExp := Block67328.hpExp851393, ht := by decide },
  { original := ⟨67558, by norm_num⟩, p := 851401, hp := Block67328.hp851401, r := 337441, t := 763899, hrt := by decide, hc1 := Block67328.hc1851401, hpExp := Block67328.hpExp851401, ht := by decide },
  { original := ⟨67559, by norm_num⟩, p := 851413, hp := Block67328.hp851413, r := 27315, t := 94131, hrt := by decide, hc1 := Block67328.hc1851413, hpExp := Block67328.hpExp851413, ht := by decide },
  { original := ⟨67560, by norm_num⟩, p := 851491, hp := Block67328.hp851491, r := 27769, t := 60954, hrt := by decide, hc1 := Block67328.hc1851491, hpExp := Block67328.hpExp851491, ht := by decide },
  { original := ⟨67561, by norm_num⟩, p := 851491, hp := Block67328.hp851491, r := 153300, t := 543338, hrt := by decide, hc1 := Block67328.hc1851491, hpExp := Block67328.hpExp851491, ht := by decide },
  { original := ⟨67562, by norm_num⟩, p := 851491, hp := Block67328.hp851491, r := 604550, t := 247199, hrt := by decide, hc1 := Block67328.hc1851491, hpExp := Block67328.hpExp851491, ht := by decide },
  { original := ⟨67563, by norm_num⟩, p := 851507, hp := Block67328.hp851507, r := 141562, t := 509148, hrt := by decide, hc1 := Block67328.hc1851507, hpExp := Block67328.hpExp851507, ht := by decide },
  { original := ⟨67564, by norm_num⟩, p := 851537, hp := Block67328.hp851537, r := 833205, t := 172654, hrt := by decide, hc1 := Block67328.hc1851537, hpExp := Block67328.hpExp851537, ht := by decide },
  { original := ⟨67565, by norm_num⟩, p := 851569, hp := Block67328.hp851569, r := 135218, t := 524098, hrt := by decide, hc1 := Block67328.hc1851569, hpExp := Block67328.hpExp851569, ht := by decide },
  { original := ⟨67566, by norm_num⟩, p := 851569, hp := Block67328.hp851569, r := 151003, t := 808331, hrt := by decide, hc1 := Block67328.hc1851569, hpExp := Block67328.hpExp851569, ht := by decide },
  { original := ⟨67567, by norm_num⟩, p := 851569, hp := Block67328.hp851569, r := 553597, t := 370709, hrt := by decide, hc1 := Block67328.hc1851569, hpExp := Block67328.hpExp851569, ht := by decide },
  { original := ⟨67568, by norm_num⟩, p := 851573, hp := Block67328.hp851573, r := 145671, t := 90753, hrt := by decide, hc1 := Block67328.hc1851573, hpExp := Block67328.hpExp851573, ht := by decide },
  { original := ⟨67569, by norm_num⟩, p := 851573, hp := Block67328.hp851573, r := 606358, t := 741154, hrt := by decide, hc1 := Block67328.hc1851573, hpExp := Block67328.hpExp851573, ht := by decide },
  { original := ⟨67570, by norm_num⟩, p := 851573, hp := Block67328.hp851573, r := 794988, t := 19666, hrt := by decide, hc1 := Block67328.hc1851573, hpExp := Block67328.hpExp851573, ht := by decide },
  { original := ⟨67571, by norm_num⟩, p := 851597, hp := Block67328.hp851597, r := 543798, t := 508591, hrt := by decide, hc1 := Block67328.hc1851597, hpExp := Block67328.hpExp851597, ht := by decide },
  { original := ⟨67572, by norm_num⟩, p := 851603, hp := Block67328.hp851603, r := 515994, t := 131906, hrt := by decide, hc1 := Block67328.hc1851603, hpExp := Block67328.hpExp851603, ht := by decide },
  { original := ⟨67573, by norm_num⟩, p := 851633, hp := Block67328.hp851633, r := 112221, t := 292014, hrt := by decide, hc1 := Block67328.hc1851633, hpExp := Block67328.hpExp851633, ht := by decide },
  { original := ⟨67574, by norm_num⟩, p := 851633, hp := Block67328.hp851633, r := 121454, t := 82826, hrt := by decide, hc1 := Block67328.hc1851633, hpExp := Block67328.hpExp851633, ht := by decide },
  { original := ⟨67575, by norm_num⟩, p := 851633, hp := Block67328.hp851633, r := 185712, t := 476793, hrt := by decide, hc1 := Block67328.hc1851633, hpExp := Block67328.hpExp851633, ht := by decide },
  { original := ⟨67576, by norm_num⟩, p := 851639, hp := Block67328.hp851639, r := 672317, t := 511300, hrt := by decide, hc1 := Block67328.hc1851639, hpExp := Block67328.hpExp851639, ht := by decide },
  { original := ⟨67577, by norm_num⟩, p := 851639, hp := Block67328.hp851639, r := 686497, t := 346411, hrt := by decide, hc1 := Block67328.hc1851639, hpExp := Block67328.hpExp851639, ht := by decide },
  { original := ⟨67578, by norm_num⟩, p := 851639, hp := Block67328.hp851639, r := 786128, t := 845567, hrt := by decide, hc1 := Block67328.hc1851639, hpExp := Block67328.hpExp851639, ht := by decide },
  { original := ⟨67579, by norm_num⟩, p := 851659, hp := Block67328.hp851659, r := 283870, t := 62170, hrt := by decide, hc1 := Block67328.hc1851659, hpExp := Block67328.hpExp851659, ht := by decide },
  { original := ⟨67580, by norm_num⟩, p := 851671, hp := Block67328.hp851671, r := 482607, t := 142575, hrt := by decide, hc1 := Block67328.hc1851671, hpExp := Block67328.hpExp851671, ht := by decide },
  { original := ⟨67581, by norm_num⟩, p := 851677, hp := Block67328.hp851677, r := 174008, t := 678591, hrt := by decide, hc1 := Block67328.hc1851677, hpExp := Block67328.hpExp851677, ht := by decide },
  { original := ⟨67582, by norm_num⟩, p := 851677, hp := Block67328.hp851677, r := 297479, t := 273768, hrt := by decide, hc1 := Block67328.hc1851677, hpExp := Block67328.hpExp851677, ht := by decide },
  { original := ⟨67583, by norm_num⟩, p := 851677, hp := Block67328.hp851677, r := 454011, t := 750995, hrt := by decide, hc1 := Block67328.hc1851677, hpExp := Block67328.hpExp851677, ht := by decide },
  { original := ⟨67584, by norm_num⟩, p := 851723, hp := Block67328.hp851723, r := 457895, t := 650885, hrt := by decide, hc1 := Block67328.hc1851723, hpExp := Block67328.hpExp851723, ht := by decide },
  { original := ⟨67585, by norm_num⟩, p := 851723, hp := Block67328.hp851723, r := 568252, t := 235151, hrt := by decide, hc1 := Block67328.hc1851723, hpExp := Block67328.hpExp851723, ht := by decide },
  { original := ⟨67586, by norm_num⟩, p := 851723, hp := Block67328.hp851723, r := 580807, t := 817410, hrt := by decide, hc1 := Block67328.hc1851723, hpExp := Block67328.hpExp851723, ht := by decide },
  { original := ⟨67587, by norm_num⟩, p := 851749, hp := Block67328.hp851749, r := 397042, t := 842686, hrt := by decide, hc1 := Block67328.hc1851749, hpExp := Block67328.hpExp851749, ht := by decide },
  { original := ⟨67588, by norm_num⟩, p := 851761, hp := Block67328.hp851761, r := 513689, t := 656404, hrt := by decide, hc1 := Block67328.hc1851761, hpExp := Block67328.hpExp851761, ht := by decide },
  { original := ⟨67589, by norm_num⟩, p := 851803, hp := Block67328.hp851803, r := 6014, t := 686401, hrt := by decide, hc1 := Block67328.hc1851803, hpExp := Block67328.hpExp851803, ht := by decide },
  { original := ⟨67590, by norm_num⟩, p := 851803, hp := Block67328.hp851803, r := 149974, t := 464498, hrt := by decide, hc1 := Block67328.hc1851803, hpExp := Block67328.hpExp851803, ht := by decide },
  { original := ⟨67591, by norm_num⟩, p := 851803, hp := Block67328.hp851803, r := 741365, t := 552707, hrt := by decide, hc1 := Block67328.hc1851803, hpExp := Block67328.hpExp851803, ht := by decide },
  { original := ⟨67592, by norm_num⟩, p := 851813, hp := Block67328.hp851813, r := 464108, t := 841982, hrt := by decide, hc1 := Block67328.hc1851813, hpExp := Block67328.hpExp851813, ht := by decide },
  { original := ⟨67593, by norm_num⟩, p := 851821, hp := Block67328.hp851821, r := 6393, t := 536910, hrt := by decide, hc1 := Block67328.hc1851821, hpExp := Block67328.hpExp851821, ht := by decide },
  { original := ⟨67594, by norm_num⟩, p := 851821, hp := Block67328.hp851821, r := 66139, t := 400581, hrt := by decide, hc1 := Block67328.hc1851821, hpExp := Block67328.hpExp851821, ht := by decide },
  { original := ⟨67595, by norm_num⟩, p := 851821, hp := Block67328.hp851821, r := 552956, t := 766151, hrt := by decide, hc1 := Block67328.hc1851821, hpExp := Block67328.hpExp851821, ht := by decide },
  { original := ⟨67596, by norm_num⟩, p := 851831, hp := Block67328.hp851831, r := 825207, t := 298209, hrt := by decide, hc1 := Block67328.hc1851831, hpExp := Block67328.hpExp851831, ht := by decide },
  { original := ⟨67597, by norm_num⟩, p := 851843, hp := Block67328.hp851843, r := 112532, t := 724669, hrt := by decide, hc1 := Block67328.hc1851843, hpExp := Block67328.hpExp851843, ht := by decide },
  { original := ⟨67598, by norm_num⟩, p := 851843, hp := Block67328.hp851843, r := 134410, t := 151110, hrt := by decide, hc1 := Block67328.hc1851843, hpExp := Block67328.hpExp851843, ht := by decide },
  { original := ⟨67599, by norm_num⟩, p := 851843, hp := Block67328.hp851843, r := 710771, t := 827907, hrt := by decide, hc1 := Block67328.hc1851843, hpExp := Block67328.hpExp851843, ht := by decide },
  { original := ⟨67600, by norm_num⟩, p := 851863, hp := Block67328.hp851863, r := 374733, t := 341757, hrt := by decide, hc1 := Block67328.hc1851863, hpExp := Block67328.hpExp851863, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime67328 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert67328 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert67328_original : CertSeq 67328 cert67328 := by intro i; fin_cases i <;> rfl

theorem cert67328_rawRoot (i : Fin 256) : rawEval (cert67328 i).p (cert67328 i).r = 0 := by
  exact cert_rawRoot (cert67328 i)

@[simp] theorem prime67328_absNorm (i : Fin 256) :
    (prime67328 i).asIdeal.absNorm = (cert67328 i).p := by
  simp [prime67328]

@[simp] theorem prime67328_inertiaDeg (i : Fin 256) :
    (prime67328 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime67328]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert67328_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert67328_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime67328_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime67328_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
