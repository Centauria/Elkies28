import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block90112
theorem hp1162537 : Nat.Prime 1162537 := by norm_num
theorem hc11162537 : (K28Cubic.c1 : ZMod 1162537) ≠ 0 := by decide
theorem hpExp1162537 : ¬ 1162537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162543 : Nat.Prime 1162543 := by norm_num
theorem hc11162543 : (K28Cubic.c1 : ZMod 1162543) ≠ 0 := by decide
theorem hpExp1162543 : ¬ 1162543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162547 : Nat.Prime 1162547 := by norm_num
theorem hc11162547 : (K28Cubic.c1 : ZMod 1162547) ≠ 0 := by decide
theorem hpExp1162547 : ¬ 1162547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162573 : Nat.Prime 1162573 := by norm_num
theorem hc11162573 : (K28Cubic.c1 : ZMod 1162573) ≠ 0 := by decide
theorem hpExp1162573 : ¬ 1162573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162583 : Nat.Prime 1162583 := by norm_num
theorem hc11162583 : (K28Cubic.c1 : ZMod 1162583) ≠ 0 := by decide
theorem hpExp1162583 : ¬ 1162583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162597 : Nat.Prime 1162597 := by norm_num
theorem hc11162597 : (K28Cubic.c1 : ZMod 1162597) ≠ 0 := by decide
theorem hpExp1162597 : ¬ 1162597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162621 : Nat.Prime 1162621 := by norm_num
theorem hc11162621 : (K28Cubic.c1 : ZMod 1162621) ≠ 0 := by decide
theorem hpExp1162621 : ¬ 1162621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162649 : Nat.Prime 1162649 := by norm_num
theorem hc11162649 : (K28Cubic.c1 : ZMod 1162649) ≠ 0 := by decide
theorem hpExp1162649 : ¬ 1162649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162663 : Nat.Prime 1162663 := by norm_num
theorem hc11162663 : (K28Cubic.c1 : ZMod 1162663) ≠ 0 := by decide
theorem hpExp1162663 : ¬ 1162663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162669 : Nat.Prime 1162669 := by norm_num
theorem hc11162669 : (K28Cubic.c1 : ZMod 1162669) ≠ 0 := by decide
theorem hpExp1162669 : ¬ 1162669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162691 : Nat.Prime 1162691 := by norm_num
theorem hc11162691 : (K28Cubic.c1 : ZMod 1162691) ≠ 0 := by decide
theorem hpExp1162691 : ¬ 1162691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162709 : Nat.Prime 1162709 := by norm_num
theorem hc11162709 : (K28Cubic.c1 : ZMod 1162709) ≠ 0 := by decide
theorem hpExp1162709 : ¬ 1162709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162729 : Nat.Prime 1162729 := by norm_num
theorem hc11162729 : (K28Cubic.c1 : ZMod 1162729) ≠ 0 := by decide
theorem hpExp1162729 : ¬ 1162729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162741 : Nat.Prime 1162741 := by norm_num
theorem hc11162741 : (K28Cubic.c1 : ZMod 1162741) ≠ 0 := by decide
theorem hpExp1162741 : ¬ 1162741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162751 : Nat.Prime 1162751 := by norm_num
theorem hc11162751 : (K28Cubic.c1 : ZMod 1162751) ≠ 0 := by decide
theorem hpExp1162751 : ¬ 1162751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162753 : Nat.Prime 1162753 := by norm_num
theorem hc11162753 : (K28Cubic.c1 : ZMod 1162753) ≠ 0 := by decide
theorem hpExp1162753 : ¬ 1162753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162771 : Nat.Prime 1162771 := by norm_num
theorem hc11162771 : (K28Cubic.c1 : ZMod 1162771) ≠ 0 := by decide
theorem hpExp1162771 : ¬ 1162771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162789 : Nat.Prime 1162789 := by norm_num
theorem hc11162789 : (K28Cubic.c1 : ZMod 1162789) ≠ 0 := by decide
theorem hpExp1162789 : ¬ 1162789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162793 : Nat.Prime 1162793 := by norm_num
theorem hc11162793 : (K28Cubic.c1 : ZMod 1162793) ≠ 0 := by decide
theorem hpExp1162793 : ¬ 1162793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162807 : Nat.Prime 1162807 := by norm_num
theorem hc11162807 : (K28Cubic.c1 : ZMod 1162807) ≠ 0 := by decide
theorem hpExp1162807 : ¬ 1162807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162853 : Nat.Prime 1162853 := by norm_num
theorem hc11162853 : (K28Cubic.c1 : ZMod 1162853) ≠ 0 := by decide
theorem hpExp1162853 : ¬ 1162853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162859 : Nat.Prime 1162859 := by norm_num
theorem hc11162859 : (K28Cubic.c1 : ZMod 1162859) ≠ 0 := by decide
theorem hpExp1162859 : ¬ 1162859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162867 : Nat.Prime 1162867 := by norm_num
theorem hc11162867 : (K28Cubic.c1 : ZMod 1162867) ≠ 0 := by decide
theorem hpExp1162867 : ¬ 1162867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162877 : Nat.Prime 1162877 := by norm_num
theorem hc11162877 : (K28Cubic.c1 : ZMod 1162877) ≠ 0 := by decide
theorem hpExp1162877 : ¬ 1162877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162897 : Nat.Prime 1162897 := by norm_num
theorem hc11162897 : (K28Cubic.c1 : ZMod 1162897) ≠ 0 := by decide
theorem hpExp1162897 : ¬ 1162897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162927 : Nat.Prime 1162927 := by norm_num
theorem hc11162927 : (K28Cubic.c1 : ZMod 1162927) ≠ 0 := by decide
theorem hpExp1162927 : ¬ 1162927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162937 : Nat.Prime 1162937 := by norm_num
theorem hc11162937 : (K28Cubic.c1 : ZMod 1162937) ≠ 0 := by decide
theorem hpExp1162937 : ¬ 1162937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162943 : Nat.Prime 1162943 := by norm_num
theorem hc11162943 : (K28Cubic.c1 : ZMod 1162943) ≠ 0 := by decide
theorem hpExp1162943 : ¬ 1162943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162957 : Nat.Prime 1162957 := by norm_num
theorem hc11162957 : (K28Cubic.c1 : ZMod 1162957) ≠ 0 := by decide
theorem hpExp1162957 : ¬ 1162957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162969 : Nat.Prime 1162969 := by norm_num
theorem hc11162969 : (K28Cubic.c1 : ZMod 1162969) ≠ 0 := by decide
theorem hpExp1162969 : ¬ 1162969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1162991 : Nat.Prime 1162991 := by norm_num
theorem hc11162991 : (K28Cubic.c1 : ZMod 1162991) ≠ 0 := by decide
theorem hpExp1162991 : ¬ 1162991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1162991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163011 : Nat.Prime 1163011 := by norm_num
theorem hc11163011 : (K28Cubic.c1 : ZMod 1163011) ≠ 0 := by decide
theorem hpExp1163011 : ¬ 1163011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163039 : Nat.Prime 1163039 := by norm_num
theorem hc11163039 : (K28Cubic.c1 : ZMod 1163039) ≠ 0 := by decide
theorem hpExp1163039 : ¬ 1163039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163069 : Nat.Prime 1163069 := by norm_num
theorem hc11163069 : (K28Cubic.c1 : ZMod 1163069) ≠ 0 := by decide
theorem hpExp1163069 : ¬ 1163069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163081 : Nat.Prime 1163081 := by norm_num
theorem hc11163081 : (K28Cubic.c1 : ZMod 1163081) ≠ 0 := by decide
theorem hpExp1163081 : ¬ 1163081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163093 : Nat.Prime 1163093 := by norm_num
theorem hc11163093 : (K28Cubic.c1 : ZMod 1163093) ≠ 0 := by decide
theorem hpExp1163093 : ¬ 1163093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163111 : Nat.Prime 1163111 := by norm_num
theorem hc11163111 : (K28Cubic.c1 : ZMod 1163111) ≠ 0 := by decide
theorem hpExp1163111 : ¬ 1163111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163119 : Nat.Prime 1163119 := by norm_num
theorem hc11163119 : (K28Cubic.c1 : ZMod 1163119) ≠ 0 := by decide
theorem hpExp1163119 : ¬ 1163119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163131 : Nat.Prime 1163131 := by norm_num
theorem hc11163131 : (K28Cubic.c1 : ZMod 1163131) ≠ 0 := by decide
theorem hpExp1163131 : ¬ 1163131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163137 : Nat.Prime 1163137 := by norm_num
theorem hc11163137 : (K28Cubic.c1 : ZMod 1163137) ≠ 0 := by decide
theorem hpExp1163137 : ¬ 1163137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163143 : Nat.Prime 1163143 := by norm_num
theorem hc11163143 : (K28Cubic.c1 : ZMod 1163143) ≠ 0 := by decide
theorem hpExp1163143 : ¬ 1163143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163147 : Nat.Prime 1163147 := by norm_num
theorem hc11163147 : (K28Cubic.c1 : ZMod 1163147) ≠ 0 := by decide
theorem hpExp1163147 : ¬ 1163147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163159 : Nat.Prime 1163159 := by norm_num
theorem hc11163159 : (K28Cubic.c1 : ZMod 1163159) ≠ 0 := by decide
theorem hpExp1163159 : ¬ 1163159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163177 : Nat.Prime 1163177 := by norm_num
theorem hc11163177 : (K28Cubic.c1 : ZMod 1163177) ≠ 0 := by decide
theorem hpExp1163177 : ¬ 1163177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163189 : Nat.Prime 1163189 := by norm_num
theorem hc11163189 : (K28Cubic.c1 : ZMod 1163189) ≠ 0 := by decide
theorem hpExp1163189 : ¬ 1163189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163207 : Nat.Prime 1163207 := by norm_num
theorem hc11163207 : (K28Cubic.c1 : ZMod 1163207) ≠ 0 := by decide
theorem hpExp1163207 : ¬ 1163207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163231 : Nat.Prime 1163231 := by norm_num
theorem hc11163231 : (K28Cubic.c1 : ZMod 1163231) ≠ 0 := by decide
theorem hpExp1163231 : ¬ 1163231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163257 : Nat.Prime 1163257 := by norm_num
theorem hc11163257 : (K28Cubic.c1 : ZMod 1163257) ≠ 0 := by decide
theorem hpExp1163257 : ¬ 1163257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163273 : Nat.Prime 1163273 := by norm_num
theorem hc11163273 : (K28Cubic.c1 : ZMod 1163273) ≠ 0 := by decide
theorem hpExp1163273 : ¬ 1163273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163311 : Nat.Prime 1163311 := by norm_num
theorem hc11163311 : (K28Cubic.c1 : ZMod 1163311) ≠ 0 := by decide
theorem hpExp1163311 : ¬ 1163311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163329 : Nat.Prime 1163329 := by norm_num
theorem hc11163329 : (K28Cubic.c1 : ZMod 1163329) ≠ 0 := by decide
theorem hpExp1163329 : ¬ 1163329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163353 : Nat.Prime 1163353 := by norm_num
theorem hc11163353 : (K28Cubic.c1 : ZMod 1163353) ≠ 0 := by decide
theorem hpExp1163353 : ¬ 1163353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163417 : Nat.Prime 1163417 := by norm_num
theorem hc11163417 : (K28Cubic.c1 : ZMod 1163417) ≠ 0 := by decide
theorem hpExp1163417 : ¬ 1163417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163423 : Nat.Prime 1163423 := by norm_num
theorem hc11163423 : (K28Cubic.c1 : ZMod 1163423) ≠ 0 := by decide
theorem hpExp1163423 : ¬ 1163423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163431 : Nat.Prime 1163431 := by norm_num
theorem hc11163431 : (K28Cubic.c1 : ZMod 1163431) ≠ 0 := by decide
theorem hpExp1163431 : ¬ 1163431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163441 : Nat.Prime 1163441 := by norm_num
theorem hc11163441 : (K28Cubic.c1 : ZMod 1163441) ≠ 0 := by decide
theorem hpExp1163441 : ¬ 1163441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163467 : Nat.Prime 1163467 := by norm_num
theorem hc11163467 : (K28Cubic.c1 : ZMod 1163467) ≠ 0 := by decide
theorem hpExp1163467 : ¬ 1163467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163479 : Nat.Prime 1163479 := by norm_num
theorem hc11163479 : (K28Cubic.c1 : ZMod 1163479) ≠ 0 := by decide
theorem hpExp1163479 : ¬ 1163479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163507 : Nat.Prime 1163507 := by norm_num
theorem hc11163507 : (K28Cubic.c1 : ZMod 1163507) ≠ 0 := by decide
theorem hpExp1163507 : ¬ 1163507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163521 : Nat.Prime 1163521 := by norm_num
theorem hc11163521 : (K28Cubic.c1 : ZMod 1163521) ≠ 0 := by decide
theorem hpExp1163521 : ¬ 1163521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163543 : Nat.Prime 1163543 := by norm_num
theorem hc11163543 : (K28Cubic.c1 : ZMod 1163543) ≠ 0 := by decide
theorem hpExp1163543 : ¬ 1163543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163557 : Nat.Prime 1163557 := by norm_num
theorem hc11163557 : (K28Cubic.c1 : ZMod 1163557) ≠ 0 := by decide
theorem hpExp1163557 : ¬ 1163557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163581 : Nat.Prime 1163581 := by norm_num
theorem hc11163581 : (K28Cubic.c1 : ZMod 1163581) ≠ 0 := by decide
theorem hpExp1163581 : ¬ 1163581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163587 : Nat.Prime 1163587 := by norm_num
theorem hc11163587 : (K28Cubic.c1 : ZMod 1163587) ≠ 0 := by decide
theorem hpExp1163587 : ¬ 1163587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163627 : Nat.Prime 1163627 := by norm_num
theorem hc11163627 : (K28Cubic.c1 : ZMod 1163627) ≠ 0 := by decide
theorem hpExp1163627 : ¬ 1163627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163629 : Nat.Prime 1163629 := by norm_num
theorem hc11163629 : (K28Cubic.c1 : ZMod 1163629) ≠ 0 := by decide
theorem hpExp1163629 : ¬ 1163629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163689 : Nat.Prime 1163689 := by norm_num
theorem hc11163689 : (K28Cubic.c1 : ZMod 1163689) ≠ 0 := by decide
theorem hpExp1163689 : ¬ 1163689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163713 : Nat.Prime 1163713 := by norm_num
theorem hc11163713 : (K28Cubic.c1 : ZMod 1163713) ≠ 0 := by decide
theorem hpExp1163713 : ¬ 1163713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163717 : Nat.Prime 1163717 := by norm_num
theorem hc11163717 : (K28Cubic.c1 : ZMod 1163717) ≠ 0 := by decide
theorem hpExp1163717 : ¬ 1163717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163719 : Nat.Prime 1163719 := by norm_num
theorem hc11163719 : (K28Cubic.c1 : ZMod 1163719) ≠ 0 := by decide
theorem hpExp1163719 : ¬ 1163719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163737 : Nat.Prime 1163737 := by norm_num
theorem hc11163737 : (K28Cubic.c1 : ZMod 1163737) ≠ 0 := by decide
theorem hpExp1163737 : ¬ 1163737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163753 : Nat.Prime 1163753 := by norm_num
theorem hc11163753 : (K28Cubic.c1 : ZMod 1163753) ≠ 0 := by decide
theorem hpExp1163753 : ¬ 1163753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163759 : Nat.Prime 1163759 := by norm_num
theorem hc11163759 : (K28Cubic.c1 : ZMod 1163759) ≠ 0 := by decide
theorem hpExp1163759 : ¬ 1163759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163783 : Nat.Prime 1163783 := by norm_num
theorem hc11163783 : (K28Cubic.c1 : ZMod 1163783) ≠ 0 := by decide
theorem hpExp1163783 : ¬ 1163783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163831 : Nat.Prime 1163831 := by norm_num
theorem hc11163831 : (K28Cubic.c1 : ZMod 1163831) ≠ 0 := by decide
theorem hpExp1163831 : ¬ 1163831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163843 : Nat.Prime 1163843 := by norm_num
theorem hc11163843 : (K28Cubic.c1 : ZMod 1163843) ≠ 0 := by decide
theorem hpExp1163843 : ¬ 1163843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163849 : Nat.Prime 1163849 := by norm_num
theorem hc11163849 : (K28Cubic.c1 : ZMod 1163849) ≠ 0 := by decide
theorem hpExp1163849 : ¬ 1163849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163891 : Nat.Prime 1163891 := by norm_num
theorem hc11163891 : (K28Cubic.c1 : ZMod 1163891) ≠ 0 := by decide
theorem hpExp1163891 : ¬ 1163891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163923 : Nat.Prime 1163923 := by norm_num
theorem hc11163923 : (K28Cubic.c1 : ZMod 1163923) ≠ 0 := by decide
theorem hpExp1163923 : ¬ 1163923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163947 : Nat.Prime 1163947 := by norm_num
theorem hc11163947 : (K28Cubic.c1 : ZMod 1163947) ≠ 0 := by decide
theorem hpExp1163947 : ¬ 1163947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163969 : Nat.Prime 1163969 := by norm_num
theorem hc11163969 : (K28Cubic.c1 : ZMod 1163969) ≠ 0 := by decide
theorem hpExp1163969 : ¬ 1163969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163971 : Nat.Prime 1163971 := by norm_num
theorem hc11163971 : (K28Cubic.c1 : ZMod 1163971) ≠ 0 := by decide
theorem hpExp1163971 : ¬ 1163971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1163993 : Nat.Prime 1163993 := by norm_num
theorem hc11163993 : (K28Cubic.c1 : ZMod 1163993) ≠ 0 := by decide
theorem hpExp1163993 : ¬ 1163993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1163993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164001 : Nat.Prime 1164001 := by norm_num
theorem hc11164001 : (K28Cubic.c1 : ZMod 1164001) ≠ 0 := by decide
theorem hpExp1164001 : ¬ 1164001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164029 : Nat.Prime 1164029 := by norm_num
theorem hc11164029 : (K28Cubic.c1 : ZMod 1164029) ≠ 0 := by decide
theorem hpExp1164029 : ¬ 1164029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164043 : Nat.Prime 1164043 := by norm_num
theorem hc11164043 : (K28Cubic.c1 : ZMod 1164043) ≠ 0 := by decide
theorem hpExp1164043 : ¬ 1164043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164067 : Nat.Prime 1164067 := by norm_num
theorem hc11164067 : (K28Cubic.c1 : ZMod 1164067) ≠ 0 := by decide
theorem hpExp1164067 : ¬ 1164067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164077 : Nat.Prime 1164077 := by norm_num
theorem hc11164077 : (K28Cubic.c1 : ZMod 1164077) ≠ 0 := by decide
theorem hpExp1164077 : ¬ 1164077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164091 : Nat.Prime 1164091 := by norm_num
theorem hc11164091 : (K28Cubic.c1 : ZMod 1164091) ≠ 0 := by decide
theorem hpExp1164091 : ¬ 1164091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164101 : Nat.Prime 1164101 := by norm_num
theorem hc11164101 : (K28Cubic.c1 : ZMod 1164101) ≠ 0 := by decide
theorem hpExp1164101 : ¬ 1164101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164181 : Nat.Prime 1164181 := by norm_num
theorem hc11164181 : (K28Cubic.c1 : ZMod 1164181) ≠ 0 := by decide
theorem hpExp1164181 : ¬ 1164181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164199 : Nat.Prime 1164199 := by norm_num
theorem hc11164199 : (K28Cubic.c1 : ZMod 1164199) ≠ 0 := by decide
theorem hpExp1164199 : ¬ 1164199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164253 : Nat.Prime 1164253 := by norm_num
theorem hc11164253 : (K28Cubic.c1 : ZMod 1164253) ≠ 0 := by decide
theorem hpExp1164253 : ¬ 1164253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164343 : Nat.Prime 1164343 := by norm_num
theorem hc11164343 : (K28Cubic.c1 : ZMod 1164343) ≠ 0 := by decide
theorem hpExp1164343 : ¬ 1164343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164409 : Nat.Prime 1164409 := by norm_num
theorem hc11164409 : (K28Cubic.c1 : ZMod 1164409) ≠ 0 := by decide
theorem hpExp1164409 : ¬ 1164409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164419 : Nat.Prime 1164419 := by norm_num
theorem hc11164419 : (K28Cubic.c1 : ZMod 1164419) ≠ 0 := by decide
theorem hpExp1164419 : ¬ 1164419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164431 : Nat.Prime 1164431 := by norm_num
theorem hc11164431 : (K28Cubic.c1 : ZMod 1164431) ≠ 0 := by decide
theorem hpExp1164431 : ¬ 1164431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164433 : Nat.Prime 1164433 := by norm_num
theorem hc11164433 : (K28Cubic.c1 : ZMod 1164433) ≠ 0 := by decide
theorem hpExp1164433 : ¬ 1164433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164461 : Nat.Prime 1164461 := by norm_num
theorem hc11164461 : (K28Cubic.c1 : ZMod 1164461) ≠ 0 := by decide
theorem hpExp1164461 : ¬ 1164461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164479 : Nat.Prime 1164479 := by norm_num
theorem hc11164479 : (K28Cubic.c1 : ZMod 1164479) ≠ 0 := by decide
theorem hpExp1164479 : ¬ 1164479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164503 : Nat.Prime 1164503 := by norm_num
theorem hc11164503 : (K28Cubic.c1 : ZMod 1164503) ≠ 0 := by decide
theorem hpExp1164503 : ¬ 1164503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164521 : Nat.Prime 1164521 := by norm_num
theorem hc11164521 : (K28Cubic.c1 : ZMod 1164521) ≠ 0 := by decide
theorem hpExp1164521 : ¬ 1164521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164533 : Nat.Prime 1164533 := by norm_num
theorem hc11164533 : (K28Cubic.c1 : ZMod 1164533) ≠ 0 := by decide
theorem hpExp1164533 : ¬ 1164533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164571 : Nat.Prime 1164571 := by norm_num
theorem hc11164571 : (K28Cubic.c1 : ZMod 1164571) ≠ 0 := by decide
theorem hpExp1164571 : ¬ 1164571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164587 : Nat.Prime 1164587 := by norm_num
theorem hc11164587 : (K28Cubic.c1 : ZMod 1164587) ≠ 0 := by decide
theorem hpExp1164587 : ¬ 1164587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164589 : Nat.Prime 1164589 := by norm_num
theorem hc11164589 : (K28Cubic.c1 : ZMod 1164589) ≠ 0 := by decide
theorem hpExp1164589 : ¬ 1164589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164593 : Nat.Prime 1164593 := by norm_num
theorem hc11164593 : (K28Cubic.c1 : ZMod 1164593) ≠ 0 := by decide
theorem hpExp1164593 : ¬ 1164593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164607 : Nat.Prime 1164607 := by norm_num
theorem hc11164607 : (K28Cubic.c1 : ZMod 1164607) ≠ 0 := by decide
theorem hpExp1164607 : ¬ 1164607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164623 : Nat.Prime 1164623 := by norm_num
theorem hc11164623 : (K28Cubic.c1 : ZMod 1164623) ≠ 0 := by decide
theorem hpExp1164623 : ¬ 1164623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164641 : Nat.Prime 1164641 := by norm_num
theorem hc11164641 : (K28Cubic.c1 : ZMod 1164641) ≠ 0 := by decide
theorem hpExp1164641 : ¬ 1164641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164659 : Nat.Prime 1164659 := by norm_num
theorem hc11164659 : (K28Cubic.c1 : ZMod 1164659) ≠ 0 := by decide
theorem hpExp1164659 : ¬ 1164659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164671 : Nat.Prime 1164671 := by norm_num
theorem hc11164671 : (K28Cubic.c1 : ZMod 1164671) ≠ 0 := by decide
theorem hpExp1164671 : ¬ 1164671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164689 : Nat.Prime 1164689 := by norm_num
theorem hc11164689 : (K28Cubic.c1 : ZMod 1164689) ≠ 0 := by decide
theorem hpExp1164689 : ¬ 1164689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164731 : Nat.Prime 1164731 := by norm_num
theorem hc11164731 : (K28Cubic.c1 : ZMod 1164731) ≠ 0 := by decide
theorem hpExp1164731 : ¬ 1164731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164791 : Nat.Prime 1164791 := by norm_num
theorem hc11164791 : (K28Cubic.c1 : ZMod 1164791) ≠ 0 := by decide
theorem hpExp1164791 : ¬ 1164791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164799 : Nat.Prime 1164799 := by norm_num
theorem hc11164799 : (K28Cubic.c1 : ZMod 1164799) ≠ 0 := by decide
theorem hpExp1164799 : ¬ 1164799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164803 : Nat.Prime 1164803 := by norm_num
theorem hc11164803 : (K28Cubic.c1 : ZMod 1164803) ≠ 0 := by decide
theorem hpExp1164803 : ¬ 1164803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164817 : Nat.Prime 1164817 := by norm_num
theorem hc11164817 : (K28Cubic.c1 : ZMod 1164817) ≠ 0 := by decide
theorem hpExp1164817 : ¬ 1164817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164829 : Nat.Prime 1164829 := by norm_num
theorem hc11164829 : (K28Cubic.c1 : ZMod 1164829) ≠ 0 := by decide
theorem hpExp1164829 : ¬ 1164829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164853 : Nat.Prime 1164853 := by norm_num
theorem hc11164853 : (K28Cubic.c1 : ZMod 1164853) ≠ 0 := by decide
theorem hpExp1164853 : ¬ 1164853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164859 : Nat.Prime 1164859 := by norm_num
theorem hc11164859 : (K28Cubic.c1 : ZMod 1164859) ≠ 0 := by decide
theorem hpExp1164859 : ¬ 1164859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164869 : Nat.Prime 1164869 := by norm_num
theorem hc11164869 : (K28Cubic.c1 : ZMod 1164869) ≠ 0 := by decide
theorem hpExp1164869 : ¬ 1164869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164899 : Nat.Prime 1164899 := by norm_num
theorem hc11164899 : (K28Cubic.c1 : ZMod 1164899) ≠ 0 := by decide
theorem hpExp1164899 : ¬ 1164899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164937 : Nat.Prime 1164937 := by norm_num
theorem hc11164937 : (K28Cubic.c1 : ZMod 1164937) ≠ 0 := by decide
theorem hpExp1164937 : ¬ 1164937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164967 : Nat.Prime 1164967 := by norm_num
theorem hc11164967 : (K28Cubic.c1 : ZMod 1164967) ≠ 0 := by decide
theorem hpExp1164967 : ¬ 1164967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164979 : Nat.Prime 1164979 := by norm_num
theorem hc11164979 : (K28Cubic.c1 : ZMod 1164979) ≠ 0 := by decide
theorem hpExp1164979 : ¬ 1164979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1164997 : Nat.Prime 1164997 := by norm_num
theorem hc11164997 : (K28Cubic.c1 : ZMod 1164997) ≠ 0 := by decide
theorem hpExp1164997 : ¬ 1164997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1164997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165001 : Nat.Prime 1165001 := by norm_num
theorem hc11165001 : (K28Cubic.c1 : ZMod 1165001) ≠ 0 := by decide
theorem hpExp1165001 : ¬ 1165001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165037 : Nat.Prime 1165037 := by norm_num
theorem hc11165037 : (K28Cubic.c1 : ZMod 1165037) ≠ 0 := by decide
theorem hpExp1165037 : ¬ 1165037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165057 : Nat.Prime 1165057 := by norm_num
theorem hc11165057 : (K28Cubic.c1 : ZMod 1165057) ≠ 0 := by decide
theorem hpExp1165057 : ¬ 1165057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165069 : Nat.Prime 1165069 := by norm_num
theorem hc11165069 : (K28Cubic.c1 : ZMod 1165069) ≠ 0 := by decide
theorem hpExp1165069 : ¬ 1165069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165079 : Nat.Prime 1165079 := by norm_num
theorem hc11165079 : (K28Cubic.c1 : ZMod 1165079) ≠ 0 := by decide
theorem hpExp1165079 : ¬ 1165079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165103 : Nat.Prime 1165103 := by norm_num
theorem hc11165103 : (K28Cubic.c1 : ZMod 1165103) ≠ 0 := by decide
theorem hpExp1165103 : ¬ 1165103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165121 : Nat.Prime 1165121 := by norm_num
theorem hc11165121 : (K28Cubic.c1 : ZMod 1165121) ≠ 0 := by decide
theorem hpExp1165121 : ¬ 1165121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165127 : Nat.Prime 1165127 := by norm_num
theorem hc11165127 : (K28Cubic.c1 : ZMod 1165127) ≠ 0 := by decide
theorem hpExp1165127 : ¬ 1165127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165139 : Nat.Prime 1165139 := by norm_num
theorem hc11165139 : (K28Cubic.c1 : ZMod 1165139) ≠ 0 := by decide
theorem hpExp1165139 : ¬ 1165139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165147 : Nat.Prime 1165147 := by norm_num
theorem hc11165147 : (K28Cubic.c1 : ZMod 1165147) ≠ 0 := by decide
theorem hpExp1165147 : ¬ 1165147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165183 : Nat.Prime 1165183 := by norm_num
theorem hc11165183 : (K28Cubic.c1 : ZMod 1165183) ≠ 0 := by decide
theorem hpExp1165183 : ¬ 1165183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165189 : Nat.Prime 1165189 := by norm_num
theorem hc11165189 : (K28Cubic.c1 : ZMod 1165189) ≠ 0 := by decide
theorem hpExp1165189 : ¬ 1165189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165193 : Nat.Prime 1165193 := by norm_num
theorem hc11165193 : (K28Cubic.c1 : ZMod 1165193) ≠ 0 := by decide
theorem hpExp1165193 : ¬ 1165193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165201 : Nat.Prime 1165201 := by norm_num
theorem hc11165201 : (K28Cubic.c1 : ZMod 1165201) ≠ 0 := by decide
theorem hpExp1165201 : ¬ 1165201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165207 : Nat.Prime 1165207 := by norm_num
theorem hc11165207 : (K28Cubic.c1 : ZMod 1165207) ≠ 0 := by decide
theorem hpExp1165207 : ¬ 1165207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165217 : Nat.Prime 1165217 := by norm_num
theorem hc11165217 : (K28Cubic.c1 : ZMod 1165217) ≠ 0 := by decide
theorem hpExp1165217 : ¬ 1165217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165223 : Nat.Prime 1165223 := by norm_num
theorem hc11165223 : (K28Cubic.c1 : ZMod 1165223) ≠ 0 := by decide
theorem hpExp1165223 : ¬ 1165223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165273 : Nat.Prime 1165273 := by norm_num
theorem hc11165273 : (K28Cubic.c1 : ZMod 1165273) ≠ 0 := by decide
theorem hpExp1165273 : ¬ 1165273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165301 : Nat.Prime 1165301 := by norm_num
theorem hc11165301 : (K28Cubic.c1 : ZMod 1165301) ≠ 0 := by decide
theorem hpExp1165301 : ¬ 1165301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165349 : Nat.Prime 1165349 := by norm_num
theorem hc11165349 : (K28Cubic.c1 : ZMod 1165349) ≠ 0 := by decide
theorem hpExp1165349 : ¬ 1165349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165357 : Nat.Prime 1165357 := by norm_num
theorem hc11165357 : (K28Cubic.c1 : ZMod 1165357) ≠ 0 := by decide
theorem hpExp1165357 : ¬ 1165357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165363 : Nat.Prime 1165363 := by norm_num
theorem hc11165363 : (K28Cubic.c1 : ZMod 1165363) ≠ 0 := by decide
theorem hpExp1165363 : ¬ 1165363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165379 : Nat.Prime 1165379 := by norm_num
theorem hc11165379 : (K28Cubic.c1 : ZMod 1165379) ≠ 0 := by decide
theorem hpExp1165379 : ¬ 1165379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165397 : Nat.Prime 1165397 := by norm_num
theorem hc11165397 : (K28Cubic.c1 : ZMod 1165397) ≠ 0 := by decide
theorem hpExp1165397 : ¬ 1165397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165399 : Nat.Prime 1165399 := by norm_num
theorem hc11165399 : (K28Cubic.c1 : ZMod 1165399) ≠ 0 := by decide
theorem hpExp1165399 : ¬ 1165399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165447 : Nat.Prime 1165447 := by norm_num
theorem hc11165447 : (K28Cubic.c1 : ZMod 1165447) ≠ 0 := by decide
theorem hpExp1165447 : ¬ 1165447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165511 : Nat.Prime 1165511 := by norm_num
theorem hc11165511 : (K28Cubic.c1 : ZMod 1165511) ≠ 0 := by decide
theorem hpExp1165511 : ¬ 1165511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165529 : Nat.Prime 1165529 := by norm_num
theorem hc11165529 : (K28Cubic.c1 : ZMod 1165529) ≠ 0 := by decide
theorem hpExp1165529 : ¬ 1165529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165531 : Nat.Prime 1165531 := by norm_num
theorem hc11165531 : (K28Cubic.c1 : ZMod 1165531) ≠ 0 := by decide
theorem hpExp1165531 : ¬ 1165531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165579 : Nat.Prime 1165579 := by norm_num
theorem hc11165579 : (K28Cubic.c1 : ZMod 1165579) ≠ 0 := by decide
theorem hpExp1165579 : ¬ 1165579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165583 : Nat.Prime 1165583 := by norm_num
theorem hc11165583 : (K28Cubic.c1 : ZMod 1165583) ≠ 0 := by decide
theorem hpExp1165583 : ¬ 1165583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165643 : Nat.Prime 1165643 := by norm_num
theorem hc11165643 : (K28Cubic.c1 : ZMod 1165643) ≠ 0 := by decide
theorem hpExp1165643 : ¬ 1165643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165667 : Nat.Prime 1165667 := by norm_num
theorem hc11165667 : (K28Cubic.c1 : ZMod 1165667) ≠ 0 := by decide
theorem hpExp1165667 : ¬ 1165667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165691 : Nat.Prime 1165691 := by norm_num
theorem hc11165691 : (K28Cubic.c1 : ZMod 1165691) ≠ 0 := by decide
theorem hpExp1165691 : ¬ 1165691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165711 : Nat.Prime 1165711 := by norm_num
theorem hc11165711 : (K28Cubic.c1 : ZMod 1165711) ≠ 0 := by decide
theorem hpExp1165711 : ¬ 1165711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165721 : Nat.Prime 1165721 := by norm_num
theorem hc11165721 : (K28Cubic.c1 : ZMod 1165721) ≠ 0 := by decide
theorem hpExp1165721 : ¬ 1165721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165729 : Nat.Prime 1165729 := by norm_num
theorem hc11165729 : (K28Cubic.c1 : ZMod 1165729) ≠ 0 := by decide
theorem hpExp1165729 : ¬ 1165729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165751 : Nat.Prime 1165751 := by norm_num
theorem hc11165751 : (K28Cubic.c1 : ZMod 1165751) ≠ 0 := by decide
theorem hpExp1165751 : ¬ 1165751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165777 : Nat.Prime 1165777 := by norm_num
theorem hc11165777 : (K28Cubic.c1 : ZMod 1165777) ≠ 0 := by decide
theorem hpExp1165777 : ¬ 1165777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165789 : Nat.Prime 1165789 := by norm_num
theorem hc11165789 : (K28Cubic.c1 : ZMod 1165789) ≠ 0 := by decide
theorem hpExp1165789 : ¬ 1165789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165819 : Nat.Prime 1165819 := by norm_num
theorem hc11165819 : (K28Cubic.c1 : ZMod 1165819) ≠ 0 := by decide
theorem hpExp1165819 : ¬ 1165819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165831 : Nat.Prime 1165831 := by norm_num
theorem hc11165831 : (K28Cubic.c1 : ZMod 1165831) ≠ 0 := by decide
theorem hpExp1165831 : ¬ 1165831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165837 : Nat.Prime 1165837 := by norm_num
theorem hc11165837 : (K28Cubic.c1 : ZMod 1165837) ≠ 0 := by decide
theorem hpExp1165837 : ¬ 1165837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165849 : Nat.Prime 1165849 := by norm_num
theorem hc11165849 : (K28Cubic.c1 : ZMod 1165849) ≠ 0 := by decide
theorem hpExp1165849 : ¬ 1165849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165861 : Nat.Prime 1165861 := by norm_num
theorem hc11165861 : (K28Cubic.c1 : ZMod 1165861) ≠ 0 := by decide
theorem hpExp1165861 : ¬ 1165861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1165873 : Nat.Prime 1165873 := by norm_num
theorem hc11165873 : (K28Cubic.c1 : ZMod 1165873) ≠ 0 := by decide
theorem hpExp1165873 : ¬ 1165873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1165873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block90112

/-- Raw-root certificates 90112 through 90367; original columns are stored explicitly. -/
def cert90112 : Fin 256 → RootCert := ![
  { original := ⟨90129, by norm_num⟩, p := 1162537, hp := Block90112.hp1162537, r := 687123, t := 707214, hrt := by decide, hc1 := Block90112.hc11162537, hpExp := Block90112.hpExp1162537, ht := by decide },
  { original := ⟨90130, by norm_num⟩, p := 1162543, hp := Block90112.hp1162543, r := 1139978, t := 43307, hrt := by decide, hc1 := Block90112.hc11162543, hpExp := Block90112.hpExp1162543, ht := by decide },
  { original := ⟨90131, by norm_num⟩, p := 1162547, hp := Block90112.hp1162547, r := 438133, t := 36212, hrt := by decide, hc1 := Block90112.hc11162547, hpExp := Block90112.hpExp1162547, ht := by decide },
  { original := ⟨90132, by norm_num⟩, p := 1162573, hp := Block90112.hp1162573, r := 37892, t := 94139, hrt := by decide, hc1 := Block90112.hc11162573, hpExp := Block90112.hpExp1162573, ht := by decide },
  { original := ⟨90133, by norm_num⟩, p := 1162583, hp := Block90112.hp1162583, r := 961108, t := 168156, hrt := by decide, hc1 := Block90112.hc11162583, hpExp := Block90112.hpExp1162583, ht := by decide },
  { original := ⟨90134, by norm_num⟩, p := 1162597, hp := Block90112.hp1162597, r := 826522, t := 558815, hrt := by decide, hc1 := Block90112.hc11162597, hpExp := Block90112.hpExp1162597, ht := by decide },
  { original := ⟨90135, by norm_num⟩, p := 1162621, hp := Block90112.hp1162621, r := 639484, t := 542301, hrt := by decide, hc1 := Block90112.hc11162621, hpExp := Block90112.hpExp1162621, ht := by decide },
  { original := ⟨90136, by norm_num⟩, p := 1162649, hp := Block90112.hp1162649, r := 1147444, t := 212903, hrt := by decide, hc1 := Block90112.hc11162649, hpExp := Block90112.hpExp1162649, ht := by decide },
  { original := ⟨90137, by norm_num⟩, p := 1162663, hp := Block90112.hp1162663, r := 297169, t := 144797, hrt := by decide, hc1 := Block90112.hc11162663, hpExp := Block90112.hpExp1162663, ht := by decide },
  { original := ⟨90138, by norm_num⟩, p := 1162669, hp := Block90112.hp1162669, r := 997677, t := 974471, hrt := by decide, hc1 := Block90112.hc11162669, hpExp := Block90112.hpExp1162669, ht := by decide },
  { original := ⟨90139, by norm_num⟩, p := 1162691, hp := Block90112.hp1162691, r := 312005, t := 864859, hrt := by decide, hc1 := Block90112.hc11162691, hpExp := Block90112.hpExp1162691, ht := by decide },
  { original := ⟨90140, by norm_num⟩, p := 1162709, hp := Block90112.hp1162709, r := 453710, t := 829766, hrt := by decide, hc1 := Block90112.hc11162709, hpExp := Block90112.hpExp1162709, ht := by decide },
  { original := ⟨90141, by norm_num⟩, p := 1162729, hp := Block90112.hp1162729, r := 463069, t := 528075, hrt := by decide, hc1 := Block90112.hc11162729, hpExp := Block90112.hpExp1162729, ht := by decide },
  { original := ⟨90142, by norm_num⟩, p := 1162729, hp := Block90112.hp1162729, r := 761934, t := 997627, hrt := by decide, hc1 := Block90112.hc11162729, hpExp := Block90112.hpExp1162729, ht := by decide },
  { original := ⟨90143, by norm_num⟩, p := 1162729, hp := Block90112.hp1162729, r := 818221, t := 799756, hrt := by decide, hc1 := Block90112.hc11162729, hpExp := Block90112.hpExp1162729, ht := by decide },
  { original := ⟨90144, by norm_num⟩, p := 1162741, hp := Block90112.hp1162741, r := 703015, t := 663017, hrt := by decide, hc1 := Block90112.hc11162741, hpExp := Block90112.hpExp1162741, ht := by decide },
  { original := ⟨90145, by norm_num⟩, p := 1162751, hp := Block90112.hp1162751, r := 740705, t := 38501, hrt := by decide, hc1 := Block90112.hc11162751, hpExp := Block90112.hpExp1162751, ht := by decide },
  { original := ⟨90146, by norm_num⟩, p := 1162753, hp := Block90112.hp1162753, r := 127861, t := 179977, hrt := by decide, hc1 := Block90112.hc11162753, hpExp := Block90112.hpExp1162753, ht := by decide },
  { original := ⟨90147, by norm_num⟩, p := 1162753, hp := Block90112.hp1162753, r := 660651, t := 749698, hrt := by decide, hc1 := Block90112.hc11162753, hpExp := Block90112.hpExp1162753, ht := by decide },
  { original := ⟨90148, by norm_num⟩, p := 1162753, hp := Block90112.hp1162753, r := 1016859, t := 233078, hrt := by decide, hc1 := Block90112.hc11162753, hpExp := Block90112.hpExp1162753, ht := by decide },
  { original := ⟨90149, by norm_num⟩, p := 1162771, hp := Block90112.hp1162771, r := 694472, t := 1033444, hrt := by decide, hc1 := Block90112.hc11162771, hpExp := Block90112.hpExp1162771, ht := by decide },
  { original := ⟨90150, by norm_num⟩, p := 1162789, hp := Block90112.hp1162789, r := 400081, t := 448879, hrt := by decide, hc1 := Block90112.hc11162789, hpExp := Block90112.hpExp1162789, ht := by decide },
  { original := ⟨90151, by norm_num⟩, p := 1162793, hp := Block90112.hp1162793, r := 606496, t := 580732, hrt := by decide, hc1 := Block90112.hc11162793, hpExp := Block90112.hpExp1162793, ht := by decide },
  { original := ⟨90152, by norm_num⟩, p := 1162807, hp := Block90112.hp1162807, r := 552320, t := 374943, hrt := by decide, hc1 := Block90112.hc11162807, hpExp := Block90112.hpExp1162807, ht := by decide },
  { original := ⟨90153, by norm_num⟩, p := 1162853, hp := Block90112.hp1162853, r := 696750, t := 764529, hrt := by decide, hc1 := Block90112.hc11162853, hpExp := Block90112.hpExp1162853, ht := by decide },
  { original := ⟨90154, by norm_num⟩, p := 1162853, hp := Block90112.hp1162853, r := 740028, t := 12761, hrt := by decide, hc1 := Block90112.hc11162853, hpExp := Block90112.hpExp1162853, ht := by decide },
  { original := ⟨90155, by norm_num⟩, p := 1162853, hp := Block90112.hp1162853, r := 798265, t := 385563, hrt := by decide, hc1 := Block90112.hc11162853, hpExp := Block90112.hpExp1162853, ht := by decide },
  { original := ⟨90156, by norm_num⟩, p := 1162859, hp := Block90112.hp1162859, r := 944700, t := 877048, hrt := by decide, hc1 := Block90112.hc11162859, hpExp := Block90112.hpExp1162859, ht := by decide },
  { original := ⟨90157, by norm_num⟩, p := 1162867, hp := Block90112.hp1162867, r := 284719, t := 985394, hrt := by decide, hc1 := Block90112.hc11162867, hpExp := Block90112.hpExp1162867, ht := by decide },
  { original := ⟨90158, by norm_num⟩, p := 1162877, hp := Block90112.hp1162877, r := 345219, t := 367167, hrt := by decide, hc1 := Block90112.hc11162877, hpExp := Block90112.hpExp1162877, ht := by decide },
  { original := ⟨90159, by norm_num⟩, p := 1162877, hp := Block90112.hp1162877, r := 859006, t := 629247, hrt := by decide, hc1 := Block90112.hc11162877, hpExp := Block90112.hpExp1162877, ht := by decide },
  { original := ⟨90160, by norm_num⟩, p := 1162877, hp := Block90112.hp1162877, r := 1100717, t := 166463, hrt := by decide, hc1 := Block90112.hc11162877, hpExp := Block90112.hpExp1162877, ht := by decide },
  { original := ⟨90161, by norm_num⟩, p := 1162897, hp := Block90112.hp1162897, r := 310814, t := 340385, hrt := by decide, hc1 := Block90112.hc11162897, hpExp := Block90112.hpExp1162897, ht := by decide },
  { original := ⟨90162, by norm_num⟩, p := 1162927, hp := Block90112.hp1162927, r := 746302, t := 506023, hrt := by decide, hc1 := Block90112.hc11162927, hpExp := Block90112.hpExp1162927, ht := by decide },
  { original := ⟨90163, by norm_num⟩, p := 1162937, hp := Block90112.hp1162937, r := 44447, t := 266339, hrt := by decide, hc1 := Block90112.hc11162937, hpExp := Block90112.hpExp1162937, ht := by decide },
  { original := ⟨90164, by norm_num⟩, p := 1162937, hp := Block90112.hp1162937, r := 315043, t := 338261, hrt := by decide, hc1 := Block90112.hc11162937, hpExp := Block90112.hpExp1162937, ht := by decide },
  { original := ⟨90165, by norm_num⟩, p := 1162937, hp := Block90112.hp1162937, r := 929190, t := 558337, hrt := by decide, hc1 := Block90112.hc11162937, hpExp := Block90112.hpExp1162937, ht := by decide },
  { original := ⟨90166, by norm_num⟩, p := 1162943, hp := Block90112.hp1162943, r := 1106513, t := 418624, hrt := by decide, hc1 := Block90112.hc11162943, hpExp := Block90112.hpExp1162943, ht := by decide },
  { original := ⟨90167, by norm_num⟩, p := 1162957, hp := Block90112.hp1162957, r := 223482, t := 417518, hrt := by decide, hc1 := Block90112.hc11162957, hpExp := Block90112.hpExp1162957, ht := by decide },
  { original := ⟨90168, by norm_num⟩, p := 1162969, hp := Block90112.hp1162969, r := 530769, t := 244230, hrt := by decide, hc1 := Block90112.hc11162969, hpExp := Block90112.hpExp1162969, ht := by decide },
  { original := ⟨90169, by norm_num⟩, p := 1162991, hp := Block90112.hp1162991, r := 70278, t := 368766, hrt := by decide, hc1 := Block90112.hc11162991, hpExp := Block90112.hpExp1162991, ht := by decide },
  { original := ⟨90170, by norm_num⟩, p := 1162991, hp := Block90112.hp1162991, r := 544829, t := 180142, hrt := by decide, hc1 := Block90112.hc11162991, hpExp := Block90112.hpExp1162991, ht := by decide },
  { original := ⟨90171, by norm_num⟩, p := 1162991, hp := Block90112.hp1162991, r := 573451, t := 614083, hrt := by decide, hc1 := Block90112.hc11162991, hpExp := Block90112.hpExp1162991, ht := by decide },
  { original := ⟨90172, by norm_num⟩, p := 1163011, hp := Block90112.hp1163011, r := 57789, t := 1093708, hrt := by decide, hc1 := Block90112.hc11163011, hpExp := Block90112.hpExp1163011, ht := by decide },
  { original := ⟨90173, by norm_num⟩, p := 1163011, hp := Block90112.hp1163011, r := 128203, t := 511410, hrt := by decide, hc1 := Block90112.hc11163011, hpExp := Block90112.hpExp1163011, ht := by decide },
  { original := ⟨90174, by norm_num⟩, p := 1163011, hp := Block90112.hp1163011, r := 546118, t := 720904, hrt := by decide, hc1 := Block90112.hc11163011, hpExp := Block90112.hpExp1163011, ht := by decide },
  { original := ⟨90175, by norm_num⟩, p := 1163039, hp := Block90112.hp1163039, r := 439400, t := 316276, hrt := by decide, hc1 := Block90112.hc11163039, hpExp := Block90112.hpExp1163039, ht := by decide },
  { original := ⟨90176, by norm_num⟩, p := 1163069, hp := Block90112.hp1163069, r := 390269, t := 332144, hrt := by decide, hc1 := Block90112.hc11163069, hpExp := Block90112.hpExp1163069, ht := by decide },
  { original := ⟨90177, by norm_num⟩, p := 1163081, hp := Block90112.hp1163081, r := 987760, t := 408568, hrt := by decide, hc1 := Block90112.hc11163081, hpExp := Block90112.hpExp1163081, ht := by decide },
  { original := ⟨90178, by norm_num⟩, p := 1163093, hp := Block90112.hp1163093, r := 897845, t := 591868, hrt := by decide, hc1 := Block90112.hc11163093, hpExp := Block90112.hpExp1163093, ht := by decide },
  { original := ⟨90179, by norm_num⟩, p := 1163111, hp := Block90112.hp1163111, r := 93535, t := 521004, hrt := by decide, hc1 := Block90112.hc11163111, hpExp := Block90112.hpExp1163111, ht := by decide },
  { original := ⟨90180, by norm_num⟩, p := 1163119, hp := Block90112.hp1163119, r := 859256, t := 327432, hrt := by decide, hc1 := Block90112.hc11163119, hpExp := Block90112.hpExp1163119, ht := by decide },
  { original := ⟨90181, by norm_num⟩, p := 1163131, hp := Block90112.hp1163131, r := 613632, t := 1031699, hrt := by decide, hc1 := Block90112.hc11163131, hpExp := Block90112.hpExp1163131, ht := by decide },
  { original := ⟨90182, by norm_num⟩, p := 1163131, hp := Block90112.hp1163131, r := 1092988, t := 330597, hrt := by decide, hc1 := Block90112.hc11163131, hpExp := Block90112.hpExp1163131, ht := by decide },
  { original := ⟨90183, by norm_num⟩, p := 1163131, hp := Block90112.hp1163131, r := 1108235, t := 963966, hrt := by decide, hc1 := Block90112.hc11163131, hpExp := Block90112.hpExp1163131, ht := by decide },
  { original := ⟨90184, by norm_num⟩, p := 1163137, hp := Block90112.hp1163137, r := 158744, t := 231282, hrt := by decide, hc1 := Block90112.hc11163137, hpExp := Block90112.hpExp1163137, ht := by decide },
  { original := ⟨90185, by norm_num⟩, p := 1163143, hp := Block90112.hp1163143, r := 126056, t := 445218, hrt := by decide, hc1 := Block90112.hc11163143, hpExp := Block90112.hpExp1163143, ht := by decide },
  { original := ⟨90186, by norm_num⟩, p := 1163143, hp := Block90112.hp1163143, r := 540645, t := 147517, hrt := by decide, hc1 := Block90112.hc11163143, hpExp := Block90112.hpExp1163143, ht := by decide },
  { original := ⟨90187, by norm_num⟩, p := 1163143, hp := Block90112.hp1163143, r := 609497, t := 570408, hrt := by decide, hc1 := Block90112.hc11163143, hpExp := Block90112.hpExp1163143, ht := by decide },
  { original := ⟨90188, by norm_num⟩, p := 1163147, hp := Block90112.hp1163147, r := 1157166, t := 555961, hrt := by decide, hc1 := Block90112.hc11163147, hpExp := Block90112.hpExp1163147, ht := by decide },
  { original := ⟨90189, by norm_num⟩, p := 1163159, hp := Block90112.hp1163159, r := 936043, t := 614691, hrt := by decide, hc1 := Block90112.hc11163159, hpExp := Block90112.hpExp1163159, ht := by decide },
  { original := ⟨90190, by norm_num⟩, p := 1163177, hp := Block90112.hp1163177, r := 401528, t := 723452, hrt := by decide, hc1 := Block90112.hc11163177, hpExp := Block90112.hpExp1163177, ht := by decide },
  { original := ⟨90191, by norm_num⟩, p := 1163177, hp := Block90112.hp1163177, r := 707026, t := 981077, hrt := by decide, hc1 := Block90112.hc11163177, hpExp := Block90112.hpExp1163177, ht := by decide },
  { original := ⟨90192, by norm_num⟩, p := 1163177, hp := Block90112.hp1163177, r := 764338, t := 621825, hrt := by decide, hc1 := Block90112.hc11163177, hpExp := Block90112.hpExp1163177, ht := by decide },
  { original := ⟨90193, by norm_num⟩, p := 1163189, hp := Block90112.hp1163189, r := 958192, t := 192127, hrt := by decide, hc1 := Block90112.hc11163189, hpExp := Block90112.hpExp1163189, ht := by decide },
  { original := ⟨90194, by norm_num⟩, p := 1163207, hp := Block90112.hp1163207, r := 982049, t := 420418, hrt := by decide, hc1 := Block90112.hc11163207, hpExp := Block90112.hpExp1163207, ht := by decide },
  { original := ⟨90195, by norm_num⟩, p := 1163231, hp := Block90112.hp1163231, r := 333275, t := 424079, hrt := by decide, hc1 := Block90112.hc11163231, hpExp := Block90112.hpExp1163231, ht := by decide },
  { original := ⟨90196, by norm_num⟩, p := 1163257, hp := Block90112.hp1163257, r := 270599, t := 575442, hrt := by decide, hc1 := Block90112.hc11163257, hpExp := Block90112.hpExp1163257, ht := by decide },
  { original := ⟨90197, by norm_num⟩, p := 1163273, hp := Block90112.hp1163273, r := 503704, t := 1060406, hrt := by decide, hc1 := Block90112.hc11163273, hpExp := Block90112.hpExp1163273, ht := by decide },
  { original := ⟨90198, by norm_num⟩, p := 1163311, hp := Block90112.hp1163311, r := 380497, t := 819166, hrt := by decide, hc1 := Block90112.hc11163311, hpExp := Block90112.hpExp1163311, ht := by decide },
  { original := ⟨90199, by norm_num⟩, p := 1163311, hp := Block90112.hp1163311, r := 389169, t := 278098, hrt := by decide, hc1 := Block90112.hc11163311, hpExp := Block90112.hpExp1163311, ht := by decide },
  { original := ⟨90200, by norm_num⟩, p := 1163311, hp := Block90112.hp1163311, r := 592202, t := 66047, hrt := by decide, hc1 := Block90112.hc11163311, hpExp := Block90112.hpExp1163311, ht := by decide },
  { original := ⟨90201, by norm_num⟩, p := 1163329, hp := Block90112.hp1163329, r := 243666, t := 327863, hrt := by decide, hc1 := Block90112.hc11163329, hpExp := Block90112.hpExp1163329, ht := by decide },
  { original := ⟨90202, by norm_num⟩, p := 1163353, hp := Block90112.hp1163353, r := 929643, t := 35783, hrt := by decide, hc1 := Block90112.hc11163353, hpExp := Block90112.hpExp1163353, ht := by decide },
  { original := ⟨90203, by norm_num⟩, p := 1163417, hp := Block90112.hp1163417, r := 214780, t := 438051, hrt := by decide, hc1 := Block90112.hc11163417, hpExp := Block90112.hpExp1163417, ht := by decide },
  { original := ⟨90204, by norm_num⟩, p := 1163423, hp := Block90112.hp1163423, r := 162375, t := 76754, hrt := by decide, hc1 := Block90112.hc11163423, hpExp := Block90112.hpExp1163423, ht := by decide },
  { original := ⟨90205, by norm_num⟩, p := 1163423, hp := Block90112.hp1163423, r := 627856, t := 67192, hrt := by decide, hc1 := Block90112.hc11163423, hpExp := Block90112.hpExp1163423, ht := by decide },
  { original := ⟨90206, by norm_num⟩, p := 1163423, hp := Block90112.hp1163423, r := 923699, t := 1019477, hrt := by decide, hc1 := Block90112.hc11163423, hpExp := Block90112.hpExp1163423, ht := by decide },
  { original := ⟨90207, by norm_num⟩, p := 1163431, hp := Block90112.hp1163431, r := 375871, t := 857714, hrt := by decide, hc1 := Block90112.hc11163431, hpExp := Block90112.hpExp1163431, ht := by decide },
  { original := ⟨90208, by norm_num⟩, p := 1163441, hp := Block90112.hp1163441, r := 199563, t := 502560, hrt := by decide, hc1 := Block90112.hc11163441, hpExp := Block90112.hpExp1163441, ht := by decide },
  { original := ⟨90209, by norm_num⟩, p := 1163441, hp := Block90112.hp1163441, r := 755003, t := 381164, hrt := by decide, hc1 := Block90112.hc11163441, hpExp := Block90112.hpExp1163441, ht := by decide },
  { original := ⟨90210, by norm_num⟩, p := 1163441, hp := Block90112.hp1163441, r := 1010623, t := 279717, hrt := by decide, hc1 := Block90112.hc11163441, hpExp := Block90112.hpExp1163441, ht := by decide },
  { original := ⟨90211, by norm_num⟩, p := 1163467, hp := Block90112.hp1163467, r := 433284, t := 523381, hrt := by decide, hc1 := Block90112.hc11163467, hpExp := Block90112.hpExp1163467, ht := by decide },
  { original := ⟨90212, by norm_num⟩, p := 1163467, hp := Block90112.hp1163467, r := 462405, t := 641821, hrt := by decide, hc1 := Block90112.hc11163467, hpExp := Block90112.hpExp1163467, ht := by decide },
  { original := ⟨90213, by norm_num⟩, p := 1163467, hp := Block90112.hp1163467, r := 649441, t := 1161732, hrt := by decide, hc1 := Block90112.hc11163467, hpExp := Block90112.hpExp1163467, ht := by decide },
  { original := ⟨90214, by norm_num⟩, p := 1163479, hp := Block90112.hp1163479, r := 1015576, t := 25005, hrt := by decide, hc1 := Block90112.hc11163479, hpExp := Block90112.hpExp1163479, ht := by decide },
  { original := ⟨90215, by norm_num⟩, p := 1163507, hp := Block90112.hp1163507, r := 43495, t := 697367, hrt := by decide, hc1 := Block90112.hc11163507, hpExp := Block90112.hpExp1163507, ht := by decide },
  { original := ⟨90216, by norm_num⟩, p := 1163521, hp := Block90112.hp1163521, r := 975573, t := 6870, hrt := by decide, hc1 := Block90112.hc11163521, hpExp := Block90112.hpExp1163521, ht := by decide },
  { original := ⟨90217, by norm_num⟩, p := 1163543, hp := Block90112.hp1163543, r := 391311, t := 514378, hrt := by decide, hc1 := Block90112.hc11163543, hpExp := Block90112.hpExp1163543, ht := by decide },
  { original := ⟨90218, by norm_num⟩, p := 1163543, hp := Block90112.hp1163543, r := 998332, t := 576668, hrt := by decide, hc1 := Block90112.hc11163543, hpExp := Block90112.hpExp1163543, ht := by decide },
  { original := ⟨90219, by norm_num⟩, p := 1163543, hp := Block90112.hp1163543, r := 1116960, t := 72497, hrt := by decide, hc1 := Block90112.hc11163543, hpExp := Block90112.hpExp1163543, ht := by decide },
  { original := ⟨90220, by norm_num⟩, p := 1163557, hp := Block90112.hp1163557, r := 745627, t := 797710, hrt := by decide, hc1 := Block90112.hc11163557, hpExp := Block90112.hpExp1163557, ht := by decide },
  { original := ⟨90221, by norm_num⟩, p := 1163581, hp := Block90112.hp1163581, r := 559777, t := 270121, hrt := by decide, hc1 := Block90112.hc11163581, hpExp := Block90112.hpExp1163581, ht := by decide },
  { original := ⟨90222, by norm_num⟩, p := 1163587, hp := Block90112.hp1163587, r := 52094, t := 662475, hrt := by decide, hc1 := Block90112.hc11163587, hpExp := Block90112.hpExp1163587, ht := by decide },
  { original := ⟨90223, by norm_num⟩, p := 1163627, hp := Block90112.hp1163627, r := 905018, t := 781167, hrt := by decide, hc1 := Block90112.hc11163627, hpExp := Block90112.hpExp1163627, ht := by decide },
  { original := ⟨90224, by norm_num⟩, p := 1163629, hp := Block90112.hp1163629, r := 436336, t := 813113, hrt := by decide, hc1 := Block90112.hc11163629, hpExp := Block90112.hpExp1163629, ht := by decide },
  { original := ⟨90225, by norm_num⟩, p := 1163689, hp := Block90112.hp1163689, r := 277654, t := 838227, hrt := by decide, hc1 := Block90112.hc11163689, hpExp := Block90112.hpExp1163689, ht := by decide },
  { original := ⟨90226, by norm_num⟩, p := 1163713, hp := Block90112.hp1163713, r := 204449, t := 769123, hrt := by decide, hc1 := Block90112.hc11163713, hpExp := Block90112.hpExp1163713, ht := by decide },
  { original := ⟨90227, by norm_num⟩, p := 1163717, hp := Block90112.hp1163717, r := 669241, t := 340942, hrt := by decide, hc1 := Block90112.hc11163717, hpExp := Block90112.hpExp1163717, ht := by decide },
  { original := ⟨90228, by norm_num⟩, p := 1163719, hp := Block90112.hp1163719, r := 466741, t := 398708, hrt := by decide, hc1 := Block90112.hc11163719, hpExp := Block90112.hpExp1163719, ht := by decide },
  { original := ⟨90229, by norm_num⟩, p := 1163737, hp := Block90112.hp1163737, r := 734917, t := 264775, hrt := by decide, hc1 := Block90112.hc11163737, hpExp := Block90112.hpExp1163737, ht := by decide },
  { original := ⟨90230, by norm_num⟩, p := 1163753, hp := Block90112.hp1163753, r := 610259, t := 1061355, hrt := by decide, hc1 := Block90112.hc11163753, hpExp := Block90112.hpExp1163753, ht := by decide },
  { original := ⟨90231, by norm_num⟩, p := 1163753, hp := Block90112.hp1163753, r := 793165, t := 407063, hrt := by decide, hc1 := Block90112.hc11163753, hpExp := Block90112.hpExp1163753, ht := by decide },
  { original := ⟨90232, by norm_num⟩, p := 1163753, hp := Block90112.hp1163753, r := 815899, t := 859088, hrt := by decide, hc1 := Block90112.hc11163753, hpExp := Block90112.hpExp1163753, ht := by decide },
  { original := ⟨90233, by norm_num⟩, p := 1163759, hp := Block90112.hp1163759, r := 502275, t := 758264, hrt := by decide, hc1 := Block90112.hc11163759, hpExp := Block90112.hpExp1163759, ht := by decide },
  { original := ⟨90234, by norm_num⟩, p := 1163783, hp := Block90112.hp1163783, r := 972447, t := 799868, hrt := by decide, hc1 := Block90112.hc11163783, hpExp := Block90112.hpExp1163783, ht := by decide },
  { original := ⟨90235, by norm_num⟩, p := 1163783, hp := Block90112.hp1163783, r := 995360, t := 707214, hrt := by decide, hc1 := Block90112.hc11163783, hpExp := Block90112.hpExp1163783, ht := by decide },
  { original := ⟨90236, by norm_num⟩, p := 1163783, hp := Block90112.hp1163783, r := 1126365, t := 820484, hrt := by decide, hc1 := Block90112.hc11163783, hpExp := Block90112.hpExp1163783, ht := by decide },
  { original := ⟨90237, by norm_num⟩, p := 1163831, hp := Block90112.hp1163831, r := 763104, t := 957121, hrt := by decide, hc1 := Block90112.hc11163831, hpExp := Block90112.hpExp1163831, ht := by decide },
  { original := ⟨90238, by norm_num⟩, p := 1163843, hp := Block90112.hp1163843, r := 147014, t := 374372, hrt := by decide, hc1 := Block90112.hc11163843, hpExp := Block90112.hpExp1163843, ht := by decide },
  { original := ⟨90239, by norm_num⟩, p := 1163849, hp := Block90112.hp1163849, r := 243491, t := 620391, hrt := by decide, hc1 := Block90112.hc11163849, hpExp := Block90112.hpExp1163849, ht := by decide },
  { original := ⟨90240, by norm_num⟩, p := 1163891, hp := Block90112.hp1163891, r := 1044038, t := 739801, hrt := by decide, hc1 := Block90112.hc11163891, hpExp := Block90112.hpExp1163891, ht := by decide },
  { original := ⟨90241, by norm_num⟩, p := 1163891, hp := Block90112.hp1163891, r := 1075752, t := 118380, hrt := by decide, hc1 := Block90112.hc11163891, hpExp := Block90112.hpExp1163891, ht := by decide },
  { original := ⟨90242, by norm_num⟩, p := 1163891, hp := Block90112.hp1163891, r := 1079838, t := 305710, hrt := by decide, hc1 := Block90112.hc11163891, hpExp := Block90112.hpExp1163891, ht := by decide },
  { original := ⟨90243, by norm_num⟩, p := 1163923, hp := Block90112.hp1163923, r := 1089952, t := 490585, hrt := by decide, hc1 := Block90112.hc11163923, hpExp := Block90112.hpExp1163923, ht := by decide },
  { original := ⟨90244, by norm_num⟩, p := 1163947, hp := Block90112.hp1163947, r := 885170, t := 31231, hrt := by decide, hc1 := Block90112.hc11163947, hpExp := Block90112.hpExp1163947, ht := by decide },
  { original := ⟨90245, by norm_num⟩, p := 1163969, hp := Block90112.hp1163969, r := 1008653, t := 629269, hrt := by decide, hc1 := Block90112.hc11163969, hpExp := Block90112.hpExp1163969, ht := by decide },
  { original := ⟨90246, by norm_num⟩, p := 1163971, hp := Block90112.hp1163971, r := 878982, t := 288479, hrt := by decide, hc1 := Block90112.hc11163971, hpExp := Block90112.hpExp1163971, ht := by decide },
  { original := ⟨90247, by norm_num⟩, p := 1163993, hp := Block90112.hp1163993, r := 341847, t := 333569, hrt := by decide, hc1 := Block90112.hc11163993, hpExp := Block90112.hpExp1163993, ht := by decide },
  { original := ⟨90248, by norm_num⟩, p := 1164001, hp := Block90112.hp1164001, r := 616303, t := 518527, hrt := by decide, hc1 := Block90112.hc11164001, hpExp := Block90112.hpExp1164001, ht := by decide },
  { original := ⟨90249, by norm_num⟩, p := 1164029, hp := Block90112.hp1164029, r := 529839, t := 496271, hrt := by decide, hc1 := Block90112.hc11164029, hpExp := Block90112.hpExp1164029, ht := by decide },
  { original := ⟨90250, by norm_num⟩, p := 1164043, hp := Block90112.hp1164043, r := 465344, t := 115044, hrt := by decide, hc1 := Block90112.hc11164043, hpExp := Block90112.hpExp1164043, ht := by decide },
  { original := ⟨90251, by norm_num⟩, p := 1164067, hp := Block90112.hp1164067, r := 871636, t := 832990, hrt := by decide, hc1 := Block90112.hc11164067, hpExp := Block90112.hpExp1164067, ht := by decide },
  { original := ⟨90252, by norm_num⟩, p := 1164077, hp := Block90112.hp1164077, r := 419217, t := 908682, hrt := by decide, hc1 := Block90112.hc11164077, hpExp := Block90112.hpExp1164077, ht := by decide },
  { original := ⟨90253, by norm_num⟩, p := 1164091, hp := Block90112.hp1164091, r := 1052600, t := 1022602, hrt := by decide, hc1 := Block90112.hc11164091, hpExp := Block90112.hpExp1164091, ht := by decide },
  { original := ⟨90254, by norm_num⟩, p := 1164101, hp := Block90112.hp1164101, r := 629670, t := 714434, hrt := by decide, hc1 := Block90112.hc11164101, hpExp := Block90112.hpExp1164101, ht := by decide },
  { original := ⟨90255, by norm_num⟩, p := 1164181, hp := Block90112.hp1164181, r := 819851, t := 891650, hrt := by decide, hc1 := Block90112.hc11164181, hpExp := Block90112.hpExp1164181, ht := by decide },
  { original := ⟨90256, by norm_num⟩, p := 1164181, hp := Block90112.hp1164181, r := 988974, t := 549146, hrt := by decide, hc1 := Block90112.hc11164181, hpExp := Block90112.hpExp1164181, ht := by decide },
  { original := ⟨90257, by norm_num⟩, p := 1164181, hp := Block90112.hp1164181, r := 1047332, t := 887566, hrt := by decide, hc1 := Block90112.hc11164181, hpExp := Block90112.hpExp1164181, ht := by decide },
  { original := ⟨90258, by norm_num⟩, p := 1164199, hp := Block90112.hp1164199, r := 797905, t := 239376, hrt := by decide, hc1 := Block90112.hc11164199, hpExp := Block90112.hpExp1164199, ht := by decide },
  { original := ⟨90259, by norm_num⟩, p := 1164253, hp := Block90112.hp1164253, r := 456339, t := 475695, hrt := by decide, hc1 := Block90112.hc11164253, hpExp := Block90112.hpExp1164253, ht := by decide },
  { original := ⟨90260, by norm_num⟩, p := 1164343, hp := Block90112.hp1164343, r := 174144, t := 483787, hrt := by decide, hc1 := Block90112.hc11164343, hpExp := Block90112.hpExp1164343, ht := by decide },
  { original := ⟨90261, by norm_num⟩, p := 1164343, hp := Block90112.hp1164343, r := 390915, t := 553597, hrt := by decide, hc1 := Block90112.hc11164343, hpExp := Block90112.hpExp1164343, ht := by decide },
  { original := ⟨90262, by norm_num⟩, p := 1164343, hp := Block90112.hp1164343, r := 988629, t := 126959, hrt := by decide, hc1 := Block90112.hc11164343, hpExp := Block90112.hpExp1164343, ht := by decide },
  { original := ⟨90263, by norm_num⟩, p := 1164409, hp := Block90112.hp1164409, r := 283791, t := 171462, hrt := by decide, hc1 := Block90112.hc11164409, hpExp := Block90112.hpExp1164409, ht := by decide },
  { original := ⟨90264, by norm_num⟩, p := 1164419, hp := Block90112.hp1164419, r := 63002, t := 1985, hrt := by decide, hc1 := Block90112.hc11164419, hpExp := Block90112.hpExp1164419, ht := by decide },
  { original := ⟨90265, by norm_num⟩, p := 1164419, hp := Block90112.hp1164419, r := 319438, t := 1077746, hrt := by decide, hc1 := Block90112.hc11164419, hpExp := Block90112.hpExp1164419, ht := by decide },
  { original := ⟨90266, by norm_num⟩, p := 1164419, hp := Block90112.hp1164419, r := 996615, t := 84688, hrt := by decide, hc1 := Block90112.hc11164419, hpExp := Block90112.hpExp1164419, ht := by decide },
  { original := ⟨90267, by norm_num⟩, p := 1164431, hp := Block90112.hp1164431, r := 1100491, t := 674879, hrt := by decide, hc1 := Block90112.hc11164431, hpExp := Block90112.hpExp1164431, ht := by decide },
  { original := ⟨90268, by norm_num⟩, p := 1164433, hp := Block90112.hp1164433, r := 24242, t := 849668, hrt := by decide, hc1 := Block90112.hc11164433, hpExp := Block90112.hpExp1164433, ht := by decide },
  { original := ⟨90269, by norm_num⟩, p := 1164461, hp := Block90112.hp1164461, r := 495825, t := 137, hrt := by decide, hc1 := Block90112.hc11164461, hpExp := Block90112.hpExp1164461, ht := by decide },
  { original := ⟨90270, by norm_num⟩, p := 1164479, hp := Block90112.hp1164479, r := 754214, t := 240680, hrt := by decide, hc1 := Block90112.hc11164479, hpExp := Block90112.hpExp1164479, ht := by decide },
  { original := ⟨90271, by norm_num⟩, p := 1164503, hp := Block90112.hp1164503, r := 350295, t := 793902, hrt := by decide, hc1 := Block90112.hc11164503, hpExp := Block90112.hpExp1164503, ht := by decide },
  { original := ⟨90272, by norm_num⟩, p := 1164521, hp := Block90112.hp1164521, r := 187572, t := 104289, hrt := by decide, hc1 := Block90112.hc11164521, hpExp := Block90112.hpExp1164521, ht := by decide },
  { original := ⟨90273, by norm_num⟩, p := 1164533, hp := Block90112.hp1164533, r := 212136, t := 756917, hrt := by decide, hc1 := Block90112.hc11164533, hpExp := Block90112.hpExp1164533, ht := by decide },
  { original := ⟨90274, by norm_num⟩, p := 1164571, hp := Block90112.hp1164571, r := 640236, t := 558622, hrt := by decide, hc1 := Block90112.hc11164571, hpExp := Block90112.hpExp1164571, ht := by decide },
  { original := ⟨90275, by norm_num⟩, p := 1164571, hp := Block90112.hp1164571, r := 774031, t := 559438, hrt := by decide, hc1 := Block90112.hc11164571, hpExp := Block90112.hpExp1164571, ht := by decide },
  { original := ⟨90276, by norm_num⟩, p := 1164571, hp := Block90112.hp1164571, r := 965194, t := 46511, hrt := by decide, hc1 := Block90112.hc11164571, hpExp := Block90112.hpExp1164571, ht := by decide },
  { original := ⟨90277, by norm_num⟩, p := 1164587, hp := Block90112.hp1164587, r := 145111, t := 980100, hrt := by decide, hc1 := Block90112.hc11164587, hpExp := Block90112.hpExp1164587, ht := by decide },
  { original := ⟨90278, by norm_num⟩, p := 1164587, hp := Block90112.hp1164587, r := 285486, t := 749905, hrt := by decide, hc1 := Block90112.hc11164587, hpExp := Block90112.hpExp1164587, ht := by decide },
  { original := ⟨90279, by norm_num⟩, p := 1164587, hp := Block90112.hp1164587, r := 662463, t := 599169, hrt := by decide, hc1 := Block90112.hc11164587, hpExp := Block90112.hpExp1164587, ht := by decide },
  { original := ⟨90280, by norm_num⟩, p := 1164589, hp := Block90112.hp1164589, r := 137502, t := 1161807, hrt := by decide, hc1 := Block90112.hc11164589, hpExp := Block90112.hpExp1164589, ht := by decide },
  { original := ⟨90281, by norm_num⟩, p := 1164593, hp := Block90112.hp1164593, r := 137134, t := 611404, hrt := by decide, hc1 := Block90112.hc11164593, hpExp := Block90112.hpExp1164593, ht := by decide },
  { original := ⟨90282, by norm_num⟩, p := 1164607, hp := Block90112.hp1164607, r := 324978, t := 574004, hrt := by decide, hc1 := Block90112.hc11164607, hpExp := Block90112.hpExp1164607, ht := by decide },
  { original := ⟨90283, by norm_num⟩, p := 1164607, hp := Block90112.hp1164607, r := 375611, t := 960, hrt := by decide, hc1 := Block90112.hc11164607, hpExp := Block90112.hpExp1164607, ht := by decide },
  { original := ⟨90284, by norm_num⟩, p := 1164607, hp := Block90112.hp1164607, r := 645379, t := 589643, hrt := by decide, hc1 := Block90112.hc11164607, hpExp := Block90112.hpExp1164607, ht := by decide },
  { original := ⟨90285, by norm_num⟩, p := 1164623, hp := Block90112.hp1164623, r := 949894, t := 929970, hrt := by decide, hc1 := Block90112.hc11164623, hpExp := Block90112.hpExp1164623, ht := by decide },
  { original := ⟨90286, by norm_num⟩, p := 1164641, hp := Block90112.hp1164641, r := 987897, t := 166921, hrt := by decide, hc1 := Block90112.hc11164641, hpExp := Block90112.hpExp1164641, ht := by decide },
  { original := ⟨90287, by norm_num⟩, p := 1164659, hp := Block90112.hp1164659, r := 1147913, t := 268234, hrt := by decide, hc1 := Block90112.hc11164659, hpExp := Block90112.hpExp1164659, ht := by decide },
  { original := ⟨90288, by norm_num⟩, p := 1164671, hp := Block90112.hp1164671, r := 927106, t := 710055, hrt := by decide, hc1 := Block90112.hc11164671, hpExp := Block90112.hpExp1164671, ht := by decide },
  { original := ⟨90289, by norm_num⟩, p := 1164689, hp := Block90112.hp1164689, r := 521220, t := 405294, hrt := by decide, hc1 := Block90112.hc11164689, hpExp := Block90112.hpExp1164689, ht := by decide },
  { original := ⟨90290, by norm_num⟩, p := 1164689, hp := Block90112.hp1164689, r := 935417, t := 707936, hrt := by decide, hc1 := Block90112.hc11164689, hpExp := Block90112.hpExp1164689, ht := by decide },
  { original := ⟨90291, by norm_num⟩, p := 1164689, hp := Block90112.hp1164689, r := 1083453, t := 51459, hrt := by decide, hc1 := Block90112.hc11164689, hpExp := Block90112.hpExp1164689, ht := by decide },
  { original := ⟨90292, by norm_num⟩, p := 1164731, hp := Block90112.hp1164731, r := 435708, t := 543116, hrt := by decide, hc1 := Block90112.hc11164731, hpExp := Block90112.hpExp1164731, ht := by decide },
  { original := ⟨90293, by norm_num⟩, p := 1164791, hp := Block90112.hp1164791, r := 433786, t := 470620, hrt := by decide, hc1 := Block90112.hc11164791, hpExp := Block90112.hpExp1164791, ht := by decide },
  { original := ⟨90294, by norm_num⟩, p := 1164799, hp := Block90112.hp1164799, r := 1124062, t := 330392, hrt := by decide, hc1 := Block90112.hc11164799, hpExp := Block90112.hpExp1164799, ht := by decide },
  { original := ⟨90295, by norm_num⟩, p := 1164803, hp := Block90112.hp1164803, r := 321377, t := 727508, hrt := by decide, hc1 := Block90112.hc11164803, hpExp := Block90112.hpExp1164803, ht := by decide },
  { original := ⟨90296, by norm_num⟩, p := 1164817, hp := Block90112.hp1164817, r := 497427, t := 1087142, hrt := by decide, hc1 := Block90112.hc11164817, hpExp := Block90112.hpExp1164817, ht := by decide },
  { original := ⟨90297, by norm_num⟩, p := 1164829, hp := Block90112.hp1164829, r := 444286, t := 548361, hrt := by decide, hc1 := Block90112.hc11164829, hpExp := Block90112.hpExp1164829, ht := by decide },
  { original := ⟨90298, by norm_num⟩, p := 1164853, hp := Block90112.hp1164853, r := 526391, t := 133306, hrt := by decide, hc1 := Block90112.hc11164853, hpExp := Block90112.hpExp1164853, ht := by decide },
  { original := ⟨90299, by norm_num⟩, p := 1164859, hp := Block90112.hp1164859, r := 601149, t := 793343, hrt := by decide, hc1 := Block90112.hc11164859, hpExp := Block90112.hpExp1164859, ht := by decide },
  { original := ⟨90300, by norm_num⟩, p := 1164869, hp := Block90112.hp1164869, r := 215915, t := 94798, hrt := by decide, hc1 := Block90112.hc11164869, hpExp := Block90112.hpExp1164869, ht := by decide },
  { original := ⟨90301, by norm_num⟩, p := 1164899, hp := Block90112.hp1164899, r := 906, t := 575222, hrt := by decide, hc1 := Block90112.hc11164899, hpExp := Block90112.hpExp1164899, ht := by decide },
  { original := ⟨90302, by norm_num⟩, p := 1164899, hp := Block90112.hp1164899, r := 4888, t := 470391, hrt := by decide, hc1 := Block90112.hc11164899, hpExp := Block90112.hpExp1164899, ht := by decide },
  { original := ⟨90303, by norm_num⟩, p := 1164899, hp := Block90112.hp1164899, r := 823023, t := 119286, hrt := by decide, hc1 := Block90112.hc11164899, hpExp := Block90112.hpExp1164899, ht := by decide },
  { original := ⟨90304, by norm_num⟩, p := 1164937, hp := Block90112.hp1164937, r := 481578, t := 915226, hrt := by decide, hc1 := Block90112.hc11164937, hpExp := Block90112.hpExp1164937, ht := by decide },
  { original := ⟨90305, by norm_num⟩, p := 1164937, hp := Block90112.hp1164937, r := 1109222, t := 185551, hrt := by decide, hc1 := Block90112.hc11164937, hpExp := Block90112.hpExp1164937, ht := by decide },
  { original := ⟨90306, by norm_num⟩, p := 1164937, hp := Block90112.hp1164937, r := 1135582, t := 64160, hrt := by decide, hc1 := Block90112.hc11164937, hpExp := Block90112.hpExp1164937, ht := by decide },
  { original := ⟨90307, by norm_num⟩, p := 1164967, hp := Block90112.hp1164967, r := 1049616, t := 1104237, hrt := by decide, hc1 := Block90112.hc11164967, hpExp := Block90112.hpExp1164967, ht := by decide },
  { original := ⟨90308, by norm_num⟩, p := 1164979, hp := Block90112.hp1164979, r := 613044, t := 483328, hrt := by decide, hc1 := Block90112.hc11164979, hpExp := Block90112.hpExp1164979, ht := by decide },
  { original := ⟨90309, by norm_num⟩, p := 1164997, hp := Block90112.hp1164997, r := 995493, t := 356848, hrt := by decide, hc1 := Block90112.hc11164997, hpExp := Block90112.hpExp1164997, ht := by decide },
  { original := ⟨90310, by norm_num⟩, p := 1165001, hp := Block90112.hp1165001, r := 750919, t := 27809, hrt := by decide, hc1 := Block90112.hc11165001, hpExp := Block90112.hpExp1165001, ht := by decide },
  { original := ⟨90311, by norm_num⟩, p := 1165037, hp := Block90112.hp1165037, r := 738925, t := 129542, hrt := by decide, hc1 := Block90112.hc11165037, hpExp := Block90112.hpExp1165037, ht := by decide },
  { original := ⟨90312, by norm_num⟩, p := 1165057, hp := Block90112.hp1165057, r := 565967, t := 542402, hrt := by decide, hc1 := Block90112.hc11165057, hpExp := Block90112.hpExp1165057, ht := by decide },
  { original := ⟨90313, by norm_num⟩, p := 1165069, hp := Block90112.hp1165069, r := 364294, t := 442911, hrt := by decide, hc1 := Block90112.hc11165069, hpExp := Block90112.hpExp1165069, ht := by decide },
  { original := ⟨90314, by norm_num⟩, p := 1165069, hp := Block90112.hp1165069, r := 550208, t := 1021663, hrt := by decide, hc1 := Block90112.hc11165069, hpExp := Block90112.hpExp1165069, ht := by decide },
  { original := ⟨90315, by norm_num⟩, p := 1165069, hp := Block90112.hp1165069, r := 756654, t := 865564, hrt := by decide, hc1 := Block90112.hc11165069, hpExp := Block90112.hpExp1165069, ht := by decide },
  { original := ⟨90316, by norm_num⟩, p := 1165079, hp := Block90112.hp1165079, r := 33337, t := 1143921, hrt := by decide, hc1 := Block90112.hc11165079, hpExp := Block90112.hpExp1165079, ht := by decide },
  { original := ⟨90317, by norm_num⟩, p := 1165079, hp := Block90112.hp1165079, r := 304240, t := 852927, hrt := by decide, hc1 := Block90112.hc11165079, hpExp := Block90112.hpExp1165079, ht := by decide },
  { original := ⟨90318, by norm_num⟩, p := 1165079, hp := Block90112.hp1165079, r := 825733, t := 333310, hrt := by decide, hc1 := Block90112.hc11165079, hpExp := Block90112.hpExp1165079, ht := by decide },
  { original := ⟨90319, by norm_num⟩, p := 1165103, hp := Block90112.hp1165103, r := 247681, t := 648341, hrt := by decide, hc1 := Block90112.hc11165103, hpExp := Block90112.hpExp1165103, ht := by decide },
  { original := ⟨90320, by norm_num⟩, p := 1165121, hp := Block90112.hp1165121, r := 206078, t := 328051, hrt := by decide, hc1 := Block90112.hc11165121, hpExp := Block90112.hpExp1165121, ht := by decide },
  { original := ⟨90321, by norm_num⟩, p := 1165121, hp := Block90112.hp1165121, r := 607702, t := 995532, hrt := by decide, hc1 := Block90112.hc11165121, hpExp := Block90112.hpExp1165121, ht := by decide },
  { original := ⟨90322, by norm_num⟩, p := 1165121, hp := Block90112.hp1165121, r := 882318, t := 1006659, hrt := by decide, hc1 := Block90112.hc11165121, hpExp := Block90112.hpExp1165121, ht := by decide },
  { original := ⟨90323, by norm_num⟩, p := 1165127, hp := Block90112.hp1165127, r := 688056, t := 298865, hrt := by decide, hc1 := Block90112.hc11165127, hpExp := Block90112.hpExp1165127, ht := by decide },
  { original := ⟨90324, by norm_num⟩, p := 1165139, hp := Block90112.hp1165139, r := 59925, t := 179974, hrt := by decide, hc1 := Block90112.hc11165139, hpExp := Block90112.hpExp1165139, ht := by decide },
  { original := ⟨90325, by norm_num⟩, p := 1165139, hp := Block90112.hp1165139, r := 793695, t := 136657, hrt := by decide, hc1 := Block90112.hc11165139, hpExp := Block90112.hpExp1165139, ht := by decide },
  { original := ⟨90326, by norm_num⟩, p := 1165139, hp := Block90112.hp1165139, r := 925047, t := 848508, hrt := by decide, hc1 := Block90112.hc11165139, hpExp := Block90112.hpExp1165139, ht := by decide },
  { original := ⟨90327, by norm_num⟩, p := 1165147, hp := Block90112.hp1165147, r := 1076890, t := 482118, hrt := by decide, hc1 := Block90112.hc11165147, hpExp := Block90112.hpExp1165147, ht := by decide },
  { original := ⟨90328, by norm_num⟩, p := 1165183, hp := Block90112.hp1165183, r := 138285, t := 597466, hrt := by decide, hc1 := Block90112.hc11165183, hpExp := Block90112.hpExp1165183, ht := by decide },
  { original := ⟨90329, by norm_num⟩, p := 1165183, hp := Block90112.hp1165183, r := 496484, t := 608600, hrt := by decide, hc1 := Block90112.hc11165183, hpExp := Block90112.hpExp1165183, ht := by decide },
  { original := ⟨90330, by norm_num⟩, p := 1165183, hp := Block90112.hp1165183, r := 703463, t := 1124300, hrt := by decide, hc1 := Block90112.hc11165183, hpExp := Block90112.hpExp1165183, ht := by decide },
  { original := ⟨90331, by norm_num⟩, p := 1165189, hp := Block90112.hp1165189, r := 50697, t := 778297, hrt := by decide, hc1 := Block90112.hc11165189, hpExp := Block90112.hpExp1165189, ht := by decide },
  { original := ⟨90332, by norm_num⟩, p := 1165189, hp := Block90112.hp1165189, r := 352069, t := 717877, hrt := by decide, hc1 := Block90112.hc11165189, hpExp := Block90112.hpExp1165189, ht := by decide },
  { original := ⟨90333, by norm_num⟩, p := 1165189, hp := Block90112.hp1165189, r := 684702, t := 834204, hrt := by decide, hc1 := Block90112.hc11165189, hpExp := Block90112.hpExp1165189, ht := by decide },
  { original := ⟨90334, by norm_num⟩, p := 1165193, hp := Block90112.hp1165193, r := 8005, t := 691037, hrt := by decide, hc1 := Block90112.hc11165193, hpExp := Block90112.hpExp1165193, ht := by decide },
  { original := ⟨90335, by norm_num⟩, p := 1165201, hp := Block90112.hp1165201, r := 786302, t := 15815, hrt := by decide, hc1 := Block90112.hc11165201, hpExp := Block90112.hpExp1165201, ht := by decide },
  { original := ⟨90336, by norm_num⟩, p := 1165201, hp := Block90112.hp1165201, r := 806723, t := 662721, hrt := by decide, hc1 := Block90112.hc11165201, hpExp := Block90112.hpExp1165201, ht := by decide },
  { original := ⟨90337, by norm_num⟩, p := 1165201, hp := Block90112.hp1165201, r := 861970, t := 486665, hrt := by decide, hc1 := Block90112.hc11165201, hpExp := Block90112.hpExp1165201, ht := by decide },
  { original := ⟨90338, by norm_num⟩, p := 1165207, hp := Block90112.hp1165207, r := 668203, t := 826440, hrt := by decide, hc1 := Block90112.hc11165207, hpExp := Block90112.hpExp1165207, ht := by decide },
  { original := ⟨90339, by norm_num⟩, p := 1165217, hp := Block90112.hp1165217, r := 264923, t := 972053, hrt := by decide, hc1 := Block90112.hc11165217, hpExp := Block90112.hpExp1165217, ht := by decide },
  { original := ⟨90340, by norm_num⟩, p := 1165217, hp := Block90112.hp1165217, r := 457193, t := 427802, hrt := by decide, hc1 := Block90112.hc11165217, hpExp := Block90112.hpExp1165217, ht := by decide },
  { original := ⟨90341, by norm_num⟩, p := 1165217, hp := Block90112.hp1165217, r := 459993, t := 930579, hrt := by decide, hc1 := Block90112.hc11165217, hpExp := Block90112.hpExp1165217, ht := by decide },
  { original := ⟨90342, by norm_num⟩, p := 1165223, hp := Block90112.hp1165223, r := 977859, t := 406533, hrt := by decide, hc1 := Block90112.hc11165223, hpExp := Block90112.hpExp1165223, ht := by decide },
  { original := ⟨90343, by norm_num⟩, p := 1165273, hp := Block90112.hp1165273, r := 154543, t := 359911, hrt := by decide, hc1 := Block90112.hc11165273, hpExp := Block90112.hpExp1165273, ht := by decide },
  { original := ⟨90344, by norm_num⟩, p := 1165301, hp := Block90112.hp1165301, r := 157211, t := 258083, hrt := by decide, hc1 := Block90112.hc11165301, hpExp := Block90112.hpExp1165301, ht := by decide },
  { original := ⟨90345, by norm_num⟩, p := 1165349, hp := Block90112.hp1165349, r := 451983, t := 613272, hrt := by decide, hc1 := Block90112.hc11165349, hpExp := Block90112.hpExp1165349, ht := by decide },
  { original := ⟨90346, by norm_num⟩, p := 1165357, hp := Block90112.hp1165357, r := 540291, t := 7707, hrt := by decide, hc1 := Block90112.hc11165357, hpExp := Block90112.hpExp1165357, ht := by decide },
  { original := ⟨90347, by norm_num⟩, p := 1165357, hp := Block90112.hp1165357, r := 729106, t := 408882, hrt := by decide, hc1 := Block90112.hc11165357, hpExp := Block90112.hpExp1165357, ht := by decide },
  { original := ⟨90348, by norm_num⟩, p := 1165357, hp := Block90112.hp1165357, r := 983207, t := 748768, hrt := by decide, hc1 := Block90112.hc11165357, hpExp := Block90112.hpExp1165357, ht := by decide },
  { original := ⟨90349, by norm_num⟩, p := 1165363, hp := Block90112.hp1165363, r := 570347, t := 630944, hrt := by decide, hc1 := Block90112.hc11165363, hpExp := Block90112.hpExp1165363, ht := by decide },
  { original := ⟨90350, by norm_num⟩, p := 1165379, hp := Block90112.hp1165379, r := 677867, t := 539154, hrt := by decide, hc1 := Block90112.hc11165379, hpExp := Block90112.hpExp1165379, ht := by decide },
  { original := ⟨90351, by norm_num⟩, p := 1165397, hp := Block90112.hp1165397, r := 759127, t := 579125, hrt := by decide, hc1 := Block90112.hc11165397, hpExp := Block90112.hpExp1165397, ht := by decide },
  { original := ⟨90352, by norm_num⟩, p := 1165399, hp := Block90112.hp1165399, r := 210977, t := 861037, hrt := by decide, hc1 := Block90112.hc11165399, hpExp := Block90112.hpExp1165399, ht := by decide },
  { original := ⟨90353, by norm_num⟩, p := 1165447, hp := Block90112.hp1165447, r := 563293, t := 425233, hrt := by decide, hc1 := Block90112.hc11165447, hpExp := Block90112.hpExp1165447, ht := by decide },
  { original := ⟨90354, by norm_num⟩, p := 1165511, hp := Block90112.hp1165511, r := 902915, t := 1040451, hrt := by decide, hc1 := Block90112.hc11165511, hpExp := Block90112.hpExp1165511, ht := by decide },
  { original := ⟨90355, by norm_num⟩, p := 1165529, hp := Block90112.hp1165529, r := 602588, t := 775950, hrt := by decide, hc1 := Block90112.hc11165529, hpExp := Block90112.hpExp1165529, ht := by decide },
  { original := ⟨90356, by norm_num⟩, p := 1165531, hp := Block90112.hp1165531, r := 618440, t := 236417, hrt := by decide, hc1 := Block90112.hc11165531, hpExp := Block90112.hpExp1165531, ht := by decide },
  { original := ⟨90357, by norm_num⟩, p := 1165579, hp := Block90112.hp1165579, r := 439901, t := 293032, hrt := by decide, hc1 := Block90112.hc11165579, hpExp := Block90112.hpExp1165579, ht := by decide },
  { original := ⟨90358, by norm_num⟩, p := 1165583, hp := Block90112.hp1165583, r := 135818, t := 342064, hrt := by decide, hc1 := Block90112.hc11165583, hpExp := Block90112.hpExp1165583, ht := by decide },
  { original := ⟨90359, by norm_num⟩, p := 1165583, hp := Block90112.hp1165583, r := 388920, t := 628671, hrt := by decide, hc1 := Block90112.hc11165583, hpExp := Block90112.hpExp1165583, ht := by decide },
  { original := ⟨90360, by norm_num⟩, p := 1165583, hp := Block90112.hp1165583, r := 1002239, t := 194848, hrt := by decide, hc1 := Block90112.hc11165583, hpExp := Block90112.hpExp1165583, ht := by decide },
  { original := ⟨90361, by norm_num⟩, p := 1165643, hp := Block90112.hp1165643, r := 425496, t := 206116, hrt := by decide, hc1 := Block90112.hc11165643, hpExp := Block90112.hpExp1165643, ht := by decide },
  { original := ⟨90362, by norm_num⟩, p := 1165667, hp := Block90112.hp1165667, r := 273276, t := 576939, hrt := by decide, hc1 := Block90112.hc11165667, hpExp := Block90112.hpExp1165667, ht := by decide },
  { original := ⟨90363, by norm_num⟩, p := 1165691, hp := Block90112.hp1165691, r := 625335, t := 861287, hrt := by decide, hc1 := Block90112.hc11165691, hpExp := Block90112.hpExp1165691, ht := by decide },
  { original := ⟨90364, by norm_num⟩, p := 1165691, hp := Block90112.hp1165691, r := 831792, t := 39202, hrt := by decide, hc1 := Block90112.hc11165691, hpExp := Block90112.hpExp1165691, ht := by decide },
  { original := ⟨90365, by norm_num⟩, p := 1165691, hp := Block90112.hp1165691, r := 1014395, t := 265202, hrt := by decide, hc1 := Block90112.hc11165691, hpExp := Block90112.hpExp1165691, ht := by decide },
  { original := ⟨90366, by norm_num⟩, p := 1165711, hp := Block90112.hp1165711, r := 33441, t := 257995, hrt := by decide, hc1 := Block90112.hc11165711, hpExp := Block90112.hpExp1165711, ht := by decide },
  { original := ⟨90367, by norm_num⟩, p := 1165721, hp := Block90112.hp1165721, r := 469855, t := 57546, hrt := by decide, hc1 := Block90112.hc11165721, hpExp := Block90112.hpExp1165721, ht := by decide },
  { original := ⟨90368, by norm_num⟩, p := 1165729, hp := Block90112.hp1165729, r := 943517, t := 1152598, hrt := by decide, hc1 := Block90112.hc11165729, hpExp := Block90112.hpExp1165729, ht := by decide },
  { original := ⟨90369, by norm_num⟩, p := 1165751, hp := Block90112.hp1165751, r := 63214, t := 338855, hrt := by decide, hc1 := Block90112.hc11165751, hpExp := Block90112.hpExp1165751, ht := by decide },
  { original := ⟨90370, by norm_num⟩, p := 1165751, hp := Block90112.hp1165751, r := 118270, t := 1132508, hrt := by decide, hc1 := Block90112.hc11165751, hpExp := Block90112.hpExp1165751, ht := by decide },
  { original := ⟨90371, by norm_num⟩, p := 1165751, hp := Block90112.hp1165751, r := 195883, t := 860139, hrt := by decide, hc1 := Block90112.hc11165751, hpExp := Block90112.hpExp1165751, ht := by decide },
  { original := ⟨90372, by norm_num⟩, p := 1165777, hp := Block90112.hp1165777, r := 212104, t := 649783, hrt := by decide, hc1 := Block90112.hc11165777, hpExp := Block90112.hpExp1165777, ht := by decide },
  { original := ⟨90373, by norm_num⟩, p := 1165777, hp := Block90112.hp1165777, r := 738866, t := 133673, hrt := by decide, hc1 := Block90112.hc11165777, hpExp := Block90112.hpExp1165777, ht := by decide },
  { original := ⟨90374, by norm_num⟩, p := 1165777, hp := Block90112.hp1165777, r := 981651, t := 382321, hrt := by decide, hc1 := Block90112.hc11165777, hpExp := Block90112.hpExp1165777, ht := by decide },
  { original := ⟨90375, by norm_num⟩, p := 1165789, hp := Block90112.hp1165789, r := 941134, t := 674563, hrt := by decide, hc1 := Block90112.hc11165789, hpExp := Block90112.hpExp1165789, ht := by decide },
  { original := ⟨90376, by norm_num⟩, p := 1165819, hp := Block90112.hp1165819, r := 115992, t := 457571, hrt := by decide, hc1 := Block90112.hc11165819, hpExp := Block90112.hpExp1165819, ht := by decide },
  { original := ⟨90377, by norm_num⟩, p := 1165831, hp := Block90112.hp1165831, r := 777058, t := 1129923, hrt := by decide, hc1 := Block90112.hc11165831, hpExp := Block90112.hpExp1165831, ht := by decide },
  { original := ⟨90378, by norm_num⟩, p := 1165837, hp := Block90112.hp1165837, r := 82529, t := 762083, hrt := by decide, hc1 := Block90112.hc11165837, hpExp := Block90112.hpExp1165837, ht := by decide },
  { original := ⟨90379, by norm_num⟩, p := 1165837, hp := Block90112.hp1165837, r := 893778, t := 626233, hrt := by decide, hc1 := Block90112.hc11165837, hpExp := Block90112.hpExp1165837, ht := by decide },
  { original := ⟨90380, by norm_num⟩, p := 1165837, hp := Block90112.hp1165837, r := 996358, t := 943358, hrt := by decide, hc1 := Block90112.hc11165837, hpExp := Block90112.hpExp1165837, ht := by decide },
  { original := ⟨90381, by norm_num⟩, p := 1165849, hp := Block90112.hp1165849, r := 626061, t := 1150849, hrt := by decide, hc1 := Block90112.hc11165849, hpExp := Block90112.hpExp1165849, ht := by decide },
  { original := ⟨90382, by norm_num⟩, p := 1165861, hp := Block90112.hp1165861, r := 239135, t := 1298, hrt := by decide, hc1 := Block90112.hc11165861, hpExp := Block90112.hpExp1165861, ht := by decide },
  { original := ⟨90383, by norm_num⟩, p := 1165873, hp := Block90112.hp1165873, r := 199038, t := 478758, hrt := by decide, hc1 := Block90112.hc11165873, hpExp := Block90112.hpExp1165873, ht := by decide },
  { original := ⟨90384, by norm_num⟩, p := 1165873, hp := Block90112.hp1165873, r := 852262, t := 403866, hrt := by decide, hc1 := Block90112.hc11165873, hpExp := Block90112.hpExp1165873, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime90112 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert90112 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert90112_original : CertSeq 90112 cert90112 := by intro i; fin_cases i <;> rfl

theorem cert90112_rawRoot (i : Fin 256) : rawEval (cert90112 i).p (cert90112 i).r = 0 := by
  exact cert_rawRoot (cert90112 i)

@[simp] theorem prime90112_absNorm (i : Fin 256) :
    (prime90112 i).asIdeal.absNorm = (cert90112 i).p := by
  simp [prime90112]

@[simp] theorem prime90112_inertiaDeg (i : Fin 256) :
    (prime90112 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime90112]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert90112_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert90112_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime90112_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime90112_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
