import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block76544
theorem hp973837 : Nat.Prime 973837 := by norm_num
theorem hc1973837 : (K28Cubic.c1 : ZMod 973837) ≠ 0 := by decide
theorem hpExp973837 : ¬ 973837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973853 : Nat.Prime 973853 := by norm_num
theorem hc1973853 : (K28Cubic.c1 : ZMod 973853) ≠ 0 := by decide
theorem hpExp973853 : ¬ 973853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973891 : Nat.Prime 973891 := by norm_num
theorem hc1973891 : (K28Cubic.c1 : ZMod 973891) ≠ 0 := by decide
theorem hpExp973891 : ¬ 973891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp973919 : Nat.Prime 973919 := by norm_num
theorem hc1973919 : (K28Cubic.c1 : ZMod 973919) ≠ 0 := by decide
theorem hpExp973919 : ¬ 973919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 973919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974003 : Nat.Prime 974003 := by norm_num
theorem hc1974003 : (K28Cubic.c1 : ZMod 974003) ≠ 0 := by decide
theorem hpExp974003 : ¬ 974003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974009 : Nat.Prime 974009 := by norm_num
theorem hc1974009 : (K28Cubic.c1 : ZMod 974009) ≠ 0 := by decide
theorem hpExp974009 : ¬ 974009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974033 : Nat.Prime 974033 := by norm_num
theorem hc1974033 : (K28Cubic.c1 : ZMod 974033) ≠ 0 := by decide
theorem hpExp974033 : ¬ 974033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974041 : Nat.Prime 974041 := by norm_num
theorem hc1974041 : (K28Cubic.c1 : ZMod 974041) ≠ 0 := by decide
theorem hpExp974041 : ¬ 974041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974063 : Nat.Prime 974063 := by norm_num
theorem hc1974063 : (K28Cubic.c1 : ZMod 974063) ≠ 0 := by decide
theorem hpExp974063 : ¬ 974063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974089 : Nat.Prime 974089 := by norm_num
theorem hc1974089 : (K28Cubic.c1 : ZMod 974089) ≠ 0 := by decide
theorem hpExp974089 : ¬ 974089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974143 : Nat.Prime 974143 := by norm_num
theorem hc1974143 : (K28Cubic.c1 : ZMod 974143) ≠ 0 := by decide
theorem hpExp974143 : ¬ 974143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974147 : Nat.Prime 974147 := by norm_num
theorem hc1974147 : (K28Cubic.c1 : ZMod 974147) ≠ 0 := by decide
theorem hpExp974147 : ¬ 974147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974159 : Nat.Prime 974159 := by norm_num
theorem hc1974159 : (K28Cubic.c1 : ZMod 974159) ≠ 0 := by decide
theorem hpExp974159 : ¬ 974159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974161 : Nat.Prime 974161 := by norm_num
theorem hc1974161 : (K28Cubic.c1 : ZMod 974161) ≠ 0 := by decide
theorem hpExp974161 : ¬ 974161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974167 : Nat.Prime 974167 := by norm_num
theorem hc1974167 : (K28Cubic.c1 : ZMod 974167) ≠ 0 := by decide
theorem hpExp974167 : ¬ 974167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974177 : Nat.Prime 974177 := by norm_num
theorem hc1974177 : (K28Cubic.c1 : ZMod 974177) ≠ 0 := by decide
theorem hpExp974177 : ¬ 974177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974179 : Nat.Prime 974179 := by norm_num
theorem hc1974179 : (K28Cubic.c1 : ZMod 974179) ≠ 0 := by decide
theorem hpExp974179 : ¬ 974179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974189 : Nat.Prime 974189 := by norm_num
theorem hc1974189 : (K28Cubic.c1 : ZMod 974189) ≠ 0 := by decide
theorem hpExp974189 : ¬ 974189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974213 : Nat.Prime 974213 := by norm_num
theorem hc1974213 : (K28Cubic.c1 : ZMod 974213) ≠ 0 := by decide
theorem hpExp974213 : ¬ 974213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974269 : Nat.Prime 974269 := by norm_num
theorem hc1974269 : (K28Cubic.c1 : ZMod 974269) ≠ 0 := by decide
theorem hpExp974269 : ¬ 974269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974273 : Nat.Prime 974273 := by norm_num
theorem hc1974273 : (K28Cubic.c1 : ZMod 974273) ≠ 0 := by decide
theorem hpExp974273 : ¬ 974273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974293 : Nat.Prime 974293 := by norm_num
theorem hc1974293 : (K28Cubic.c1 : ZMod 974293) ≠ 0 := by decide
theorem hpExp974293 : ¬ 974293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974317 : Nat.Prime 974317 := by norm_num
theorem hc1974317 : (K28Cubic.c1 : ZMod 974317) ≠ 0 := by decide
theorem hpExp974317 : ¬ 974317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974329 : Nat.Prime 974329 := by norm_num
theorem hc1974329 : (K28Cubic.c1 : ZMod 974329) ≠ 0 := by decide
theorem hpExp974329 : ¬ 974329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974383 : Nat.Prime 974383 := by norm_num
theorem hc1974383 : (K28Cubic.c1 : ZMod 974383) ≠ 0 := by decide
theorem hpExp974383 : ¬ 974383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974387 : Nat.Prime 974387 := by norm_num
theorem hc1974387 : (K28Cubic.c1 : ZMod 974387) ≠ 0 := by decide
theorem hpExp974387 : ¬ 974387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974411 : Nat.Prime 974411 := by norm_num
theorem hc1974411 : (K28Cubic.c1 : ZMod 974411) ≠ 0 := by decide
theorem hpExp974411 : ¬ 974411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974417 : Nat.Prime 974417 := by norm_num
theorem hc1974417 : (K28Cubic.c1 : ZMod 974417) ≠ 0 := by decide
theorem hpExp974417 : ¬ 974417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974419 : Nat.Prime 974419 := by norm_num
theorem hc1974419 : (K28Cubic.c1 : ZMod 974419) ≠ 0 := by decide
theorem hpExp974419 : ¬ 974419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974437 : Nat.Prime 974437 := by norm_num
theorem hc1974437 : (K28Cubic.c1 : ZMod 974437) ≠ 0 := by decide
theorem hpExp974437 : ¬ 974437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974473 : Nat.Prime 974473 := by norm_num
theorem hc1974473 : (K28Cubic.c1 : ZMod 974473) ≠ 0 := by decide
theorem hpExp974473 : ¬ 974473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974531 : Nat.Prime 974531 := by norm_num
theorem hc1974531 : (K28Cubic.c1 : ZMod 974531) ≠ 0 := by decide
theorem hpExp974531 : ¬ 974531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974537 : Nat.Prime 974537 := by norm_num
theorem hc1974537 : (K28Cubic.c1 : ZMod 974537) ≠ 0 := by decide
theorem hpExp974537 : ¬ 974537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974539 : Nat.Prime 974539 := by norm_num
theorem hc1974539 : (K28Cubic.c1 : ZMod 974539) ≠ 0 := by decide
theorem hpExp974539 : ¬ 974539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974551 : Nat.Prime 974551 := by norm_num
theorem hc1974551 : (K28Cubic.c1 : ZMod 974551) ≠ 0 := by decide
theorem hpExp974551 : ¬ 974551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974557 : Nat.Prime 974557 := by norm_num
theorem hc1974557 : (K28Cubic.c1 : ZMod 974557) ≠ 0 := by decide
theorem hpExp974557 : ¬ 974557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974563 : Nat.Prime 974563 := by norm_num
theorem hc1974563 : (K28Cubic.c1 : ZMod 974563) ≠ 0 := by decide
theorem hpExp974563 : ¬ 974563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974581 : Nat.Prime 974581 := by norm_num
theorem hc1974581 : (K28Cubic.c1 : ZMod 974581) ≠ 0 := by decide
theorem hpExp974581 : ¬ 974581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974651 : Nat.Prime 974651 := by norm_num
theorem hc1974651 : (K28Cubic.c1 : ZMod 974651) ≠ 0 := by decide
theorem hpExp974651 : ¬ 974651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974653 : Nat.Prime 974653 := by norm_num
theorem hc1974653 : (K28Cubic.c1 : ZMod 974653) ≠ 0 := by decide
theorem hpExp974653 : ¬ 974653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974657 : Nat.Prime 974657 := by norm_num
theorem hc1974657 : (K28Cubic.c1 : ZMod 974657) ≠ 0 := by decide
theorem hpExp974657 : ¬ 974657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974707 : Nat.Prime 974707 := by norm_num
theorem hc1974707 : (K28Cubic.c1 : ZMod 974707) ≠ 0 := by decide
theorem hpExp974707 : ¬ 974707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974711 : Nat.Prime 974711 := by norm_num
theorem hc1974711 : (K28Cubic.c1 : ZMod 974711) ≠ 0 := by decide
theorem hpExp974711 : ¬ 974711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974737 : Nat.Prime 974737 := by norm_num
theorem hc1974737 : (K28Cubic.c1 : ZMod 974737) ≠ 0 := by decide
theorem hpExp974737 : ¬ 974737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974749 : Nat.Prime 974749 := by norm_num
theorem hc1974749 : (K28Cubic.c1 : ZMod 974749) ≠ 0 := by decide
theorem hpExp974749 : ¬ 974749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974761 : Nat.Prime 974761 := by norm_num
theorem hc1974761 : (K28Cubic.c1 : ZMod 974761) ≠ 0 := by decide
theorem hpExp974761 : ¬ 974761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974861 : Nat.Prime 974861 := by norm_num
theorem hc1974861 : (K28Cubic.c1 : ZMod 974861) ≠ 0 := by decide
theorem hpExp974861 : ¬ 974861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974867 : Nat.Prime 974867 := by norm_num
theorem hc1974867 : (K28Cubic.c1 : ZMod 974867) ≠ 0 := by decide
theorem hpExp974867 : ¬ 974867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974879 : Nat.Prime 974879 := by norm_num
theorem hc1974879 : (K28Cubic.c1 : ZMod 974879) ≠ 0 := by decide
theorem hpExp974879 : ¬ 974879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974923 : Nat.Prime 974923 := by norm_num
theorem hc1974923 : (K28Cubic.c1 : ZMod 974923) ≠ 0 := by decide
theorem hpExp974923 : ¬ 974923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974959 : Nat.Prime 974959 := by norm_num
theorem hc1974959 : (K28Cubic.c1 : ZMod 974959) ≠ 0 := by decide
theorem hpExp974959 : ¬ 974959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974971 : Nat.Prime 974971 := by norm_num
theorem hc1974971 : (K28Cubic.c1 : ZMod 974971) ≠ 0 := by decide
theorem hpExp974971 : ¬ 974971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974977 : Nat.Prime 974977 := by norm_num
theorem hc1974977 : (K28Cubic.c1 : ZMod 974977) ≠ 0 := by decide
theorem hpExp974977 : ¬ 974977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974983 : Nat.Prime 974983 := by norm_num
theorem hc1974983 : (K28Cubic.c1 : ZMod 974983) ≠ 0 := by decide
theorem hpExp974983 : ¬ 974983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp974999 : Nat.Prime 974999 := by norm_num
theorem hc1974999 : (K28Cubic.c1 : ZMod 974999) ≠ 0 := by decide
theorem hpExp974999 : ¬ 974999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 974999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975011 : Nat.Prime 975011 := by norm_num
theorem hc1975011 : (K28Cubic.c1 : ZMod 975011) ≠ 0 := by decide
theorem hpExp975011 : ¬ 975011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975053 : Nat.Prime 975053 := by norm_num
theorem hc1975053 : (K28Cubic.c1 : ZMod 975053) ≠ 0 := by decide
theorem hpExp975053 : ¬ 975053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975071 : Nat.Prime 975071 := by norm_num
theorem hc1975071 : (K28Cubic.c1 : ZMod 975071) ≠ 0 := by decide
theorem hpExp975071 : ¬ 975071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975083 : Nat.Prime 975083 := by norm_num
theorem hc1975083 : (K28Cubic.c1 : ZMod 975083) ≠ 0 := by decide
theorem hpExp975083 : ¬ 975083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975151 : Nat.Prime 975151 := by norm_num
theorem hc1975151 : (K28Cubic.c1 : ZMod 975151) ≠ 0 := by decide
theorem hpExp975151 : ¬ 975151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975157 : Nat.Prime 975157 := by norm_num
theorem hc1975157 : (K28Cubic.c1 : ZMod 975157) ≠ 0 := by decide
theorem hpExp975157 : ¬ 975157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975181 : Nat.Prime 975181 := by norm_num
theorem hc1975181 : (K28Cubic.c1 : ZMod 975181) ≠ 0 := by decide
theorem hpExp975181 : ¬ 975181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975187 : Nat.Prime 975187 := by norm_num
theorem hc1975187 : (K28Cubic.c1 : ZMod 975187) ≠ 0 := by decide
theorem hpExp975187 : ¬ 975187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975199 : Nat.Prime 975199 := by norm_num
theorem hc1975199 : (K28Cubic.c1 : ZMod 975199) ≠ 0 := by decide
theorem hpExp975199 : ¬ 975199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975217 : Nat.Prime 975217 := by norm_num
theorem hc1975217 : (K28Cubic.c1 : ZMod 975217) ≠ 0 := by decide
theorem hpExp975217 : ¬ 975217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975257 : Nat.Prime 975257 := by norm_num
theorem hc1975257 : (K28Cubic.c1 : ZMod 975257) ≠ 0 := by decide
theorem hpExp975257 : ¬ 975257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975259 : Nat.Prime 975259 := by norm_num
theorem hc1975259 : (K28Cubic.c1 : ZMod 975259) ≠ 0 := by decide
theorem hpExp975259 : ¬ 975259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975263 : Nat.Prime 975263 := by norm_num
theorem hc1975263 : (K28Cubic.c1 : ZMod 975263) ≠ 0 := by decide
theorem hpExp975263 : ¬ 975263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975277 : Nat.Prime 975277 := by norm_num
theorem hc1975277 : (K28Cubic.c1 : ZMod 975277) ≠ 0 := by decide
theorem hpExp975277 : ¬ 975277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975281 : Nat.Prime 975281 := by norm_num
theorem hc1975281 : (K28Cubic.c1 : ZMod 975281) ≠ 0 := by decide
theorem hpExp975281 : ¬ 975281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975287 : Nat.Prime 975287 := by norm_num
theorem hc1975287 : (K28Cubic.c1 : ZMod 975287) ≠ 0 := by decide
theorem hpExp975287 : ¬ 975287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975323 : Nat.Prime 975323 := by norm_num
theorem hc1975323 : (K28Cubic.c1 : ZMod 975323) ≠ 0 := by decide
theorem hpExp975323 : ¬ 975323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975343 : Nat.Prime 975343 := by norm_num
theorem hc1975343 : (K28Cubic.c1 : ZMod 975343) ≠ 0 := by decide
theorem hpExp975343 : ¬ 975343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975379 : Nat.Prime 975379 := by norm_num
theorem hc1975379 : (K28Cubic.c1 : ZMod 975379) ≠ 0 := by decide
theorem hpExp975379 : ¬ 975379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975421 : Nat.Prime 975421 := by norm_num
theorem hc1975421 : (K28Cubic.c1 : ZMod 975421) ≠ 0 := by decide
theorem hpExp975421 : ¬ 975421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975427 : Nat.Prime 975427 := by norm_num
theorem hc1975427 : (K28Cubic.c1 : ZMod 975427) ≠ 0 := by decide
theorem hpExp975427 : ¬ 975427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975433 : Nat.Prime 975433 := by norm_num
theorem hc1975433 : (K28Cubic.c1 : ZMod 975433) ≠ 0 := by decide
theorem hpExp975433 : ¬ 975433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975439 : Nat.Prime 975439 := by norm_num
theorem hc1975439 : (K28Cubic.c1 : ZMod 975439) ≠ 0 := by decide
theorem hpExp975439 : ¬ 975439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975493 : Nat.Prime 975493 := by norm_num
theorem hc1975493 : (K28Cubic.c1 : ZMod 975493) ≠ 0 := by decide
theorem hpExp975493 : ¬ 975493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975497 : Nat.Prime 975497 := by norm_num
theorem hc1975497 : (K28Cubic.c1 : ZMod 975497) ≠ 0 := by decide
theorem hpExp975497 : ¬ 975497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975509 : Nat.Prime 975509 := by norm_num
theorem hc1975509 : (K28Cubic.c1 : ZMod 975509) ≠ 0 := by decide
theorem hpExp975509 : ¬ 975509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975553 : Nat.Prime 975553 := by norm_num
theorem hc1975553 : (K28Cubic.c1 : ZMod 975553) ≠ 0 := by decide
theorem hpExp975553 : ¬ 975553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975581 : Nat.Prime 975581 := by norm_num
theorem hc1975581 : (K28Cubic.c1 : ZMod 975581) ≠ 0 := by decide
theorem hpExp975581 : ¬ 975581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975599 : Nat.Prime 975599 := by norm_num
theorem hc1975599 : (K28Cubic.c1 : ZMod 975599) ≠ 0 := by decide
theorem hpExp975599 : ¬ 975599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975619 : Nat.Prime 975619 := by norm_num
theorem hc1975619 : (K28Cubic.c1 : ZMod 975619) ≠ 0 := by decide
theorem hpExp975619 : ¬ 975619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975649 : Nat.Prime 975649 := by norm_num
theorem hc1975649 : (K28Cubic.c1 : ZMod 975649) ≠ 0 := by decide
theorem hpExp975649 : ¬ 975649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975671 : Nat.Prime 975671 := by norm_num
theorem hc1975671 : (K28Cubic.c1 : ZMod 975671) ≠ 0 := by decide
theorem hpExp975671 : ¬ 975671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975691 : Nat.Prime 975691 := by norm_num
theorem hc1975691 : (K28Cubic.c1 : ZMod 975691) ≠ 0 := by decide
theorem hpExp975691 : ¬ 975691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975731 : Nat.Prime 975731 := by norm_num
theorem hc1975731 : (K28Cubic.c1 : ZMod 975731) ≠ 0 := by decide
theorem hpExp975731 : ¬ 975731 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975731 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975739 : Nat.Prime 975739 := by norm_num
theorem hc1975739 : (K28Cubic.c1 : ZMod 975739) ≠ 0 := by decide
theorem hpExp975739 : ¬ 975739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975743 : Nat.Prime 975743 := by norm_num
theorem hc1975743 : (K28Cubic.c1 : ZMod 975743) ≠ 0 := by decide
theorem hpExp975743 : ¬ 975743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975797 : Nat.Prime 975797 := by norm_num
theorem hc1975797 : (K28Cubic.c1 : ZMod 975797) ≠ 0 := by decide
theorem hpExp975797 : ¬ 975797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975811 : Nat.Prime 975811 := by norm_num
theorem hc1975811 : (K28Cubic.c1 : ZMod 975811) ≠ 0 := by decide
theorem hpExp975811 : ¬ 975811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975827 : Nat.Prime 975827 := by norm_num
theorem hc1975827 : (K28Cubic.c1 : ZMod 975827) ≠ 0 := by decide
theorem hpExp975827 : ¬ 975827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975847 : Nat.Prime 975847 := by norm_num
theorem hc1975847 : (K28Cubic.c1 : ZMod 975847) ≠ 0 := by decide
theorem hpExp975847 : ¬ 975847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975857 : Nat.Prime 975857 := by norm_num
theorem hc1975857 : (K28Cubic.c1 : ZMod 975857) ≠ 0 := by decide
theorem hpExp975857 : ¬ 975857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975899 : Nat.Prime 975899 := by norm_num
theorem hc1975899 : (K28Cubic.c1 : ZMod 975899) ≠ 0 := by decide
theorem hpExp975899 : ¬ 975899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975901 : Nat.Prime 975901 := by norm_num
theorem hc1975901 : (K28Cubic.c1 : ZMod 975901) ≠ 0 := by decide
theorem hpExp975901 : ¬ 975901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975941 : Nat.Prime 975941 := by norm_num
theorem hc1975941 : (K28Cubic.c1 : ZMod 975941) ≠ 0 := by decide
theorem hpExp975941 : ¬ 975941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975943 : Nat.Prime 975943 := by norm_num
theorem hc1975943 : (K28Cubic.c1 : ZMod 975943) ≠ 0 := by decide
theorem hpExp975943 : ¬ 975943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975967 : Nat.Prime 975967 := by norm_num
theorem hc1975967 : (K28Cubic.c1 : ZMod 975967) ≠ 0 := by decide
theorem hpExp975967 : ¬ 975967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp975977 : Nat.Prime 975977 := by norm_num
theorem hc1975977 : (K28Cubic.c1 : ZMod 975977) ≠ 0 := by decide
theorem hpExp975977 : ¬ 975977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 975977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976009 : Nat.Prime 976009 := by norm_num
theorem hc1976009 : (K28Cubic.c1 : ZMod 976009) ≠ 0 := by decide
theorem hpExp976009 : ¬ 976009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976013 : Nat.Prime 976013 := by norm_num
theorem hc1976013 : (K28Cubic.c1 : ZMod 976013) ≠ 0 := by decide
theorem hpExp976013 : ¬ 976013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976033 : Nat.Prime 976033 := by norm_num
theorem hc1976033 : (K28Cubic.c1 : ZMod 976033) ≠ 0 := by decide
theorem hpExp976033 : ¬ 976033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976039 : Nat.Prime 976039 := by norm_num
theorem hc1976039 : (K28Cubic.c1 : ZMod 976039) ≠ 0 := by decide
theorem hpExp976039 : ¬ 976039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976091 : Nat.Prime 976091 := by norm_num
theorem hc1976091 : (K28Cubic.c1 : ZMod 976091) ≠ 0 := by decide
theorem hpExp976091 : ¬ 976091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976103 : Nat.Prime 976103 := by norm_num
theorem hc1976103 : (K28Cubic.c1 : ZMod 976103) ≠ 0 := by decide
theorem hpExp976103 : ¬ 976103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976109 : Nat.Prime 976109 := by norm_num
theorem hc1976109 : (K28Cubic.c1 : ZMod 976109) ≠ 0 := by decide
theorem hpExp976109 : ¬ 976109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976117 : Nat.Prime 976117 := by norm_num
theorem hc1976117 : (K28Cubic.c1 : ZMod 976117) ≠ 0 := by decide
theorem hpExp976117 : ¬ 976117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976127 : Nat.Prime 976127 := by norm_num
theorem hc1976127 : (K28Cubic.c1 : ZMod 976127) ≠ 0 := by decide
theorem hpExp976127 : ¬ 976127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976147 : Nat.Prime 976147 := by norm_num
theorem hc1976147 : (K28Cubic.c1 : ZMod 976147) ≠ 0 := by decide
theorem hpExp976147 : ¬ 976147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976177 : Nat.Prime 976177 := by norm_num
theorem hc1976177 : (K28Cubic.c1 : ZMod 976177) ≠ 0 := by decide
theorem hpExp976177 : ¬ 976177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976187 : Nat.Prime 976187 := by norm_num
theorem hc1976187 : (K28Cubic.c1 : ZMod 976187) ≠ 0 := by decide
theorem hpExp976187 : ¬ 976187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976193 : Nat.Prime 976193 := by norm_num
theorem hc1976193 : (K28Cubic.c1 : ZMod 976193) ≠ 0 := by decide
theorem hpExp976193 : ¬ 976193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976211 : Nat.Prime 976211 := by norm_num
theorem hc1976211 : (K28Cubic.c1 : ZMod 976211) ≠ 0 := by decide
theorem hpExp976211 : ¬ 976211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976271 : Nat.Prime 976271 := by norm_num
theorem hc1976271 : (K28Cubic.c1 : ZMod 976271) ≠ 0 := by decide
theorem hpExp976271 : ¬ 976271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976301 : Nat.Prime 976301 := by norm_num
theorem hc1976301 : (K28Cubic.c1 : ZMod 976301) ≠ 0 := by decide
theorem hpExp976301 : ¬ 976301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976303 : Nat.Prime 976303 := by norm_num
theorem hc1976303 : (K28Cubic.c1 : ZMod 976303) ≠ 0 := by decide
theorem hpExp976303 : ¬ 976303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976351 : Nat.Prime 976351 := by norm_num
theorem hc1976351 : (K28Cubic.c1 : ZMod 976351) ≠ 0 := by decide
theorem hpExp976351 : ¬ 976351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976369 : Nat.Prime 976369 := by norm_num
theorem hc1976369 : (K28Cubic.c1 : ZMod 976369) ≠ 0 := by decide
theorem hpExp976369 : ¬ 976369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976403 : Nat.Prime 976403 := by norm_num
theorem hc1976403 : (K28Cubic.c1 : ZMod 976403) ≠ 0 := by decide
theorem hpExp976403 : ¬ 976403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976439 : Nat.Prime 976439 := by norm_num
theorem hc1976439 : (K28Cubic.c1 : ZMod 976439) ≠ 0 := by decide
theorem hpExp976439 : ¬ 976439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976447 : Nat.Prime 976447 := by norm_num
theorem hc1976447 : (K28Cubic.c1 : ZMod 976447) ≠ 0 := by decide
theorem hpExp976447 : ¬ 976447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976453 : Nat.Prime 976453 := by norm_num
theorem hc1976453 : (K28Cubic.c1 : ZMod 976453) ≠ 0 := by decide
theorem hpExp976453 : ¬ 976453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976457 : Nat.Prime 976457 := by norm_num
theorem hc1976457 : (K28Cubic.c1 : ZMod 976457) ≠ 0 := by decide
theorem hpExp976457 : ¬ 976457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976483 : Nat.Prime 976483 := by norm_num
theorem hc1976483 : (K28Cubic.c1 : ZMod 976483) ≠ 0 := by decide
theorem hpExp976483 : ¬ 976483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976489 : Nat.Prime 976489 := by norm_num
theorem hc1976489 : (K28Cubic.c1 : ZMod 976489) ≠ 0 := by decide
theorem hpExp976489 : ¬ 976489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976501 : Nat.Prime 976501 := by norm_num
theorem hc1976501 : (K28Cubic.c1 : ZMod 976501) ≠ 0 := by decide
theorem hpExp976501 : ¬ 976501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976561 : Nat.Prime 976561 := by norm_num
theorem hc1976561 : (K28Cubic.c1 : ZMod 976561) ≠ 0 := by decide
theorem hpExp976561 : ¬ 976561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976601 : Nat.Prime 976601 := by norm_num
theorem hc1976601 : (K28Cubic.c1 : ZMod 976601) ≠ 0 := by decide
theorem hpExp976601 : ¬ 976601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976621 : Nat.Prime 976621 := by norm_num
theorem hc1976621 : (K28Cubic.c1 : ZMod 976621) ≠ 0 := by decide
theorem hpExp976621 : ¬ 976621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976637 : Nat.Prime 976637 := by norm_num
theorem hc1976637 : (K28Cubic.c1 : ZMod 976637) ≠ 0 := by decide
theorem hpExp976637 : ¬ 976637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976643 : Nat.Prime 976643 := by norm_num
theorem hc1976643 : (K28Cubic.c1 : ZMod 976643) ≠ 0 := by decide
theorem hpExp976643 : ¬ 976643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976669 : Nat.Prime 976669 := by norm_num
theorem hc1976669 : (K28Cubic.c1 : ZMod 976669) ≠ 0 := by decide
theorem hpExp976669 : ¬ 976669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976699 : Nat.Prime 976699 := by norm_num
theorem hc1976699 : (K28Cubic.c1 : ZMod 976699) ≠ 0 := by decide
theorem hpExp976699 : ¬ 976699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976709 : Nat.Prime 976709 := by norm_num
theorem hc1976709 : (K28Cubic.c1 : ZMod 976709) ≠ 0 := by decide
theorem hpExp976709 : ¬ 976709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976721 : Nat.Prime 976721 := by norm_num
theorem hc1976721 : (K28Cubic.c1 : ZMod 976721) ≠ 0 := by decide
theorem hpExp976721 : ¬ 976721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976727 : Nat.Prime 976727 := by norm_num
theorem hc1976727 : (K28Cubic.c1 : ZMod 976727) ≠ 0 := by decide
theorem hpExp976727 : ¬ 976727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976777 : Nat.Prime 976777 := by norm_num
theorem hc1976777 : (K28Cubic.c1 : ZMod 976777) ≠ 0 := by decide
theorem hpExp976777 : ¬ 976777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976823 : Nat.Prime 976823 := by norm_num
theorem hc1976823 : (K28Cubic.c1 : ZMod 976823) ≠ 0 := by decide
theorem hpExp976823 : ¬ 976823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976849 : Nat.Prime 976849 := by norm_num
theorem hc1976849 : (K28Cubic.c1 : ZMod 976849) ≠ 0 := by decide
theorem hpExp976849 : ¬ 976849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976909 : Nat.Prime 976909 := by norm_num
theorem hc1976909 : (K28Cubic.c1 : ZMod 976909) ≠ 0 := by decide
theorem hpExp976909 : ¬ 976909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976933 : Nat.Prime 976933 := by norm_num
theorem hc1976933 : (K28Cubic.c1 : ZMod 976933) ≠ 0 := by decide
theorem hpExp976933 : ¬ 976933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976951 : Nat.Prime 976951 := by norm_num
theorem hc1976951 : (K28Cubic.c1 : ZMod 976951) ≠ 0 := by decide
theorem hpExp976951 : ¬ 976951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976957 : Nat.Prime 976957 := by norm_num
theorem hc1976957 : (K28Cubic.c1 : ZMod 976957) ≠ 0 := by decide
theorem hpExp976957 : ¬ 976957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp976991 : Nat.Prime 976991 := by norm_num
theorem hc1976991 : (K28Cubic.c1 : ZMod 976991) ≠ 0 := by decide
theorem hpExp976991 : ¬ 976991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 976991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977021 : Nat.Prime 977021 := by norm_num
theorem hc1977021 : (K28Cubic.c1 : ZMod 977021) ≠ 0 := by decide
theorem hpExp977021 : ¬ 977021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977023 : Nat.Prime 977023 := by norm_num
theorem hc1977023 : (K28Cubic.c1 : ZMod 977023) ≠ 0 := by decide
theorem hpExp977023 : ¬ 977023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977047 : Nat.Prime 977047 := by norm_num
theorem hc1977047 : (K28Cubic.c1 : ZMod 977047) ≠ 0 := by decide
theorem hpExp977047 : ¬ 977047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977069 : Nat.Prime 977069 := by norm_num
theorem hc1977069 : (K28Cubic.c1 : ZMod 977069) ≠ 0 := by decide
theorem hpExp977069 : ¬ 977069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977087 : Nat.Prime 977087 := by norm_num
theorem hc1977087 : (K28Cubic.c1 : ZMod 977087) ≠ 0 := by decide
theorem hpExp977087 : ¬ 977087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977147 : Nat.Prime 977147 := by norm_num
theorem hc1977147 : (K28Cubic.c1 : ZMod 977147) ≠ 0 := by decide
theorem hpExp977147 : ¬ 977147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977167 : Nat.Prime 977167 := by norm_num
theorem hc1977167 : (K28Cubic.c1 : ZMod 977167) ≠ 0 := by decide
theorem hpExp977167 : ¬ 977167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977191 : Nat.Prime 977191 := by norm_num
theorem hc1977191 : (K28Cubic.c1 : ZMod 977191) ≠ 0 := by decide
theorem hpExp977191 : ¬ 977191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977203 : Nat.Prime 977203 := by norm_num
theorem hc1977203 : (K28Cubic.c1 : ZMod 977203) ≠ 0 := by decide
theorem hpExp977203 : ¬ 977203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977209 : Nat.Prime 977209 := by norm_num
theorem hc1977209 : (K28Cubic.c1 : ZMod 977209) ≠ 0 := by decide
theorem hpExp977209 : ¬ 977209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977233 : Nat.Prime 977233 := by norm_num
theorem hc1977233 : (K28Cubic.c1 : ZMod 977233) ≠ 0 := by decide
theorem hpExp977233 : ¬ 977233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977239 : Nat.Prime 977239 := by norm_num
theorem hc1977239 : (K28Cubic.c1 : ZMod 977239) ≠ 0 := by decide
theorem hpExp977239 : ¬ 977239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977323 : Nat.Prime 977323 := by norm_num
theorem hc1977323 : (K28Cubic.c1 : ZMod 977323) ≠ 0 := by decide
theorem hpExp977323 : ¬ 977323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977351 : Nat.Prime 977351 := by norm_num
theorem hc1977351 : (K28Cubic.c1 : ZMod 977351) ≠ 0 := by decide
theorem hpExp977351 : ¬ 977351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977357 : Nat.Prime 977357 := by norm_num
theorem hc1977357 : (K28Cubic.c1 : ZMod 977357) ≠ 0 := by decide
theorem hpExp977357 : ¬ 977357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977359 : Nat.Prime 977359 := by norm_num
theorem hc1977359 : (K28Cubic.c1 : ZMod 977359) ≠ 0 := by decide
theorem hpExp977359 : ¬ 977359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977363 : Nat.Prime 977363 := by norm_num
theorem hc1977363 : (K28Cubic.c1 : ZMod 977363) ≠ 0 := by decide
theorem hpExp977363 : ¬ 977363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977411 : Nat.Prime 977411 := by norm_num
theorem hc1977411 : (K28Cubic.c1 : ZMod 977411) ≠ 0 := by decide
theorem hpExp977411 : ¬ 977411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977413 : Nat.Prime 977413 := by norm_num
theorem hc1977413 : (K28Cubic.c1 : ZMod 977413) ≠ 0 := by decide
theorem hpExp977413 : ¬ 977413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977437 : Nat.Prime 977437 := by norm_num
theorem hc1977437 : (K28Cubic.c1 : ZMod 977437) ≠ 0 := by decide
theorem hpExp977437 : ¬ 977437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977447 : Nat.Prime 977447 := by norm_num
theorem hc1977447 : (K28Cubic.c1 : ZMod 977447) ≠ 0 := by decide
theorem hpExp977447 : ¬ 977447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp977507 : Nat.Prime 977507 := by norm_num
theorem hc1977507 : (K28Cubic.c1 : ZMod 977507) ≠ 0 := by decide
theorem hpExp977507 : ¬ 977507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 977507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block76544

/-- Raw-root certificates 76544 through 76799; original columns are stored explicitly. -/
def cert76544 : Fin 256 → RootCert := ![
  { original := ⟨76561, by norm_num⟩, p := 973837, hp := Block76544.hp973837, r := 906107, t := 790678, hrt := by decide, hc1 := Block76544.hc1973837, hpExp := Block76544.hpExp973837, ht := by decide },
  { original := ⟨76562, by norm_num⟩, p := 973853, hp := Block76544.hp973853, r := 144545, t := 961934, hrt := by decide, hc1 := Block76544.hc1973853, hpExp := Block76544.hpExp973853, ht := by decide },
  { original := ⟨76563, by norm_num⟩, p := 973853, hp := Block76544.hp973853, r := 227947, t := 48431, hrt := by decide, hc1 := Block76544.hc1973853, hpExp := Block76544.hpExp973853, ht := by decide },
  { original := ⟨76564, by norm_num⟩, p := 973853, hp := Block76544.hp973853, r := 586786, t := 937341, hrt := by decide, hc1 := Block76544.hc1973853, hpExp := Block76544.hpExp973853, ht := by decide },
  { original := ⟨76565, by norm_num⟩, p := 973891, hp := Block76544.hp973891, r := 827499, t := 672080, hrt := by decide, hc1 := Block76544.hc1973891, hpExp := Block76544.hpExp973891, ht := by decide },
  { original := ⟨76566, by norm_num⟩, p := 973919, hp := Block76544.hp973919, r := 697372, t := 825903, hrt := by decide, hc1 := Block76544.hc1973919, hpExp := Block76544.hpExp973919, ht := by decide },
  { original := ⟨76567, by norm_num⟩, p := 974003, hp := Block76544.hp974003, r := 647713, t := 425798, hrt := by decide, hc1 := Block76544.hc1974003, hpExp := Block76544.hpExp974003, ht := by decide },
  { original := ⟨76568, by norm_num⟩, p := 974009, hp := Block76544.hp974009, r := 188742, t := 406213, hrt := by decide, hc1 := Block76544.hc1974009, hpExp := Block76544.hpExp974009, ht := by decide },
  { original := ⟨76569, by norm_num⟩, p := 974009, hp := Block76544.hp974009, r := 674656, t := 191446, hrt := by decide, hc1 := Block76544.hc1974009, hpExp := Block76544.hpExp974009, ht := by decide },
  { original := ⟨76570, by norm_num⟩, p := 974009, hp := Block76544.hp974009, r := 962305, t := 376350, hrt := by decide, hc1 := Block76544.hc1974009, hpExp := Block76544.hpExp974009, ht := by decide },
  { original := ⟨76571, by norm_num⟩, p := 974033, hp := Block76544.hp974033, r := 674567, t := 48439, hrt := by decide, hc1 := Block76544.hc1974033, hpExp := Block76544.hpExp974033, ht := by decide },
  { original := ⟨76572, by norm_num⟩, p := 974033, hp := Block76544.hp974033, r := 703202, t := 27008, hrt := by decide, hc1 := Block76544.hc1974033, hpExp := Block76544.hpExp974033, ht := by decide },
  { original := ⟨76573, by norm_num⟩, p := 974033, hp := Block76544.hp974033, r := 733972, t := 898586, hrt := by decide, hc1 := Block76544.hc1974033, hpExp := Block76544.hpExp974033, ht := by decide },
  { original := ⟨76574, by norm_num⟩, p := 974041, hp := Block76544.hp974041, r := 59943, t := 382128, hrt := by decide, hc1 := Block76544.hc1974041, hpExp := Block76544.hpExp974041, ht := by decide },
  { original := ⟨76575, by norm_num⟩, p := 974041, hp := Block76544.hp974041, r := 324646, t := 52804, hrt := by decide, hc1 := Block76544.hc1974041, hpExp := Block76544.hpExp974041, ht := by decide },
  { original := ⟨76576, by norm_num⟩, p := 974041, hp := Block76544.hp974041, r := 715411, t := 539109, hrt := by decide, hc1 := Block76544.hc1974041, hpExp := Block76544.hpExp974041, ht := by decide },
  { original := ⟨76577, by norm_num⟩, p := 974063, hp := Block76544.hp974063, r := 223356, t := 37581, hrt := by decide, hc1 := Block76544.hc1974063, hpExp := Block76544.hpExp974063, ht := by decide },
  { original := ⟨76578, by norm_num⟩, p := 974089, hp := Block76544.hp974089, r := 617866, t := 87949, hrt := by decide, hc1 := Block76544.hc1974089, hpExp := Block76544.hpExp974089, ht := by decide },
  { original := ⟨76579, by norm_num⟩, p := 974143, hp := Block76544.hp974143, r := 641587, t := 496416, hrt := by decide, hc1 := Block76544.hc1974143, hpExp := Block76544.hpExp974143, ht := by decide },
  { original := ⟨76580, by norm_num⟩, p := 974147, hp := Block76544.hp974147, r := 137920, t := 785562, hrt := by decide, hc1 := Block76544.hc1974147, hpExp := Block76544.hpExp974147, ht := by decide },
  { original := ⟨76581, by norm_num⟩, p := 974159, hp := Block76544.hp974159, r := 675936, t := 388684, hrt := by decide, hc1 := Block76544.hc1974159, hpExp := Block76544.hpExp974159, ht := by decide },
  { original := ⟨76582, by norm_num⟩, p := 974161, hp := Block76544.hp974161, r := 311426, t := 936695, hrt := by decide, hc1 := Block76544.hc1974161, hpExp := Block76544.hpExp974161, ht := by decide },
  { original := ⟨76583, by norm_num⟩, p := 974167, hp := Block76544.hp974167, r := 326428, t := 825751, hrt := by decide, hc1 := Block76544.hc1974167, hpExp := Block76544.hpExp974167, ht := by decide },
  { original := ⟨76584, by norm_num⟩, p := 974177, hp := Block76544.hp974177, r := 796862, t := 248539, hrt := by decide, hc1 := Block76544.hc1974177, hpExp := Block76544.hpExp974177, ht := by decide },
  { original := ⟨76585, by norm_num⟩, p := 974179, hp := Block76544.hp974179, r := 40835, t := 860204, hrt := by decide, hc1 := Block76544.hc1974179, hpExp := Block76544.hpExp974179, ht := by decide },
  { original := ⟨76586, by norm_num⟩, p := 974189, hp := Block76544.hp974189, r := 313129, t := 744011, hrt := by decide, hc1 := Block76544.hc1974189, hpExp := Block76544.hpExp974189, ht := by decide },
  { original := ⟨76587, by norm_num⟩, p := 974213, hp := Block76544.hp974213, r := 921728, t := 484499, hrt := by decide, hc1 := Block76544.hc1974213, hpExp := Block76544.hpExp974213, ht := by decide },
  { original := ⟨76588, by norm_num⟩, p := 974269, hp := Block76544.hp974269, r := 848909, t := 3554, hrt := by decide, hc1 := Block76544.hc1974269, hpExp := Block76544.hpExp974269, ht := by decide },
  { original := ⟨76589, by norm_num⟩, p := 974273, hp := Block76544.hp974273, r := 302608, t := 852804, hrt := by decide, hc1 := Block76544.hc1974273, hpExp := Block76544.hpExp974273, ht := by decide },
  { original := ⟨76590, by norm_num⟩, p := 974273, hp := Block76544.hp974273, r := 418742, t := 759719, hrt := by decide, hc1 := Block76544.hc1974273, hpExp := Block76544.hpExp974273, ht := by decide },
  { original := ⟨76591, by norm_num⟩, p := 974273, hp := Block76544.hp974273, r := 556605, t := 336023, hrt := by decide, hc1 := Block76544.hc1974273, hpExp := Block76544.hpExp974273, ht := by decide },
  { original := ⟨76592, by norm_num⟩, p := 974293, hp := Block76544.hp974293, r := 587152, t := 642327, hrt := by decide, hc1 := Block76544.hc1974293, hpExp := Block76544.hpExp974293, ht := by decide },
  { original := ⟨76593, by norm_num⟩, p := 974317, hp := Block76544.hp974317, r := 164824, t := 823761, hrt := by decide, hc1 := Block76544.hc1974317, hpExp := Block76544.hpExp974317, ht := by decide },
  { original := ⟨76594, by norm_num⟩, p := 974329, hp := Block76544.hp974329, r := 304793, t := 452514, hrt := by decide, hc1 := Block76544.hc1974329, hpExp := Block76544.hpExp974329, ht := by decide },
  { original := ⟨76595, by norm_num⟩, p := 974329, hp := Block76544.hp974329, r := 494688, t := 708246, hrt := by decide, hc1 := Block76544.hc1974329, hpExp := Block76544.hpExp974329, ht := by decide },
  { original := ⟨76596, by norm_num⟩, p := 974329, hp := Block76544.hp974329, r := 703855, t := 787898, hrt := by decide, hc1 := Block76544.hc1974329, hpExp := Block76544.hpExp974329, ht := by decide },
  { original := ⟨76597, by norm_num⟩, p := 974383, hp := Block76544.hp974383, r := 332342, t := 225304, hrt := by decide, hc1 := Block76544.hc1974383, hpExp := Block76544.hpExp974383, ht := by decide },
  { original := ⟨76598, by norm_num⟩, p := 974387, hp := Block76544.hp974387, r := 356575, t := 514196, hrt := by decide, hc1 := Block76544.hc1974387, hpExp := Block76544.hpExp974387, ht := by decide },
  { original := ⟨76599, by norm_num⟩, p := 974411, hp := Block76544.hp974411, r := 324650, t := 239723, hrt := by decide, hc1 := Block76544.hc1974411, hpExp := Block76544.hpExp974411, ht := by decide },
  { original := ⟨76600, by norm_num⟩, p := 974417, hp := Block76544.hp974417, r := 464418, t := 789568, hrt := by decide, hc1 := Block76544.hc1974417, hpExp := Block76544.hpExp974417, ht := by decide },
  { original := ⟨76601, by norm_num⟩, p := 974419, hp := Block76544.hp974419, r := 564422, t := 747452, hrt := by decide, hc1 := Block76544.hc1974419, hpExp := Block76544.hpExp974419, ht := by decide },
  { original := ⟨76602, by norm_num⟩, p := 974437, hp := Block76544.hp974437, r := 118728, t := 396294, hrt := by decide, hc1 := Block76544.hc1974437, hpExp := Block76544.hpExp974437, ht := by decide },
  { original := ⟨76603, by norm_num⟩, p := 974473, hp := Block76544.hp974473, r := 256370, t := 82730, hrt := by decide, hc1 := Block76544.hc1974473, hpExp := Block76544.hpExp974473, ht := by decide },
  { original := ⟨76604, by norm_num⟩, p := 974531, hp := Block76544.hp974531, r := 435015, t := 552613, hrt := by decide, hc1 := Block76544.hc1974531, hpExp := Block76544.hpExp974531, ht := by decide },
  { original := ⟨76605, by norm_num⟩, p := 974531, hp := Block76544.hp974531, r := 603407, t := 43293, hrt := by decide, hc1 := Block76544.hc1974531, hpExp := Block76544.hpExp974531, ht := by decide },
  { original := ⟨76606, by norm_num⟩, p := 974531, hp := Block76544.hp974531, r := 784952, t := 378625, hrt := by decide, hc1 := Block76544.hc1974531, hpExp := Block76544.hpExp974531, ht := by decide },
  { original := ⟨76607, by norm_num⟩, p := 974537, hp := Block76544.hp974537, r := 829060, t := 460776, hrt := by decide, hc1 := Block76544.hc1974537, hpExp := Block76544.hpExp974537, ht := by decide },
  { original := ⟨76608, by norm_num⟩, p := 974539, hp := Block76544.hp974539, r := 270037, t := 476018, hrt := by decide, hc1 := Block76544.hc1974539, hpExp := Block76544.hpExp974539, ht := by decide },
  { original := ⟨76609, by norm_num⟩, p := 974539, hp := Block76544.hp974539, r := 634749, t := 376557, hrt := by decide, hc1 := Block76544.hc1974539, hpExp := Block76544.hpExp974539, ht := by decide },
  { original := ⟨76610, by norm_num⟩, p := 974539, hp := Block76544.hp974539, r := 698026, t := 121964, hrt := by decide, hc1 := Block76544.hc1974539, hpExp := Block76544.hpExp974539, ht := by decide },
  { original := ⟨76611, by norm_num⟩, p := 974551, hp := Block76544.hp974551, r := 932385, t := 563368, hrt := by decide, hc1 := Block76544.hc1974551, hpExp := Block76544.hpExp974551, ht := by decide },
  { original := ⟨76612, by norm_num⟩, p := 974557, hp := Block76544.hp974557, r := 586456, t := 736081, hrt := by decide, hc1 := Block76544.hc1974557, hpExp := Block76544.hpExp974557, ht := by decide },
  { original := ⟨76613, by norm_num⟩, p := 974563, hp := Block76544.hp974563, r := 462082, t := 262321, hrt := by decide, hc1 := Block76544.hc1974563, hpExp := Block76544.hpExp974563, ht := by decide },
  { original := ⟨76614, by norm_num⟩, p := 974581, hp := Block76544.hp974581, r := 348500, t := 829905, hrt := by decide, hc1 := Block76544.hc1974581, hpExp := Block76544.hpExp974581, ht := by decide },
  { original := ⟨76615, by norm_num⟩, p := 974651, hp := Block76544.hp974651, r := 764365, t := 788275, hrt := by decide, hc1 := Block76544.hc1974651, hpExp := Block76544.hpExp974651, ht := by decide },
  { original := ⟨76616, by norm_num⟩, p := 974653, hp := Block76544.hp974653, r := 758577, t := 107863, hrt := by decide, hc1 := Block76544.hc1974653, hpExp := Block76544.hpExp974653, ht := by decide },
  { original := ⟨76617, by norm_num⟩, p := 974657, hp := Block76544.hp974657, r := 385183, t := 501381, hrt := by decide, hc1 := Block76544.hc1974657, hpExp := Block76544.hpExp974657, ht := by decide },
  { original := ⟨76618, by norm_num⟩, p := 974707, hp := Block76544.hp974707, r := 292304, t := 644612, hrt := by decide, hc1 := Block76544.hc1974707, hpExp := Block76544.hpExp974707, ht := by decide },
  { original := ⟨76619, by norm_num⟩, p := 974707, hp := Block76544.hp974707, r := 563034, t := 51086, hrt := by decide, hc1 := Block76544.hc1974707, hpExp := Block76544.hpExp974707, ht := by decide },
  { original := ⟨76620, by norm_num⟩, p := 974707, hp := Block76544.hp974707, r := 835446, t := 279009, hrt := by decide, hc1 := Block76544.hc1974707, hpExp := Block76544.hpExp974707, ht := by decide },
  { original := ⟨76621, by norm_num⟩, p := 974711, hp := Block76544.hp974711, r := 444662, t := 972383, hrt := by decide, hc1 := Block76544.hc1974711, hpExp := Block76544.hpExp974711, ht := by decide },
  { original := ⟨76622, by norm_num⟩, p := 974737, hp := Block76544.hp974737, r := 497554, t := 532063, hrt := by decide, hc1 := Block76544.hc1974737, hpExp := Block76544.hpExp974737, ht := by decide },
  { original := ⟨76623, by norm_num⟩, p := 974749, hp := Block76544.hp974749, r := 133516, t := 852457, hrt := by decide, hc1 := Block76544.hc1974749, hpExp := Block76544.hpExp974749, ht := by decide },
  { original := ⟨76624, by norm_num⟩, p := 974749, hp := Block76544.hp974749, r := 301310, t := 97633, hrt := by decide, hc1 := Block76544.hc1974749, hpExp := Block76544.hpExp974749, ht := by decide },
  { original := ⟨76625, by norm_num⟩, p := 974749, hp := Block76544.hp974749, r := 708106, t := 24659, hrt := by decide, hc1 := Block76544.hc1974749, hpExp := Block76544.hpExp974749, ht := by decide },
  { original := ⟨76626, by norm_num⟩, p := 974761, hp := Block76544.hp974761, r := 606679, t := 592405, hrt := by decide, hc1 := Block76544.hc1974761, hpExp := Block76544.hpExp974761, ht := by decide },
  { original := ⟨76627, by norm_num⟩, p := 974861, hp := Block76544.hp974861, r := 192891, t := 665901, hrt := by decide, hc1 := Block76544.hc1974861, hpExp := Block76544.hpExp974861, ht := by decide },
  { original := ⟨76628, by norm_num⟩, p := 974867, hp := Block76544.hp974867, r := 28209, t := 626446, hrt := by decide, hc1 := Block76544.hc1974867, hpExp := Block76544.hpExp974867, ht := by decide },
  { original := ⟨76629, by norm_num⟩, p := 974879, hp := Block76544.hp974879, r := 470754, t := 922708, hrt := by decide, hc1 := Block76544.hc1974879, hpExp := Block76544.hpExp974879, ht := by decide },
  { original := ⟨76630, by norm_num⟩, p := 974923, hp := Block76544.hp974923, r := 94449, t := 734721, hrt := by decide, hc1 := Block76544.hc1974923, hpExp := Block76544.hpExp974923, ht := by decide },
  { original := ⟨76631, by norm_num⟩, p := 974923, hp := Block76544.hp974923, r := 774258, t := 659661, hrt := by decide, hc1 := Block76544.hc1974923, hpExp := Block76544.hpExp974923, ht := by decide },
  { original := ⟨76632, by norm_num⟩, p := 974923, hp := Block76544.hp974923, r := 886545, t := 555464, hrt := by decide, hc1 := Block76544.hc1974923, hpExp := Block76544.hpExp974923, ht := by decide },
  { original := ⟨76633, by norm_num⟩, p := 974959, hp := Block76544.hp974959, r := 285318, t := 745433, hrt := by decide, hc1 := Block76544.hc1974959, hpExp := Block76544.hpExp974959, ht := by decide },
  { original := ⟨76634, by norm_num⟩, p := 974971, hp := Block76544.hp974971, r := 380584, t := 79194, hrt := by decide, hc1 := Block76544.hc1974971, hpExp := Block76544.hpExp974971, ht := by decide },
  { original := ⟨76635, by norm_num⟩, p := 974977, hp := Block76544.hp974977, r := 166975, t := 961289, hrt := by decide, hc1 := Block76544.hc1974977, hpExp := Block76544.hpExp974977, ht := by decide },
  { original := ⟨76636, by norm_num⟩, p := 974977, hp := Block76544.hp974977, r := 862732, t := 418117, hrt := by decide, hc1 := Block76544.hc1974977, hpExp := Block76544.hpExp974977, ht := by decide },
  { original := ⟨76637, by norm_num⟩, p := 974977, hp := Block76544.hp974977, r := 924691, t := 570548, hrt := by decide, hc1 := Block76544.hc1974977, hpExp := Block76544.hpExp974977, ht := by decide },
  { original := ⟨76638, by norm_num⟩, p := 974983, hp := Block76544.hp974983, r := 63914, t := 748507, hrt := by decide, hc1 := Block76544.hc1974983, hpExp := Block76544.hpExp974983, ht := by decide },
  { original := ⟨76639, by norm_num⟩, p := 974999, hp := Block76544.hp974999, r := 242042, t := 246768, hrt := by decide, hc1 := Block76544.hc1974999, hpExp := Block76544.hpExp974999, ht := by decide },
  { original := ⟨76640, by norm_num⟩, p := 974999, hp := Block76544.hp974999, r := 597817, t := 619107, hrt := by decide, hc1 := Block76544.hc1974999, hpExp := Block76544.hpExp974999, ht := by decide },
  { original := ⟨76641, by norm_num⟩, p := 974999, hp := Block76544.hp974999, r := 634148, t := 109124, hrt := by decide, hc1 := Block76544.hc1974999, hpExp := Block76544.hpExp974999, ht := by decide },
  { original := ⟨76642, by norm_num⟩, p := 975011, hp := Block76544.hp975011, r := 290503, t := 1626, hrt := by decide, hc1 := Block76544.hc1975011, hpExp := Block76544.hpExp975011, ht := by decide },
  { original := ⟨76643, by norm_num⟩, p := 975053, hp := Block76544.hp975053, r := 379205, t := 851181, hrt := by decide, hc1 := Block76544.hc1975053, hpExp := Block76544.hpExp975053, ht := by decide },
  { original := ⟨76644, by norm_num⟩, p := 975071, hp := Block76544.hp975071, r := 878196, t := 764194, hrt := by decide, hc1 := Block76544.hc1975071, hpExp := Block76544.hpExp975071, ht := by decide },
  { original := ⟨76645, by norm_num⟩, p := 975083, hp := Block76544.hp975083, r := 913035, t := 49020, hrt := by decide, hc1 := Block76544.hc1975083, hpExp := Block76544.hpExp975083, ht := by decide },
  { original := ⟨76646, by norm_num⟩, p := 975151, hp := Block76544.hp975151, r := 288356, t := 781001, hrt := by decide, hc1 := Block76544.hc1975151, hpExp := Block76544.hpExp975151, ht := by decide },
  { original := ⟨76647, by norm_num⟩, p := 975151, hp := Block76544.hp975151, r := 541675, t := 632381, hrt := by decide, hc1 := Block76544.hc1975151, hpExp := Block76544.hpExp975151, ht := by decide },
  { original := ⟨76648, by norm_num⟩, p := 975151, hp := Block76544.hp975151, r := 925445, t := 536920, hrt := by decide, hc1 := Block76544.hc1975151, hpExp := Block76544.hpExp975151, ht := by decide },
  { original := ⟨76649, by norm_num⟩, p := 975157, hp := Block76544.hp975157, r := 413090, t := 337036, hrt := by decide, hc1 := Block76544.hc1975157, hpExp := Block76544.hpExp975157, ht := by decide },
  { original := ⟨76650, by norm_num⟩, p := 975181, hp := Block76544.hp975181, r := 704454, t := 683812, hrt := by decide, hc1 := Block76544.hc1975181, hpExp := Block76544.hpExp975181, ht := by decide },
  { original := ⟨76651, by norm_num⟩, p := 975187, hp := Block76544.hp975187, r := 226507, t := 947945, hrt := by decide, hc1 := Block76544.hc1975187, hpExp := Block76544.hpExp975187, ht := by decide },
  { original := ⟨76652, by norm_num⟩, p := 975199, hp := Block76544.hp975199, r := 264471, t := 158968, hrt := by decide, hc1 := Block76544.hc1975199, hpExp := Block76544.hpExp975199, ht := by decide },
  { original := ⟨76653, by norm_num⟩, p := 975199, hp := Block76544.hp975199, r := 619105, t := 466420, hrt := by decide, hc1 := Block76544.hc1975199, hpExp := Block76544.hpExp975199, ht := by decide },
  { original := ⟨76654, by norm_num⟩, p := 975199, hp := Block76544.hp975199, r := 855336, t := 349811, hrt := by decide, hc1 := Block76544.hc1975199, hpExp := Block76544.hpExp975199, ht := by decide },
  { original := ⟨76655, by norm_num⟩, p := 975217, hp := Block76544.hp975217, r := 806791, t := 936728, hrt := by decide, hc1 := Block76544.hc1975217, hpExp := Block76544.hpExp975217, ht := by decide },
  { original := ⟨76656, by norm_num⟩, p := 975257, hp := Block76544.hp975257, r := 952542, t := 365842, hrt := by decide, hc1 := Block76544.hc1975257, hpExp := Block76544.hpExp975257, ht := by decide },
  { original := ⟨76657, by norm_num⟩, p := 975259, hp := Block76544.hp975259, r := 886880, t := 929544, hrt := by decide, hc1 := Block76544.hc1975259, hpExp := Block76544.hpExp975259, ht := by decide },
  { original := ⟨76658, by norm_num⟩, p := 975263, hp := Block76544.hp975263, r := 368125, t := 332588, hrt := by decide, hc1 := Block76544.hc1975263, hpExp := Block76544.hpExp975263, ht := by decide },
  { original := ⟨76659, by norm_num⟩, p := 975277, hp := Block76544.hp975277, r := 444293, t := 840805, hrt := by decide, hc1 := Block76544.hc1975277, hpExp := Block76544.hpExp975277, ht := by decide },
  { original := ⟨76660, by norm_num⟩, p := 975281, hp := Block76544.hp975281, r := 294980, t := 184989, hrt := by decide, hc1 := Block76544.hc1975281, hpExp := Block76544.hpExp975281, ht := by decide },
  { original := ⟨76661, by norm_num⟩, p := 975287, hp := Block76544.hp975287, r := 389622, t := 732115, hrt := by decide, hc1 := Block76544.hc1975287, hpExp := Block76544.hpExp975287, ht := by decide },
  { original := ⟨76662, by norm_num⟩, p := 975287, hp := Block76544.hp975287, r := 493486, t := 878164, hrt := by decide, hc1 := Block76544.hc1975287, hpExp := Block76544.hpExp975287, ht := by decide },
  { original := ⟨76663, by norm_num⟩, p := 975287, hp := Block76544.hp975287, r := 766456, t := 340295, hrt := by decide, hc1 := Block76544.hc1975287, hpExp := Block76544.hpExp975287, ht := by decide },
  { original := ⟨76664, by norm_num⟩, p := 975323, hp := Block76544.hp975323, r := 154711, t := 449767, hrt := by decide, hc1 := Block76544.hc1975323, hpExp := Block76544.hpExp975323, ht := by decide },
  { original := ⟨76665, by norm_num⟩, p := 975343, hp := Block76544.hp975343, r := 903400, t := 298089, hrt := by decide, hc1 := Block76544.hc1975343, hpExp := Block76544.hpExp975343, ht := by decide },
  { original := ⟨76666, by norm_num⟩, p := 975379, hp := Block76544.hp975379, r := 934403, t := 295761, hrt := by decide, hc1 := Block76544.hc1975379, hpExp := Block76544.hpExp975379, ht := by decide },
  { original := ⟨76667, by norm_num⟩, p := 975421, hp := Block76544.hp975421, r := 499659, t := 540700, hrt := by decide, hc1 := Block76544.hc1975421, hpExp := Block76544.hpExp975421, ht := by decide },
  { original := ⟨76668, by norm_num⟩, p := 975427, hp := Block76544.hp975427, r := 564039, t := 947249, hrt := by decide, hc1 := Block76544.hc1975427, hpExp := Block76544.hpExp975427, ht := by decide },
  { original := ⟨76669, by norm_num⟩, p := 975433, hp := Block76544.hp975433, r := 924254, t := 605791, hrt := by decide, hc1 := Block76544.hc1975433, hpExp := Block76544.hpExp975433, ht := by decide },
  { original := ⟨76670, by norm_num⟩, p := 975439, hp := Block76544.hp975439, r := 938692, t := 842430, hrt := by decide, hc1 := Block76544.hc1975439, hpExp := Block76544.hpExp975439, ht := by decide },
  { original := ⟨76671, by norm_num⟩, p := 975493, hp := Block76544.hp975493, r := 588952, t := 974602, hrt := by decide, hc1 := Block76544.hc1975493, hpExp := Block76544.hpExp975493, ht := by decide },
  { original := ⟨76672, by norm_num⟩, p := 975493, hp := Block76544.hp975493, r := 617455, t := 174930, hrt := by decide, hc1 := Block76544.hc1975493, hpExp := Block76544.hpExp975493, ht := by decide },
  { original := ⟨76673, by norm_num⟩, p := 975493, hp := Block76544.hp975493, r := 724932, t := 801454, hrt := by decide, hc1 := Block76544.hc1975493, hpExp := Block76544.hpExp975493, ht := by decide },
  { original := ⟨76674, by norm_num⟩, p := 975497, hp := Block76544.hp975497, r := 443269, t := 659338, hrt := by decide, hc1 := Block76544.hc1975497, hpExp := Block76544.hpExp975497, ht := by decide },
  { original := ⟨76675, by norm_num⟩, p := 975509, hp := Block76544.hp975509, r := 686442, t := 704356, hrt := by decide, hc1 := Block76544.hc1975509, hpExp := Block76544.hpExp975509, ht := by decide },
  { original := ⟨76676, by norm_num⟩, p := 975553, hp := Block76544.hp975553, r := 397369, t := 880720, hrt := by decide, hc1 := Block76544.hc1975553, hpExp := Block76544.hpExp975553, ht := by decide },
  { original := ⟨76677, by norm_num⟩, p := 975581, hp := Block76544.hp975581, r := 196373, t := 205607, hrt := by decide, hc1 := Block76544.hc1975581, hpExp := Block76544.hpExp975581, ht := by decide },
  { original := ⟨76678, by norm_num⟩, p := 975581, hp := Block76544.hp975581, r := 541306, t := 97200, hrt := by decide, hc1 := Block76544.hc1975581, hpExp := Block76544.hpExp975581, ht := by decide },
  { original := ⟨76679, by norm_num⟩, p := 975581, hp := Block76544.hp975581, r := 750243, t := 672774, hrt := by decide, hc1 := Block76544.hc1975581, hpExp := Block76544.hpExp975581, ht := by decide },
  { original := ⟨76680, by norm_num⟩, p := 975599, hp := Block76544.hp975599, r := 273276, t := 908020, hrt := by decide, hc1 := Block76544.hc1975599, hpExp := Block76544.hpExp975599, ht := by decide },
  { original := ⟨76681, by norm_num⟩, p := 975619, hp := Block76544.hp975619, r := 578255, t := 466169, hrt := by decide, hc1 := Block76544.hc1975619, hpExp := Block76544.hpExp975619, ht := by decide },
  { original := ⟨76682, by norm_num⟩, p := 975649, hp := Block76544.hp975649, r := 468638, t := 561065, hrt := by decide, hc1 := Block76544.hc1975649, hpExp := Block76544.hpExp975649, ht := by decide },
  { original := ⟨76683, by norm_num⟩, p := 975671, hp := Block76544.hp975671, r := 470107, t := 256116, hrt := by decide, hc1 := Block76544.hc1975671, hpExp := Block76544.hpExp975671, ht := by decide },
  { original := ⟨76684, by norm_num⟩, p := 975671, hp := Block76544.hp975671, r := 652423, t := 225585, hrt := by decide, hc1 := Block76544.hc1975671, hpExp := Block76544.hpExp975671, ht := by decide },
  { original := ⟨76685, by norm_num⟩, p := 975671, hp := Block76544.hp975671, r := 807445, t := 493970, hrt := by decide, hc1 := Block76544.hc1975671, hpExp := Block76544.hpExp975671, ht := by decide },
  { original := ⟨76686, by norm_num⟩, p := 975691, hp := Block76544.hp975691, r := 91501, t := 239045, hrt := by decide, hc1 := Block76544.hc1975691, hpExp := Block76544.hpExp975691, ht := by decide },
  { original := ⟨76687, by norm_num⟩, p := 975731, hp := Block76544.hp975731, r := 193263, t := 776556, hrt := by decide, hc1 := Block76544.hc1975731, hpExp := Block76544.hpExp975731, ht := by decide },
  { original := ⟨76688, by norm_num⟩, p := 975739, hp := Block76544.hp975739, r := 76035, t := 897235, hrt := by decide, hc1 := Block76544.hc1975739, hpExp := Block76544.hpExp975739, ht := by decide },
  { original := ⟨76689, by norm_num⟩, p := 975743, hp := Block76544.hp975743, r := 667949, t := 678783, hrt := by decide, hc1 := Block76544.hc1975743, hpExp := Block76544.hpExp975743, ht := by decide },
  { original := ⟨76690, by norm_num⟩, p := 975797, hp := Block76544.hp975797, r := 69053, t := 431686, hrt := by decide, hc1 := Block76544.hc1975797, hpExp := Block76544.hpExp975797, ht := by decide },
  { original := ⟨76691, by norm_num⟩, p := 975797, hp := Block76544.hp975797, r := 403807, t := 17011, hrt := by decide, hc1 := Block76544.hc1975797, hpExp := Block76544.hpExp975797, ht := by decide },
  { original := ⟨76692, by norm_num⟩, p := 975797, hp := Block76544.hp975797, r := 659733, t := 527100, hrt := by decide, hc1 := Block76544.hc1975797, hpExp := Block76544.hpExp975797, ht := by decide },
  { original := ⟨76693, by norm_num⟩, p := 975811, hp := Block76544.hp975811, r := 263832, t := 267302, hrt := by decide, hc1 := Block76544.hc1975811, hpExp := Block76544.hpExp975811, ht := by decide },
  { original := ⟨76694, by norm_num⟩, p := 975811, hp := Block76544.hp975811, r := 315913, t := 264383, hrt := by decide, hc1 := Block76544.hc1975811, hpExp := Block76544.hpExp975811, ht := by decide },
  { original := ⟨76695, by norm_num⟩, p := 975811, hp := Block76544.hp975811, r := 752756, t := 444126, hrt := by decide, hc1 := Block76544.hc1975811, hpExp := Block76544.hpExp975811, ht := by decide },
  { original := ⟨76696, by norm_num⟩, p := 975827, hp := Block76544.hp975827, r := 52361, t := 507114, hrt := by decide, hc1 := Block76544.hc1975827, hpExp := Block76544.hpExp975827, ht := by decide },
  { original := ⟨76697, by norm_num⟩, p := 975847, hp := Block76544.hp975847, r := 375709, t := 351162, hrt := by decide, hc1 := Block76544.hc1975847, hpExp := Block76544.hpExp975847, ht := by decide },
  { original := ⟨76698, by norm_num⟩, p := 975857, hp := Block76544.hp975857, r := 378734, t := 733794, hrt := by decide, hc1 := Block76544.hc1975857, hpExp := Block76544.hpExp975857, ht := by decide },
  { original := ⟨76699, by norm_num⟩, p := 975899, hp := Block76544.hp975899, r := 309989, t := 114236, hrt := by decide, hc1 := Block76544.hc1975899, hpExp := Block76544.hpExp975899, ht := by decide },
  { original := ⟨76700, by norm_num⟩, p := 975899, hp := Block76544.hp975899, r := 326141, t := 964216, hrt := by decide, hc1 := Block76544.hc1975899, hpExp := Block76544.hpExp975899, ht := by decide },
  { original := ⟨76701, by norm_num⟩, p := 975899, hp := Block76544.hp975899, r := 833524, t := 873346, hrt := by decide, hc1 := Block76544.hc1975899, hpExp := Block76544.hpExp975899, ht := by decide },
  { original := ⟨76702, by norm_num⟩, p := 975901, hp := Block76544.hp975901, r := 92716, t := 579168, hrt := by decide, hc1 := Block76544.hc1975901, hpExp := Block76544.hpExp975901, ht := by decide },
  { original := ⟨76703, by norm_num⟩, p := 975901, hp := Block76544.hp975901, r := 481088, t := 439616, hrt := by decide, hc1 := Block76544.hc1975901, hpExp := Block76544.hpExp975901, ht := by decide },
  { original := ⟨76704, by norm_num⟩, p := 975901, hp := Block76544.hp975901, r := 628590, t := 933018, hrt := by decide, hc1 := Block76544.hc1975901, hpExp := Block76544.hpExp975901, ht := by decide },
  { original := ⟨76705, by norm_num⟩, p := 975941, hp := Block76544.hp975941, r := 66024, t := 594923, hrt := by decide, hc1 := Block76544.hc1975941, hpExp := Block76544.hpExp975941, ht := by decide },
  { original := ⟨76706, by norm_num⟩, p := 975941, hp := Block76544.hp975941, r := 276351, t := 194862, hrt := by decide, hc1 := Block76544.hc1975941, hpExp := Block76544.hpExp975941, ht := by decide },
  { original := ⟨76707, by norm_num⟩, p := 975941, hp := Block76544.hp975941, r := 851303, t := 186156, hrt := by decide, hc1 := Block76544.hc1975941, hpExp := Block76544.hpExp975941, ht := by decide },
  { original := ⟨76708, by norm_num⟩, p := 975943, hp := Block76544.hp975943, r := 537887, t := 800514, hrt := by decide, hc1 := Block76544.hc1975943, hpExp := Block76544.hpExp975943, ht := by decide },
  { original := ⟨76709, by norm_num⟩, p := 975967, hp := Block76544.hp975967, r := 486479, t := 330567, hrt := by decide, hc1 := Block76544.hc1975967, hpExp := Block76544.hpExp975967, ht := by decide },
  { original := ⟨76710, by norm_num⟩, p := 975977, hp := Block76544.hp975977, r := 748880, t := 98538, hrt := by decide, hc1 := Block76544.hc1975977, hpExp := Block76544.hpExp975977, ht := by decide },
  { original := ⟨76711, by norm_num⟩, p := 976009, hp := Block76544.hp976009, r := 517306, t := 743161, hrt := by decide, hc1 := Block76544.hc1976009, hpExp := Block76544.hpExp976009, ht := by decide },
  { original := ⟨76712, by norm_num⟩, p := 976013, hp := Block76544.hp976013, r := 219957, t := 43797, hrt := by decide, hc1 := Block76544.hc1976013, hpExp := Block76544.hpExp976013, ht := by decide },
  { original := ⟨76713, by norm_num⟩, p := 976033, hp := Block76544.hp976033, r := 4367, t := 822259, hrt := by decide, hc1 := Block76544.hc1976033, hpExp := Block76544.hpExp976033, ht := by decide },
  { original := ⟨76714, by norm_num⟩, p := 976039, hp := Block76544.hp976039, r := 863297, t := 221877, hrt := by decide, hc1 := Block76544.hc1976039, hpExp := Block76544.hpExp976039, ht := by decide },
  { original := ⟨76715, by norm_num⟩, p := 976091, hp := Block76544.hp976091, r := 79037, t := 87524, hrt := by decide, hc1 := Block76544.hc1976091, hpExp := Block76544.hpExp976091, ht := by decide },
  { original := ⟨76716, by norm_num⟩, p := 976091, hp := Block76544.hp976091, r := 106417, t := 616177, hrt := by decide, hc1 := Block76544.hc1976091, hpExp := Block76544.hpExp976091, ht := by decide },
  { original := ⟨76717, by norm_num⟩, p := 976091, hp := Block76544.hp976091, r := 517190, t := 272390, hrt := by decide, hc1 := Block76544.hc1976091, hpExp := Block76544.hpExp976091, ht := by decide },
  { original := ⟨76718, by norm_num⟩, p := 976103, hp := Block76544.hp976103, r := 947025, t := 639870, hrt := by decide, hc1 := Block76544.hc1976103, hpExp := Block76544.hpExp976103, ht := by decide },
  { original := ⟨76719, by norm_num⟩, p := 976109, hp := Block76544.hp976109, r := 725757, t := 662933, hrt := by decide, hc1 := Block76544.hc1976109, hpExp := Block76544.hpExp976109, ht := by decide },
  { original := ⟨76720, by norm_num⟩, p := 976117, hp := Block76544.hp976117, r := 8564, t := 735768, hrt := by decide, hc1 := Block76544.hc1976117, hpExp := Block76544.hpExp976117, ht := by decide },
  { original := ⟨76721, by norm_num⟩, p := 976127, hp := Block76544.hp976127, r := 97680, t := 882446, hrt := by decide, hc1 := Block76544.hc1976127, hpExp := Block76544.hpExp976127, ht := by decide },
  { original := ⟨76722, by norm_num⟩, p := 976147, hp := Block76544.hp976147, r := 905304, t := 421600, hrt := by decide, hc1 := Block76544.hc1976147, hpExp := Block76544.hpExp976147, ht := by decide },
  { original := ⟨76723, by norm_num⟩, p := 976177, hp := Block76544.hp976177, r := 139453, t := 827058, hrt := by decide, hc1 := Block76544.hc1976177, hpExp := Block76544.hpExp976177, ht := by decide },
  { original := ⟨76724, by norm_num⟩, p := 976177, hp := Block76544.hp976177, r := 417682, t := 624679, hrt := by decide, hc1 := Block76544.hc1976177, hpExp := Block76544.hpExp976177, ht := by decide },
  { original := ⟨76725, by norm_num⟩, p := 976177, hp := Block76544.hp976177, r := 478632, t := 500617, hrt := by decide, hc1 := Block76544.hc1976177, hpExp := Block76544.hpExp976177, ht := by decide },
  { original := ⟨76726, by norm_num⟩, p := 976187, hp := Block76544.hp976187, r := 261141, t := 141673, hrt := by decide, hc1 := Block76544.hc1976187, hpExp := Block76544.hpExp976187, ht := by decide },
  { original := ⟨76727, by norm_num⟩, p := 976193, hp := Block76544.hp976193, r := 312995, t := 457880, hrt := by decide, hc1 := Block76544.hc1976193, hpExp := Block76544.hpExp976193, ht := by decide },
  { original := ⟨76728, by norm_num⟩, p := 976193, hp := Block76544.hp976193, r := 493757, t := 761074, hrt := by decide, hc1 := Block76544.hc1976193, hpExp := Block76544.hpExp976193, ht := by decide },
  { original := ⟨76729, by norm_num⟩, p := 976193, hp := Block76544.hp976193, r := 550171, t := 733432, hrt := by decide, hc1 := Block76544.hc1976193, hpExp := Block76544.hpExp976193, ht := by decide },
  { original := ⟨76730, by norm_num⟩, p := 976211, hp := Block76544.hp976211, r := 550295, t := 367812, hrt := by decide, hc1 := Block76544.hc1976211, hpExp := Block76544.hpExp976211, ht := by decide },
  { original := ⟨76731, by norm_num⟩, p := 976211, hp := Block76544.hp976211, r := 740646, t := 196745, hrt := by decide, hc1 := Block76544.hc1976211, hpExp := Block76544.hpExp976211, ht := by decide },
  { original := ⟨76732, by norm_num⟩, p := 976211, hp := Block76544.hp976211, r := 969783, t := 411654, hrt := by decide, hc1 := Block76544.hc1976211, hpExp := Block76544.hpExp976211, ht := by decide },
  { original := ⟨76733, by norm_num⟩, p := 976271, hp := Block76544.hp976271, r := 135296, t := 787982, hrt := by decide, hc1 := Block76544.hc1976271, hpExp := Block76544.hpExp976271, ht := by decide },
  { original := ⟨76734, by norm_num⟩, p := 976301, hp := Block76544.hp976301, r := 83484, t := 67793, hrt := by decide, hc1 := Block76544.hc1976301, hpExp := Block76544.hpExp976301, ht := by decide },
  { original := ⟨76735, by norm_num⟩, p := 976301, hp := Block76544.hp976301, r := 451496, t := 870147, hrt := by decide, hc1 := Block76544.hc1976301, hpExp := Block76544.hpExp976301, ht := by decide },
  { original := ⟨76736, by norm_num⟩, p := 976301, hp := Block76544.hp976301, r := 453779, t := 38361, hrt := by decide, hc1 := Block76544.hc1976301, hpExp := Block76544.hpExp976301, ht := by decide },
  { original := ⟨76737, by norm_num⟩, p := 976303, hp := Block76544.hp976303, r := 263406, t := 881901, hrt := by decide, hc1 := Block76544.hc1976303, hpExp := Block76544.hpExp976303, ht := by decide },
  { original := ⟨76738, by norm_num⟩, p := 976351, hp := Block76544.hp976351, r := 58234, t := 418092, hrt := by decide, hc1 := Block76544.hc1976351, hpExp := Block76544.hpExp976351, ht := by decide },
  { original := ⟨76739, by norm_num⟩, p := 976369, hp := Block76544.hp976369, r := 131673, t := 719152, hrt := by decide, hc1 := Block76544.hc1976369, hpExp := Block76544.hpExp976369, ht := by decide },
  { original := ⟨76740, by norm_num⟩, p := 976369, hp := Block76544.hp976369, r := 565913, t := 828633, hrt := by decide, hc1 := Block76544.hc1976369, hpExp := Block76544.hpExp976369, ht := by decide },
  { original := ⟨76741, by norm_num⟩, p := 976369, hp := Block76544.hp976369, r := 857442, t := 404953, hrt := by decide, hc1 := Block76544.hc1976369, hpExp := Block76544.hpExp976369, ht := by decide },
  { original := ⟨76742, by norm_num⟩, p := 976403, hp := Block76544.hp976403, r := 667590, t := 838413, hrt := by decide, hc1 := Block76544.hc1976403, hpExp := Block76544.hpExp976403, ht := by decide },
  { original := ⟨76743, by norm_num⟩, p := 976439, hp := Block76544.hp976439, r := 770761, t := 929594, hrt := by decide, hc1 := Block76544.hc1976439, hpExp := Block76544.hpExp976439, ht := by decide },
  { original := ⟨76744, by norm_num⟩, p := 976447, hp := Block76544.hp976447, r := 145691, t := 50103, hrt := by decide, hc1 := Block76544.hc1976447, hpExp := Block76544.hpExp976447, ht := by decide },
  { original := ⟨76745, by norm_num⟩, p := 976453, hp := Block76544.hp976453, r := 311284, t := 288001, hrt := by decide, hc1 := Block76544.hc1976453, hpExp := Block76544.hpExp976453, ht := by decide },
  { original := ⟨76746, by norm_num⟩, p := 976453, hp := Block76544.hp976453, r := 636924, t := 209035, hrt := by decide, hc1 := Block76544.hc1976453, hpExp := Block76544.hpExp976453, ht := by decide },
  { original := ⟨76747, by norm_num⟩, p := 976453, hp := Block76544.hp976453, r := 808601, t := 479417, hrt := by decide, hc1 := Block76544.hc1976453, hpExp := Block76544.hpExp976453, ht := by decide },
  { original := ⟨76748, by norm_num⟩, p := 976457, hp := Block76544.hp976457, r := 183968, t := 931492, hrt := by decide, hc1 := Block76544.hc1976457, hpExp := Block76544.hpExp976457, ht := by decide },
  { original := ⟨76749, by norm_num⟩, p := 976483, hp := Block76544.hp976483, r := 528476, t := 786268, hrt := by decide, hc1 := Block76544.hc1976483, hpExp := Block76544.hpExp976483, ht := by decide },
  { original := ⟨76750, by norm_num⟩, p := 976489, hp := Block76544.hp976489, r := 229459, t := 798613, hrt := by decide, hc1 := Block76544.hc1976489, hpExp := Block76544.hpExp976489, ht := by decide },
  { original := ⟨76751, by norm_num⟩, p := 976501, hp := Block76544.hp976501, r := 209499, t := 79858, hrt := by decide, hc1 := Block76544.hc1976501, hpExp := Block76544.hpExp976501, ht := by decide },
  { original := ⟨76752, by norm_num⟩, p := 976501, hp := Block76544.hp976501, r := 291247, t := 523106, hrt := by decide, hc1 := Block76544.hc1976501, hpExp := Block76544.hpExp976501, ht := by decide },
  { original := ⟨76753, by norm_num⟩, p := 976501, hp := Block76544.hp976501, r := 546896, t := 373537, hrt := by decide, hc1 := Block76544.hc1976501, hpExp := Block76544.hpExp976501, ht := by decide },
  { original := ⟨76754, by norm_num⟩, p := 976561, hp := Block76544.hp976561, r := 578781, t := 405378, hrt := by decide, hc1 := Block76544.hc1976561, hpExp := Block76544.hpExp976561, ht := by decide },
  { original := ⟨76755, by norm_num⟩, p := 976601, hp := Block76544.hp976601, r := 87192, t := 283732, hrt := by decide, hc1 := Block76544.hc1976601, hpExp := Block76544.hpExp976601, ht := by decide },
  { original := ⟨76756, by norm_num⟩, p := 976621, hp := Block76544.hp976621, r := 464022, t := 60825, hrt := by decide, hc1 := Block76544.hc1976621, hpExp := Block76544.hpExp976621, ht := by decide },
  { original := ⟨76757, by norm_num⟩, p := 976637, hp := Block76544.hp976637, r := 316461, t := 95718, hrt := by decide, hc1 := Block76544.hc1976637, hpExp := Block76544.hpExp976637, ht := by decide },
  { original := ⟨76758, by norm_num⟩, p := 976637, hp := Block76544.hp976637, r := 525765, t := 607946, hrt := by decide, hc1 := Block76544.hc1976637, hpExp := Block76544.hpExp976637, ht := by decide },
  { original := ⟨76759, by norm_num⟩, p := 976637, hp := Block76544.hp976637, r := 833901, t := 272973, hrt := by decide, hc1 := Block76544.hc1976637, hpExp := Block76544.hpExp976637, ht := by decide },
  { original := ⟨76760, by norm_num⟩, p := 976643, hp := Block76544.hp976643, r := 277321, t := 330999, hrt := by decide, hc1 := Block76544.hc1976643, hpExp := Block76544.hpExp976643, ht := by decide },
  { original := ⟨76761, by norm_num⟩, p := 976669, hp := Block76544.hp976669, r := 501030, t := 326310, hrt := by decide, hc1 := Block76544.hc1976669, hpExp := Block76544.hpExp976669, ht := by decide },
  { original := ⟨76762, by norm_num⟩, p := 976669, hp := Block76544.hp976669, r := 552453, t := 848133, hrt := by decide, hc1 := Block76544.hc1976669, hpExp := Block76544.hpExp976669, ht := by decide },
  { original := ⟨76763, by norm_num⟩, p := 976669, hp := Block76544.hp976669, r := 787168, t := 778895, hrt := by decide, hc1 := Block76544.hc1976669, hpExp := Block76544.hpExp976669, ht := by decide },
  { original := ⟨76764, by norm_num⟩, p := 976699, hp := Block76544.hp976699, r := 258403, t := 925007, hrt := by decide, hc1 := Block76544.hc1976699, hpExp := Block76544.hpExp976699, ht := by decide },
  { original := ⟨76765, by norm_num⟩, p := 976699, hp := Block76544.hp976699, r := 393912, t := 921986, hrt := by decide, hc1 := Block76544.hc1976699, hpExp := Block76544.hpExp976699, ht := by decide },
  { original := ⟨76766, by norm_num⟩, p := 976699, hp := Block76544.hp976699, r := 412080, t := 106405, hrt := by decide, hc1 := Block76544.hc1976699, hpExp := Block76544.hpExp976699, ht := by decide },
  { original := ⟨76767, by norm_num⟩, p := 976709, hp := Block76544.hp976709, r := 635865, t := 239095, hrt := by decide, hc1 := Block76544.hc1976709, hpExp := Block76544.hpExp976709, ht := by decide },
  { original := ⟨76768, by norm_num⟩, p := 976721, hp := Block76544.hp976721, r := 56565, t := 536273, hrt := by decide, hc1 := Block76544.hc1976721, hpExp := Block76544.hpExp976721, ht := by decide },
  { original := ⟨76769, by norm_num⟩, p := 976727, hp := Block76544.hp976727, r := 86975, t := 562394, hrt := by decide, hc1 := Block76544.hc1976727, hpExp := Block76544.hpExp976727, ht := by decide },
  { original := ⟨76770, by norm_num⟩, p := 976777, hp := Block76544.hp976777, r := 770256, t := 693802, hrt := by decide, hc1 := Block76544.hc1976777, hpExp := Block76544.hpExp976777, ht := by decide },
  { original := ⟨76771, by norm_num⟩, p := 976823, hp := Block76544.hp976823, r := 37049, t := 275372, hrt := by decide, hc1 := Block76544.hc1976823, hpExp := Block76544.hpExp976823, ht := by decide },
  { original := ⟨76772, by norm_num⟩, p := 976849, hp := Block76544.hp976849, r := 657277, t := 675381, hrt := by decide, hc1 := Block76544.hc1976849, hpExp := Block76544.hpExp976849, ht := by decide },
  { original := ⟨76773, by norm_num⟩, p := 976909, hp := Block76544.hp976909, r := 894064, t := 534847, hrt := by decide, hc1 := Block76544.hc1976909, hpExp := Block76544.hpExp976909, ht := by decide },
  { original := ⟨76774, by norm_num⟩, p := 976933, hp := Block76544.hp976933, r := 611388, t := 279915, hrt := by decide, hc1 := Block76544.hc1976933, hpExp := Block76544.hpExp976933, ht := by decide },
  { original := ⟨76775, by norm_num⟩, p := 976951, hp := Block76544.hp976951, r := 237310, t := 63883, hrt := by decide, hc1 := Block76544.hc1976951, hpExp := Block76544.hpExp976951, ht := by decide },
  { original := ⟨76776, by norm_num⟩, p := 976951, hp := Block76544.hp976951, r := 543859, t := 655175, hrt := by decide, hc1 := Block76544.hc1976951, hpExp := Block76544.hpExp976951, ht := by decide },
  { original := ⟨76777, by norm_num⟩, p := 976951, hp := Block76544.hp976951, r := 949816, t := 257893, hrt := by decide, hc1 := Block76544.hc1976951, hpExp := Block76544.hpExp976951, ht := by decide },
  { original := ⟨76778, by norm_num⟩, p := 976957, hp := Block76544.hp976957, r := 200691, t := 427082, hrt := by decide, hc1 := Block76544.hc1976957, hpExp := Block76544.hpExp976957, ht := by decide },
  { original := ⟨76779, by norm_num⟩, p := 976991, hp := Block76544.hp976991, r := 310214, t := 91353, hrt := by decide, hc1 := Block76544.hc1976991, hpExp := Block76544.hpExp976991, ht := by decide },
  { original := ⟨76780, by norm_num⟩, p := 977021, hp := Block76544.hp977021, r := 16604, t := 570497, hrt := by decide, hc1 := Block76544.hc1977021, hpExp := Block76544.hpExp977021, ht := by decide },
  { original := ⟨76781, by norm_num⟩, p := 977021, hp := Block76544.hp977021, r := 30152, t := 58310, hrt := by decide, hc1 := Block76544.hc1977021, hpExp := Block76544.hpExp977021, ht := by decide },
  { original := ⟨76782, by norm_num⟩, p := 977021, hp := Block76544.hp977021, r := 817084, t := 348214, hrt := by decide, hc1 := Block76544.hc1977021, hpExp := Block76544.hpExp977021, ht := by decide },
  { original := ⟨76783, by norm_num⟩, p := 977023, hp := Block76544.hp977023, r := 503904, t := 843330, hrt := by decide, hc1 := Block76544.hc1977023, hpExp := Block76544.hpExp977023, ht := by decide },
  { original := ⟨76784, by norm_num⟩, p := 977047, hp := Block76544.hp977047, r := 687914, t := 568411, hrt := by decide, hc1 := Block76544.hc1977047, hpExp := Block76544.hpExp977047, ht := by decide },
  { original := ⟨76785, by norm_num⟩, p := 977069, hp := Block76544.hp977069, r := 172595, t := 319044, hrt := by decide, hc1 := Block76544.hc1977069, hpExp := Block76544.hpExp977069, ht := by decide },
  { original := ⟨76786, by norm_num⟩, p := 977069, hp := Block76544.hp977069, r := 508111, t := 139465, hrt := by decide, hc1 := Block76544.hc1977069, hpExp := Block76544.hpExp977069, ht := by decide },
  { original := ⟨76787, by norm_num⟩, p := 977069, hp := Block76544.hp977069, r := 842962, t := 518560, hrt := by decide, hc1 := Block76544.hc1977069, hpExp := Block76544.hpExp977069, ht := by decide },
  { original := ⟨76788, by norm_num⟩, p := 977087, hp := Block76544.hp977087, r := 234218, t := 457908, hrt := by decide, hc1 := Block76544.hc1977087, hpExp := Block76544.hpExp977087, ht := by decide },
  { original := ⟨76789, by norm_num⟩, p := 977087, hp := Block76544.hp977087, r := 325169, t := 202041, hrt := by decide, hc1 := Block76544.hc1977087, hpExp := Block76544.hpExp977087, ht := by decide },
  { original := ⟨76790, by norm_num⟩, p := 977087, hp := Block76544.hp977087, r := 429097, t := 317138, hrt := by decide, hc1 := Block76544.hc1977087, hpExp := Block76544.hpExp977087, ht := by decide },
  { original := ⟨76791, by norm_num⟩, p := 977147, hp := Block76544.hp977147, r := 222492, t := 355105, hrt := by decide, hc1 := Block76544.hc1977147, hpExp := Block76544.hpExp977147, ht := by decide },
  { original := ⟨76792, by norm_num⟩, p := 977167, hp := Block76544.hp977167, r := 365644, t := 591094, hrt := by decide, hc1 := Block76544.hc1977167, hpExp := Block76544.hpExp977167, ht := by decide },
  { original := ⟨76793, by norm_num⟩, p := 977191, hp := Block76544.hp977191, r := 103659, t := 844115, hrt := by decide, hc1 := Block76544.hc1977191, hpExp := Block76544.hpExp977191, ht := by decide },
  { original := ⟨76794, by norm_num⟩, p := 977191, hp := Block76544.hp977191, r := 466069, t := 57214, hrt := by decide, hc1 := Block76544.hc1977191, hpExp := Block76544.hpExp977191, ht := by decide },
  { original := ⟨76795, by norm_num⟩, p := 977191, hp := Block76544.hp977191, r := 466151, t := 75862, hrt := by decide, hc1 := Block76544.hc1977191, hpExp := Block76544.hpExp977191, ht := by decide },
  { original := ⟨76796, by norm_num⟩, p := 977203, hp := Block76544.hp977203, r := 552184, t := 440925, hrt := by decide, hc1 := Block76544.hc1977203, hpExp := Block76544.hpExp977203, ht := by decide },
  { original := ⟨76797, by norm_num⟩, p := 977209, hp := Block76544.hp977209, r := 170148, t := 810971, hrt := by decide, hc1 := Block76544.hc1977209, hpExp := Block76544.hpExp977209, ht := by decide },
  { original := ⟨76798, by norm_num⟩, p := 977233, hp := Block76544.hp977233, r := 394348, t := 486747, hrt := by decide, hc1 := Block76544.hc1977233, hpExp := Block76544.hpExp977233, ht := by decide },
  { original := ⟨76799, by norm_num⟩, p := 977239, hp := Block76544.hp977239, r := 929996, t := 259702, hrt := by decide, hc1 := Block76544.hc1977239, hpExp := Block76544.hpExp977239, ht := by decide },
  { original := ⟨76800, by norm_num⟩, p := 977323, hp := Block76544.hp977323, r := 98771, t := 578111, hrt := by decide, hc1 := Block76544.hc1977323, hpExp := Block76544.hpExp977323, ht := by decide },
  { original := ⟨76801, by norm_num⟩, p := 977351, hp := Block76544.hp977351, r := 585804, t := 474576, hrt := by decide, hc1 := Block76544.hc1977351, hpExp := Block76544.hpExp977351, ht := by decide },
  { original := ⟨76802, by norm_num⟩, p := 977351, hp := Block76544.hp977351, r := 712799, t := 384610, hrt := by decide, hc1 := Block76544.hc1977351, hpExp := Block76544.hpExp977351, ht := by decide },
  { original := ⟨76803, by norm_num⟩, p := 977351, hp := Block76544.hp977351, r := 717539, t := 118165, hrt := by decide, hc1 := Block76544.hc1977351, hpExp := Block76544.hpExp977351, ht := by decide },
  { original := ⟨76804, by norm_num⟩, p := 977357, hp := Block76544.hp977357, r := 884872, t := 167413, hrt := by decide, hc1 := Block76544.hc1977357, hpExp := Block76544.hpExp977357, ht := by decide },
  { original := ⟨76805, by norm_num⟩, p := 977359, hp := Block76544.hp977359, r := 569198, t := 389722, hrt := by decide, hc1 := Block76544.hc1977359, hpExp := Block76544.hpExp977359, ht := by decide },
  { original := ⟨76806, by norm_num⟩, p := 977363, hp := Block76544.hp977363, r := 261314, t := 254790, hrt := by decide, hc1 := Block76544.hc1977363, hpExp := Block76544.hpExp977363, ht := by decide },
  { original := ⟨76807, by norm_num⟩, p := 977411, hp := Block76544.hp977411, r := 151636, t := 340518, hrt := by decide, hc1 := Block76544.hc1977411, hpExp := Block76544.hpExp977411, ht := by decide },
  { original := ⟨76808, by norm_num⟩, p := 977411, hp := Block76544.hp977411, r := 291655, t := 457697, hrt := by decide, hc1 := Block76544.hc1977411, hpExp := Block76544.hpExp977411, ht := by decide },
  { original := ⟨76809, by norm_num⟩, p := 977411, hp := Block76544.hp977411, r := 653640, t := 179196, hrt := by decide, hc1 := Block76544.hc1977411, hpExp := Block76544.hpExp977411, ht := by decide },
  { original := ⟨76810, by norm_num⟩, p := 977413, hp := Block76544.hp977413, r := 117964, t := 290593, hrt := by decide, hc1 := Block76544.hc1977413, hpExp := Block76544.hpExp977413, ht := by decide },
  { original := ⟨76811, by norm_num⟩, p := 977413, hp := Block76544.hp977413, r := 246535, t := 531924, hrt := by decide, hc1 := Block76544.hc1977413, hpExp := Block76544.hpExp977413, ht := by decide },
  { original := ⟨76812, by norm_num⟩, p := 977413, hp := Block76544.hp977413, r := 524606, t := 154896, hrt := by decide, hc1 := Block76544.hc1977413, hpExp := Block76544.hpExp977413, ht := by decide },
  { original := ⟨76813, by norm_num⟩, p := 977437, hp := Block76544.hp977437, r := 498720, t := 977293, hrt := by decide, hc1 := Block76544.hc1977437, hpExp := Block76544.hpExp977437, ht := by decide },
  { original := ⟨76814, by norm_num⟩, p := 977447, hp := Block76544.hp977447, r := 880949, t := 553764, hrt := by decide, hc1 := Block76544.hc1977447, hpExp := Block76544.hpExp977447, ht := by decide },
  { original := ⟨76815, by norm_num⟩, p := 977507, hp := Block76544.hp977507, r := 32195, t := 884803, hrt := by decide, hc1 := Block76544.hc1977507, hpExp := Block76544.hpExp977507, ht := by decide },
  { original := ⟨76816, by norm_num⟩, p := 977507, hp := Block76544.hp977507, r := 333659, t := 629206, hrt := by decide, hc1 := Block76544.hc1977507, hpExp := Block76544.hpExp977507, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime76544 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert76544 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert76544_original : CertSeq 76544 cert76544 := by intro i; fin_cases i <;> rfl

theorem cert76544_rawRoot (i : Fin 256) : rawEval (cert76544 i).p (cert76544 i).r = 0 := by
  exact cert_rawRoot (cert76544 i)

@[simp] theorem prime76544_absNorm (i : Fin 256) :
    (prime76544 i).asIdeal.absNorm = (cert76544 i).p := by
  simp [prime76544]

@[simp] theorem prime76544_inertiaDeg (i : Fin 256) :
    (prime76544 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime76544]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert76544_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert76544_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime76544_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime76544_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
