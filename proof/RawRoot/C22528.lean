import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block22528
theorem hp255989 : Nat.Prime 255989 := by norm_num
theorem hc1255989 : (K28Cubic.c1 : ZMod 255989) ≠ 0 := by decide
theorem hpExp255989 : ¬ 255989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 255989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256019 : Nat.Prime 256019 := by norm_num
theorem hc1256019 : (K28Cubic.c1 : ZMod 256019) ≠ 0 := by decide
theorem hpExp256019 : ¬ 256019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256031 : Nat.Prime 256031 := by norm_num
theorem hc1256031 : (K28Cubic.c1 : ZMod 256031) ≠ 0 := by decide
theorem hpExp256031 : ¬ 256031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256033 : Nat.Prime 256033 := by norm_num
theorem hc1256033 : (K28Cubic.c1 : ZMod 256033) ≠ 0 := by decide
theorem hpExp256033 : ¬ 256033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256049 : Nat.Prime 256049 := by norm_num
theorem hc1256049 : (K28Cubic.c1 : ZMod 256049) ≠ 0 := by decide
theorem hpExp256049 : ¬ 256049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256093 : Nat.Prime 256093 := by norm_num
theorem hc1256093 : (K28Cubic.c1 : ZMod 256093) ≠ 0 := by decide
theorem hpExp256093 : ¬ 256093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256117 : Nat.Prime 256117 := by norm_num
theorem hc1256117 : (K28Cubic.c1 : ZMod 256117) ≠ 0 := by decide
theorem hpExp256117 : ¬ 256117 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256117 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256121 : Nat.Prime 256121 := by norm_num
theorem hc1256121 : (K28Cubic.c1 : ZMod 256121) ≠ 0 := by decide
theorem hpExp256121 : ¬ 256121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256129 : Nat.Prime 256129 := by norm_num
theorem hc1256129 : (K28Cubic.c1 : ZMod 256129) ≠ 0 := by decide
theorem hpExp256129 : ¬ 256129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256133 : Nat.Prime 256133 := by norm_num
theorem hc1256133 : (K28Cubic.c1 : ZMod 256133) ≠ 0 := by decide
theorem hpExp256133 : ¬ 256133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256147 : Nat.Prime 256147 := by norm_num
theorem hc1256147 : (K28Cubic.c1 : ZMod 256147) ≠ 0 := by decide
theorem hpExp256147 : ¬ 256147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256163 : Nat.Prime 256163 := by norm_num
theorem hc1256163 : (K28Cubic.c1 : ZMod 256163) ≠ 0 := by decide
theorem hpExp256163 : ¬ 256163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256181 : Nat.Prime 256181 := by norm_num
theorem hc1256181 : (K28Cubic.c1 : ZMod 256181) ≠ 0 := by decide
theorem hpExp256181 : ¬ 256181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256187 : Nat.Prime 256187 := by norm_num
theorem hc1256187 : (K28Cubic.c1 : ZMod 256187) ≠ 0 := by decide
theorem hpExp256187 : ¬ 256187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256189 : Nat.Prime 256189 := by norm_num
theorem hc1256189 : (K28Cubic.c1 : ZMod 256189) ≠ 0 := by decide
theorem hpExp256189 : ¬ 256189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256199 : Nat.Prime 256199 := by norm_num
theorem hc1256199 : (K28Cubic.c1 : ZMod 256199) ≠ 0 := by decide
theorem hpExp256199 : ¬ 256199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256211 : Nat.Prime 256211 := by norm_num
theorem hc1256211 : (K28Cubic.c1 : ZMod 256211) ≠ 0 := by decide
theorem hpExp256211 : ¬ 256211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256307 : Nat.Prime 256307 := by norm_num
theorem hc1256307 : (K28Cubic.c1 : ZMod 256307) ≠ 0 := by decide
theorem hpExp256307 : ¬ 256307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256313 : Nat.Prime 256313 := by norm_num
theorem hc1256313 : (K28Cubic.c1 : ZMod 256313) ≠ 0 := by decide
theorem hpExp256313 : ¬ 256313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256337 : Nat.Prime 256337 := by norm_num
theorem hc1256337 : (K28Cubic.c1 : ZMod 256337) ≠ 0 := by decide
theorem hpExp256337 : ¬ 256337 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256337 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256369 : Nat.Prime 256369 := by norm_num
theorem hc1256369 : (K28Cubic.c1 : ZMod 256369) ≠ 0 := by decide
theorem hpExp256369 : ¬ 256369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256391 : Nat.Prime 256391 := by norm_num
theorem hc1256391 : (K28Cubic.c1 : ZMod 256391) ≠ 0 := by decide
theorem hpExp256391 : ¬ 256391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256393 : Nat.Prime 256393 := by norm_num
theorem hc1256393 : (K28Cubic.c1 : ZMod 256393) ≠ 0 := by decide
theorem hpExp256393 : ¬ 256393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256441 : Nat.Prime 256441 := by norm_num
theorem hc1256441 : (K28Cubic.c1 : ZMod 256441) ≠ 0 := by decide
theorem hpExp256441 : ¬ 256441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256469 : Nat.Prime 256469 := by norm_num
theorem hc1256469 : (K28Cubic.c1 : ZMod 256469) ≠ 0 := by decide
theorem hpExp256469 : ¬ 256469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256471 : Nat.Prime 256471 := by norm_num
theorem hc1256471 : (K28Cubic.c1 : ZMod 256471) ≠ 0 := by decide
theorem hpExp256471 : ¬ 256471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256483 : Nat.Prime 256483 := by norm_num
theorem hc1256483 : (K28Cubic.c1 : ZMod 256483) ≠ 0 := by decide
theorem hpExp256483 : ¬ 256483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256499 : Nat.Prime 256499 := by norm_num
theorem hc1256499 : (K28Cubic.c1 : ZMod 256499) ≠ 0 := by decide
theorem hpExp256499 : ¬ 256499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256541 : Nat.Prime 256541 := by norm_num
theorem hc1256541 : (K28Cubic.c1 : ZMod 256541) ≠ 0 := by decide
theorem hpExp256541 : ¬ 256541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256567 : Nat.Prime 256567 := by norm_num
theorem hc1256567 : (K28Cubic.c1 : ZMod 256567) ≠ 0 := by decide
theorem hpExp256567 : ¬ 256567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256577 : Nat.Prime 256577 := by norm_num
theorem hc1256577 : (K28Cubic.c1 : ZMod 256577) ≠ 0 := by decide
theorem hpExp256577 : ¬ 256577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256579 : Nat.Prime 256579 := by norm_num
theorem hc1256579 : (K28Cubic.c1 : ZMod 256579) ≠ 0 := by decide
theorem hpExp256579 : ¬ 256579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256609 : Nat.Prime 256609 := by norm_num
theorem hc1256609 : (K28Cubic.c1 : ZMod 256609) ≠ 0 := by decide
theorem hpExp256609 : ¬ 256609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256643 : Nat.Prime 256643 := by norm_num
theorem hc1256643 : (K28Cubic.c1 : ZMod 256643) ≠ 0 := by decide
theorem hpExp256643 : ¬ 256643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256661 : Nat.Prime 256661 := by norm_num
theorem hc1256661 : (K28Cubic.c1 : ZMod 256661) ≠ 0 := by decide
theorem hpExp256661 : ¬ 256661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256721 : Nat.Prime 256721 := by norm_num
theorem hc1256721 : (K28Cubic.c1 : ZMod 256721) ≠ 0 := by decide
theorem hpExp256721 : ¬ 256721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256723 : Nat.Prime 256723 := by norm_num
theorem hc1256723 : (K28Cubic.c1 : ZMod 256723) ≠ 0 := by decide
theorem hpExp256723 : ¬ 256723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256757 : Nat.Prime 256757 := by norm_num
theorem hc1256757 : (K28Cubic.c1 : ZMod 256757) ≠ 0 := by decide
theorem hpExp256757 : ¬ 256757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256771 : Nat.Prime 256771 := by norm_num
theorem hc1256771 : (K28Cubic.c1 : ZMod 256771) ≠ 0 := by decide
theorem hpExp256771 : ¬ 256771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256801 : Nat.Prime 256801 := by norm_num
theorem hc1256801 : (K28Cubic.c1 : ZMod 256801) ≠ 0 := by decide
theorem hpExp256801 : ¬ 256801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256813 : Nat.Prime 256813 := by norm_num
theorem hc1256813 : (K28Cubic.c1 : ZMod 256813) ≠ 0 := by decide
theorem hpExp256813 : ¬ 256813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256831 : Nat.Prime 256831 := by norm_num
theorem hc1256831 : (K28Cubic.c1 : ZMod 256831) ≠ 0 := by decide
theorem hpExp256831 : ¬ 256831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256877 : Nat.Prime 256877 := by norm_num
theorem hc1256877 : (K28Cubic.c1 : ZMod 256877) ≠ 0 := by decide
theorem hpExp256877 : ¬ 256877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256889 : Nat.Prime 256889 := by norm_num
theorem hc1256889 : (K28Cubic.c1 : ZMod 256889) ≠ 0 := by decide
theorem hpExp256889 : ¬ 256889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256901 : Nat.Prime 256901 := by norm_num
theorem hc1256901 : (K28Cubic.c1 : ZMod 256901) ≠ 0 := by decide
theorem hpExp256901 : ¬ 256901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256931 : Nat.Prime 256931 := by norm_num
theorem hc1256931 : (K28Cubic.c1 : ZMod 256931) ≠ 0 := by decide
theorem hpExp256931 : ¬ 256931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256957 : Nat.Prime 256957 := by norm_num
theorem hc1256957 : (K28Cubic.c1 : ZMod 256957) ≠ 0 := by decide
theorem hpExp256957 : ¬ 256957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp256981 : Nat.Prime 256981 := by norm_num
theorem hc1256981 : (K28Cubic.c1 : ZMod 256981) ≠ 0 := by decide
theorem hpExp256981 : ¬ 256981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 256981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257003 : Nat.Prime 257003 := by norm_num
theorem hc1257003 : (K28Cubic.c1 : ZMod 257003) ≠ 0 := by decide
theorem hpExp257003 : ¬ 257003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257017 : Nat.Prime 257017 := by norm_num
theorem hc1257017 : (K28Cubic.c1 : ZMod 257017) ≠ 0 := by decide
theorem hpExp257017 : ¬ 257017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257053 : Nat.Prime 257053 := by norm_num
theorem hc1257053 : (K28Cubic.c1 : ZMod 257053) ≠ 0 := by decide
theorem hpExp257053 : ¬ 257053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257069 : Nat.Prime 257069 := by norm_num
theorem hc1257069 : (K28Cubic.c1 : ZMod 257069) ≠ 0 := by decide
theorem hpExp257069 : ¬ 257069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257093 : Nat.Prime 257093 := by norm_num
theorem hc1257093 : (K28Cubic.c1 : ZMod 257093) ≠ 0 := by decide
theorem hpExp257093 : ¬ 257093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257099 : Nat.Prime 257099 := by norm_num
theorem hc1257099 : (K28Cubic.c1 : ZMod 257099) ≠ 0 := by decide
theorem hpExp257099 : ¬ 257099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257107 : Nat.Prime 257107 := by norm_num
theorem hc1257107 : (K28Cubic.c1 : ZMod 257107) ≠ 0 := by decide
theorem hpExp257107 : ¬ 257107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257123 : Nat.Prime 257123 := by norm_num
theorem hc1257123 : (K28Cubic.c1 : ZMod 257123) ≠ 0 := by decide
theorem hpExp257123 : ¬ 257123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257141 : Nat.Prime 257141 := by norm_num
theorem hc1257141 : (K28Cubic.c1 : ZMod 257141) ≠ 0 := by decide
theorem hpExp257141 : ¬ 257141 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257141 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257189 : Nat.Prime 257189 := by norm_num
theorem hc1257189 : (K28Cubic.c1 : ZMod 257189) ≠ 0 := by decide
theorem hpExp257189 : ¬ 257189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257219 : Nat.Prime 257219 := by norm_num
theorem hc1257219 : (K28Cubic.c1 : ZMod 257219) ≠ 0 := by decide
theorem hpExp257219 : ¬ 257219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257221 : Nat.Prime 257221 := by norm_num
theorem hc1257221 : (K28Cubic.c1 : ZMod 257221) ≠ 0 := by decide
theorem hpExp257221 : ¬ 257221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257239 : Nat.Prime 257239 := by norm_num
theorem hc1257239 : (K28Cubic.c1 : ZMod 257239) ≠ 0 := by decide
theorem hpExp257239 : ¬ 257239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257249 : Nat.Prime 257249 := by norm_num
theorem hc1257249 : (K28Cubic.c1 : ZMod 257249) ≠ 0 := by decide
theorem hpExp257249 : ¬ 257249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257263 : Nat.Prime 257263 := by norm_num
theorem hc1257263 : (K28Cubic.c1 : ZMod 257263) ≠ 0 := by decide
theorem hpExp257263 : ¬ 257263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257293 : Nat.Prime 257293 := by norm_num
theorem hc1257293 : (K28Cubic.c1 : ZMod 257293) ≠ 0 := by decide
theorem hpExp257293 : ¬ 257293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257297 : Nat.Prime 257297 := by norm_num
theorem hc1257297 : (K28Cubic.c1 : ZMod 257297) ≠ 0 := by decide
theorem hpExp257297 : ¬ 257297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257311 : Nat.Prime 257311 := by norm_num
theorem hc1257311 : (K28Cubic.c1 : ZMod 257311) ≠ 0 := by decide
theorem hpExp257311 : ¬ 257311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257321 : Nat.Prime 257321 := by norm_num
theorem hc1257321 : (K28Cubic.c1 : ZMod 257321) ≠ 0 := by decide
theorem hpExp257321 : ¬ 257321 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257321 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257351 : Nat.Prime 257351 := by norm_num
theorem hc1257351 : (K28Cubic.c1 : ZMod 257351) ≠ 0 := by decide
theorem hpExp257351 : ¬ 257351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257353 : Nat.Prime 257353 := by norm_num
theorem hc1257353 : (K28Cubic.c1 : ZMod 257353) ≠ 0 := by decide
theorem hpExp257353 : ¬ 257353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257371 : Nat.Prime 257371 := by norm_num
theorem hc1257371 : (K28Cubic.c1 : ZMod 257371) ≠ 0 := by decide
theorem hpExp257371 : ¬ 257371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257399 : Nat.Prime 257399 := by norm_num
theorem hc1257399 : (K28Cubic.c1 : ZMod 257399) ≠ 0 := by decide
theorem hpExp257399 : ¬ 257399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257401 : Nat.Prime 257401 := by norm_num
theorem hc1257401 : (K28Cubic.c1 : ZMod 257401) ≠ 0 := by decide
theorem hpExp257401 : ¬ 257401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257407 : Nat.Prime 257407 := by norm_num
theorem hc1257407 : (K28Cubic.c1 : ZMod 257407) ≠ 0 := by decide
theorem hpExp257407 : ¬ 257407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257437 : Nat.Prime 257437 := by norm_num
theorem hc1257437 : (K28Cubic.c1 : ZMod 257437) ≠ 0 := by decide
theorem hpExp257437 : ¬ 257437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257443 : Nat.Prime 257443 := by norm_num
theorem hc1257443 : (K28Cubic.c1 : ZMod 257443) ≠ 0 := by decide
theorem hpExp257443 : ¬ 257443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257447 : Nat.Prime 257447 := by norm_num
theorem hc1257447 : (K28Cubic.c1 : ZMod 257447) ≠ 0 := by decide
theorem hpExp257447 : ¬ 257447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257459 : Nat.Prime 257459 := by norm_num
theorem hc1257459 : (K28Cubic.c1 : ZMod 257459) ≠ 0 := by decide
theorem hpExp257459 : ¬ 257459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257473 : Nat.Prime 257473 := by norm_num
theorem hc1257473 : (K28Cubic.c1 : ZMod 257473) ≠ 0 := by decide
theorem hpExp257473 : ¬ 257473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257497 : Nat.Prime 257497 := by norm_num
theorem hc1257497 : (K28Cubic.c1 : ZMod 257497) ≠ 0 := by decide
theorem hpExp257497 : ¬ 257497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257501 : Nat.Prime 257501 := by norm_num
theorem hc1257501 : (K28Cubic.c1 : ZMod 257501) ≠ 0 := by decide
theorem hpExp257501 : ¬ 257501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257503 : Nat.Prime 257503 := by norm_num
theorem hc1257503 : (K28Cubic.c1 : ZMod 257503) ≠ 0 := by decide
theorem hpExp257503 : ¬ 257503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257519 : Nat.Prime 257519 := by norm_num
theorem hc1257519 : (K28Cubic.c1 : ZMod 257519) ≠ 0 := by decide
theorem hpExp257519 : ¬ 257519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257539 : Nat.Prime 257539 := by norm_num
theorem hc1257539 : (K28Cubic.c1 : ZMod 257539) ≠ 0 := by decide
theorem hpExp257539 : ¬ 257539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257561 : Nat.Prime 257561 := by norm_num
theorem hc1257561 : (K28Cubic.c1 : ZMod 257561) ≠ 0 := by decide
theorem hpExp257561 : ¬ 257561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257627 : Nat.Prime 257627 := by norm_num
theorem hc1257627 : (K28Cubic.c1 : ZMod 257627) ≠ 0 := by decide
theorem hpExp257627 : ¬ 257627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257639 : Nat.Prime 257639 := by norm_num
theorem hc1257639 : (K28Cubic.c1 : ZMod 257639) ≠ 0 := by decide
theorem hpExp257639 : ¬ 257639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257657 : Nat.Prime 257657 := by norm_num
theorem hc1257657 : (K28Cubic.c1 : ZMod 257657) ≠ 0 := by decide
theorem hpExp257657 : ¬ 257657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257671 : Nat.Prime 257671 := by norm_num
theorem hc1257671 : (K28Cubic.c1 : ZMod 257671) ≠ 0 := by decide
theorem hpExp257671 : ¬ 257671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257689 : Nat.Prime 257689 := by norm_num
theorem hc1257689 : (K28Cubic.c1 : ZMod 257689) ≠ 0 := by decide
theorem hpExp257689 : ¬ 257689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257707 : Nat.Prime 257707 := by norm_num
theorem hc1257707 : (K28Cubic.c1 : ZMod 257707) ≠ 0 := by decide
theorem hpExp257707 : ¬ 257707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257711 : Nat.Prime 257711 := by norm_num
theorem hc1257711 : (K28Cubic.c1 : ZMod 257711) ≠ 0 := by decide
theorem hpExp257711 : ¬ 257711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257713 : Nat.Prime 257713 := by norm_num
theorem hc1257713 : (K28Cubic.c1 : ZMod 257713) ≠ 0 := by decide
theorem hpExp257713 : ¬ 257713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257717 : Nat.Prime 257717 := by norm_num
theorem hc1257717 : (K28Cubic.c1 : ZMod 257717) ≠ 0 := by decide
theorem hpExp257717 : ¬ 257717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257783 : Nat.Prime 257783 := by norm_num
theorem hc1257783 : (K28Cubic.c1 : ZMod 257783) ≠ 0 := by decide
theorem hpExp257783 : ¬ 257783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257791 : Nat.Prime 257791 := by norm_num
theorem hc1257791 : (K28Cubic.c1 : ZMod 257791) ≠ 0 := by decide
theorem hpExp257791 : ¬ 257791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257797 : Nat.Prime 257797 := by norm_num
theorem hc1257797 : (K28Cubic.c1 : ZMod 257797) ≠ 0 := by decide
theorem hpExp257797 : ¬ 257797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257837 : Nat.Prime 257837 := by norm_num
theorem hc1257837 : (K28Cubic.c1 : ZMod 257837) ≠ 0 := by decide
theorem hpExp257837 : ¬ 257837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257857 : Nat.Prime 257857 := by norm_num
theorem hc1257857 : (K28Cubic.c1 : ZMod 257857) ≠ 0 := by decide
theorem hpExp257857 : ¬ 257857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257879 : Nat.Prime 257879 := by norm_num
theorem hc1257879 : (K28Cubic.c1 : ZMod 257879) ≠ 0 := by decide
theorem hpExp257879 : ¬ 257879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257893 : Nat.Prime 257893 := by norm_num
theorem hc1257893 : (K28Cubic.c1 : ZMod 257893) ≠ 0 := by decide
theorem hpExp257893 : ¬ 257893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257903 : Nat.Prime 257903 := by norm_num
theorem hc1257903 : (K28Cubic.c1 : ZMod 257903) ≠ 0 := by decide
theorem hpExp257903 : ¬ 257903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257921 : Nat.Prime 257921 := by norm_num
theorem hc1257921 : (K28Cubic.c1 : ZMod 257921) ≠ 0 := by decide
theorem hpExp257921 : ¬ 257921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257947 : Nat.Prime 257947 := by norm_num
theorem hc1257947 : (K28Cubic.c1 : ZMod 257947) ≠ 0 := by decide
theorem hpExp257947 : ¬ 257947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257981 : Nat.Prime 257981 := by norm_num
theorem hc1257981 : (K28Cubic.c1 : ZMod 257981) ≠ 0 := by decide
theorem hpExp257981 : ¬ 257981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp257993 : Nat.Prime 257993 := by norm_num
theorem hc1257993 : (K28Cubic.c1 : ZMod 257993) ≠ 0 := by decide
theorem hpExp257993 : ¬ 257993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 257993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258019 : Nat.Prime 258019 := by norm_num
theorem hc1258019 : (K28Cubic.c1 : ZMod 258019) ≠ 0 := by decide
theorem hpExp258019 : ¬ 258019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258023 : Nat.Prime 258023 := by norm_num
theorem hc1258023 : (K28Cubic.c1 : ZMod 258023) ≠ 0 := by decide
theorem hpExp258023 : ¬ 258023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258061 : Nat.Prime 258061 := by norm_num
theorem hc1258061 : (K28Cubic.c1 : ZMod 258061) ≠ 0 := by decide
theorem hpExp258061 : ¬ 258061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258107 : Nat.Prime 258107 := by norm_num
theorem hc1258107 : (K28Cubic.c1 : ZMod 258107) ≠ 0 := by decide
theorem hpExp258107 : ¬ 258107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258109 : Nat.Prime 258109 := by norm_num
theorem hc1258109 : (K28Cubic.c1 : ZMod 258109) ≠ 0 := by decide
theorem hpExp258109 : ¬ 258109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258113 : Nat.Prime 258113 := by norm_num
theorem hc1258113 : (K28Cubic.c1 : ZMod 258113) ≠ 0 := by decide
theorem hpExp258113 : ¬ 258113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258127 : Nat.Prime 258127 := by norm_num
theorem hc1258127 : (K28Cubic.c1 : ZMod 258127) ≠ 0 := by decide
theorem hpExp258127 : ¬ 258127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258131 : Nat.Prime 258131 := by norm_num
theorem hc1258131 : (K28Cubic.c1 : ZMod 258131) ≠ 0 := by decide
theorem hpExp258131 : ¬ 258131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258211 : Nat.Prime 258211 := by norm_num
theorem hc1258211 : (K28Cubic.c1 : ZMod 258211) ≠ 0 := by decide
theorem hpExp258211 : ¬ 258211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258233 : Nat.Prime 258233 := by norm_num
theorem hc1258233 : (K28Cubic.c1 : ZMod 258233) ≠ 0 := by decide
theorem hpExp258233 : ¬ 258233 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258233 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258241 : Nat.Prime 258241 := by norm_num
theorem hc1258241 : (K28Cubic.c1 : ZMod 258241) ≠ 0 := by decide
theorem hpExp258241 : ¬ 258241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258277 : Nat.Prime 258277 := by norm_num
theorem hc1258277 : (K28Cubic.c1 : ZMod 258277) ≠ 0 := by decide
theorem hpExp258277 : ¬ 258277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258283 : Nat.Prime 258283 := by norm_num
theorem hc1258283 : (K28Cubic.c1 : ZMod 258283) ≠ 0 := by decide
theorem hpExp258283 : ¬ 258283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258317 : Nat.Prime 258317 := by norm_num
theorem hc1258317 : (K28Cubic.c1 : ZMod 258317) ≠ 0 := by decide
theorem hpExp258317 : ¬ 258317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258329 : Nat.Prime 258329 := by norm_num
theorem hc1258329 : (K28Cubic.c1 : ZMod 258329) ≠ 0 := by decide
theorem hpExp258329 : ¬ 258329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258331 : Nat.Prime 258331 := by norm_num
theorem hc1258331 : (K28Cubic.c1 : ZMod 258331) ≠ 0 := by decide
theorem hpExp258331 : ¬ 258331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258373 : Nat.Prime 258373 := by norm_num
theorem hc1258373 : (K28Cubic.c1 : ZMod 258373) ≠ 0 := by decide
theorem hpExp258373 : ¬ 258373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258389 : Nat.Prime 258389 := by norm_num
theorem hc1258389 : (K28Cubic.c1 : ZMod 258389) ≠ 0 := by decide
theorem hpExp258389 : ¬ 258389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258403 : Nat.Prime 258403 := by norm_num
theorem hc1258403 : (K28Cubic.c1 : ZMod 258403) ≠ 0 := by decide
theorem hpExp258403 : ¬ 258403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258407 : Nat.Prime 258407 := by norm_num
theorem hc1258407 : (K28Cubic.c1 : ZMod 258407) ≠ 0 := by decide
theorem hpExp258407 : ¬ 258407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258413 : Nat.Prime 258413 := by norm_num
theorem hc1258413 : (K28Cubic.c1 : ZMod 258413) ≠ 0 := by decide
theorem hpExp258413 : ¬ 258413 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258413 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258437 : Nat.Prime 258437 := by norm_num
theorem hc1258437 : (K28Cubic.c1 : ZMod 258437) ≠ 0 := by decide
theorem hpExp258437 : ¬ 258437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258449 : Nat.Prime 258449 := by norm_num
theorem hc1258449 : (K28Cubic.c1 : ZMod 258449) ≠ 0 := by decide
theorem hpExp258449 : ¬ 258449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258487 : Nat.Prime 258487 := by norm_num
theorem hc1258487 : (K28Cubic.c1 : ZMod 258487) ≠ 0 := by decide
theorem hpExp258487 : ¬ 258487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258521 : Nat.Prime 258521 := by norm_num
theorem hc1258521 : (K28Cubic.c1 : ZMod 258521) ≠ 0 := by decide
theorem hpExp258521 : ¬ 258521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258527 : Nat.Prime 258527 := by norm_num
theorem hc1258527 : (K28Cubic.c1 : ZMod 258527) ≠ 0 := by decide
theorem hpExp258527 : ¬ 258527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258539 : Nat.Prime 258539 := by norm_num
theorem hc1258539 : (K28Cubic.c1 : ZMod 258539) ≠ 0 := by decide
theorem hpExp258539 : ¬ 258539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258551 : Nat.Prime 258551 := by norm_num
theorem hc1258551 : (K28Cubic.c1 : ZMod 258551) ≠ 0 := by decide
theorem hpExp258551 : ¬ 258551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258563 : Nat.Prime 258563 := by norm_num
theorem hc1258563 : (K28Cubic.c1 : ZMod 258563) ≠ 0 := by decide
theorem hpExp258563 : ¬ 258563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258607 : Nat.Prime 258607 := by norm_num
theorem hc1258607 : (K28Cubic.c1 : ZMod 258607) ≠ 0 := by decide
theorem hpExp258607 : ¬ 258607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258611 : Nat.Prime 258611 := by norm_num
theorem hc1258611 : (K28Cubic.c1 : ZMod 258611) ≠ 0 := by decide
theorem hpExp258611 : ¬ 258611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258613 : Nat.Prime 258613 := by norm_num
theorem hc1258613 : (K28Cubic.c1 : ZMod 258613) ≠ 0 := by decide
theorem hpExp258613 : ¬ 258613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258617 : Nat.Prime 258617 := by norm_num
theorem hc1258617 : (K28Cubic.c1 : ZMod 258617) ≠ 0 := by decide
theorem hpExp258617 : ¬ 258617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258623 : Nat.Prime 258623 := by norm_num
theorem hc1258623 : (K28Cubic.c1 : ZMod 258623) ≠ 0 := by decide
theorem hpExp258623 : ¬ 258623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258631 : Nat.Prime 258631 := by norm_num
theorem hc1258631 : (K28Cubic.c1 : ZMod 258631) ≠ 0 := by decide
theorem hpExp258631 : ¬ 258631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258637 : Nat.Prime 258637 := by norm_num
theorem hc1258637 : (K28Cubic.c1 : ZMod 258637) ≠ 0 := by decide
theorem hpExp258637 : ¬ 258637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258659 : Nat.Prime 258659 := by norm_num
theorem hc1258659 : (K28Cubic.c1 : ZMod 258659) ≠ 0 := by decide
theorem hpExp258659 : ¬ 258659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258677 : Nat.Prime 258677 := by norm_num
theorem hc1258677 : (K28Cubic.c1 : ZMod 258677) ≠ 0 := by decide
theorem hpExp258677 : ¬ 258677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258691 : Nat.Prime 258691 := by norm_num
theorem hc1258691 : (K28Cubic.c1 : ZMod 258691) ≠ 0 := by decide
theorem hpExp258691 : ¬ 258691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258703 : Nat.Prime 258703 := by norm_num
theorem hc1258703 : (K28Cubic.c1 : ZMod 258703) ≠ 0 := by decide
theorem hpExp258703 : ¬ 258703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258707 : Nat.Prime 258707 := by norm_num
theorem hc1258707 : (K28Cubic.c1 : ZMod 258707) ≠ 0 := by decide
theorem hpExp258707 : ¬ 258707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258721 : Nat.Prime 258721 := by norm_num
theorem hc1258721 : (K28Cubic.c1 : ZMod 258721) ≠ 0 := by decide
theorem hpExp258721 : ¬ 258721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258743 : Nat.Prime 258743 := by norm_num
theorem hc1258743 : (K28Cubic.c1 : ZMod 258743) ≠ 0 := by decide
theorem hpExp258743 : ¬ 258743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258763 : Nat.Prime 258763 := by norm_num
theorem hc1258763 : (K28Cubic.c1 : ZMod 258763) ≠ 0 := by decide
theorem hpExp258763 : ¬ 258763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258787 : Nat.Prime 258787 := by norm_num
theorem hc1258787 : (K28Cubic.c1 : ZMod 258787) ≠ 0 := by decide
theorem hpExp258787 : ¬ 258787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258803 : Nat.Prime 258803 := by norm_num
theorem hc1258803 : (K28Cubic.c1 : ZMod 258803) ≠ 0 := by decide
theorem hpExp258803 : ¬ 258803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258809 : Nat.Prime 258809 := by norm_num
theorem hc1258809 : (K28Cubic.c1 : ZMod 258809) ≠ 0 := by decide
theorem hpExp258809 : ¬ 258809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258871 : Nat.Prime 258871 := by norm_num
theorem hc1258871 : (K28Cubic.c1 : ZMod 258871) ≠ 0 := by decide
theorem hpExp258871 : ¬ 258871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258887 : Nat.Prime 258887 := by norm_num
theorem hc1258887 : (K28Cubic.c1 : ZMod 258887) ≠ 0 := by decide
theorem hpExp258887 : ¬ 258887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258917 : Nat.Prime 258917 := by norm_num
theorem hc1258917 : (K28Cubic.c1 : ZMod 258917) ≠ 0 := by decide
theorem hpExp258917 : ¬ 258917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258919 : Nat.Prime 258919 := by norm_num
theorem hc1258919 : (K28Cubic.c1 : ZMod 258919) ≠ 0 := by decide
theorem hpExp258919 : ¬ 258919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258949 : Nat.Prime 258949 := by norm_num
theorem hc1258949 : (K28Cubic.c1 : ZMod 258949) ≠ 0 := by decide
theorem hpExp258949 : ¬ 258949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258967 : Nat.Prime 258967 := by norm_num
theorem hc1258967 : (K28Cubic.c1 : ZMod 258967) ≠ 0 := by decide
theorem hpExp258967 : ¬ 258967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258971 : Nat.Prime 258971 := by norm_num
theorem hc1258971 : (K28Cubic.c1 : ZMod 258971) ≠ 0 := by decide
theorem hpExp258971 : ¬ 258971 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258971 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258977 : Nat.Prime 258977 := by norm_num
theorem hc1258977 : (K28Cubic.c1 : ZMod 258977) ≠ 0 := by decide
theorem hpExp258977 : ¬ 258977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258983 : Nat.Prime 258983 := by norm_num
theorem hc1258983 : (K28Cubic.c1 : ZMod 258983) ≠ 0 := by decide
theorem hpExp258983 : ¬ 258983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp258991 : Nat.Prime 258991 := by norm_num
theorem hc1258991 : (K28Cubic.c1 : ZMod 258991) ≠ 0 := by decide
theorem hpExp258991 : ¬ 258991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 258991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259001 : Nat.Prime 259001 := by norm_num
theorem hc1259001 : (K28Cubic.c1 : ZMod 259001) ≠ 0 := by decide
theorem hpExp259001 : ¬ 259001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259009 : Nat.Prime 259009 := by norm_num
theorem hc1259009 : (K28Cubic.c1 : ZMod 259009) ≠ 0 := by decide
theorem hpExp259009 : ¬ 259009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259033 : Nat.Prime 259033 := by norm_num
theorem hc1259033 : (K28Cubic.c1 : ZMod 259033) ≠ 0 := by decide
theorem hpExp259033 : ¬ 259033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259099 : Nat.Prime 259099 := by norm_num
theorem hc1259099 : (K28Cubic.c1 : ZMod 259099) ≠ 0 := by decide
theorem hpExp259099 : ¬ 259099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259123 : Nat.Prime 259123 := by norm_num
theorem hc1259123 : (K28Cubic.c1 : ZMod 259123) ≠ 0 := by decide
theorem hpExp259123 : ¬ 259123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259151 : Nat.Prime 259151 := by norm_num
theorem hc1259151 : (K28Cubic.c1 : ZMod 259151) ≠ 0 := by decide
theorem hpExp259151 : ¬ 259151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259159 : Nat.Prime 259159 := by norm_num
theorem hc1259159 : (K28Cubic.c1 : ZMod 259159) ≠ 0 := by decide
theorem hpExp259159 : ¬ 259159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259169 : Nat.Prime 259169 := by norm_num
theorem hc1259169 : (K28Cubic.c1 : ZMod 259169) ≠ 0 := by decide
theorem hpExp259169 : ¬ 259169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259177 : Nat.Prime 259177 := by norm_num
theorem hc1259177 : (K28Cubic.c1 : ZMod 259177) ≠ 0 := by decide
theorem hpExp259177 : ¬ 259177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259183 : Nat.Prime 259183 := by norm_num
theorem hc1259183 : (K28Cubic.c1 : ZMod 259183) ≠ 0 := by decide
theorem hpExp259183 : ¬ 259183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259211 : Nat.Prime 259211 := by norm_num
theorem hc1259211 : (K28Cubic.c1 : ZMod 259211) ≠ 0 := by decide
theorem hpExp259211 : ¬ 259211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259229 : Nat.Prime 259229 := by norm_num
theorem hc1259229 : (K28Cubic.c1 : ZMod 259229) ≠ 0 := by decide
theorem hpExp259229 : ¬ 259229 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259229 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259271 : Nat.Prime 259271 := by norm_num
theorem hc1259271 : (K28Cubic.c1 : ZMod 259271) ≠ 0 := by decide
theorem hpExp259271 : ¬ 259271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259309 : Nat.Prime 259309 := by norm_num
theorem hc1259309 : (K28Cubic.c1 : ZMod 259309) ≠ 0 := by decide
theorem hpExp259309 : ¬ 259309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259339 : Nat.Prime 259339 := by norm_num
theorem hc1259339 : (K28Cubic.c1 : ZMod 259339) ≠ 0 := by decide
theorem hpExp259339 : ¬ 259339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp259379 : Nat.Prime 259379 := by norm_num
theorem hc1259379 : (K28Cubic.c1 : ZMod 259379) ≠ 0 := by decide
theorem hpExp259379 : ¬ 259379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 259379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block22528

/-- Raw-root certificates 22528 through 22783; original columns are stored explicitly. -/
def cert22528 : Fin 256 → RootCert := ![
  { original := ⟨22545, by norm_num⟩, p := 255989, hp := Block22528.hp255989, r := 197937, t := 160432, hrt := by decide, hc1 := Block22528.hc1255989, hpExp := Block22528.hpExp255989, ht := by decide },
  { original := ⟨22546, by norm_num⟩, p := 256019, hp := Block22528.hp256019, r := 180951, t := 59107, hrt := by decide, hc1 := Block22528.hc1256019, hpExp := Block22528.hpExp256019, ht := by decide },
  { original := ⟨22547, by norm_num⟩, p := 256031, hp := Block22528.hp256031, r := 28002, t := 123312, hrt := by decide, hc1 := Block22528.hc1256031, hpExp := Block22528.hpExp256031, ht := by decide },
  { original := ⟨22548, by norm_num⟩, p := 256033, hp := Block22528.hp256033, r := 156981, t := 126455, hrt := by decide, hc1 := Block22528.hc1256033, hpExp := Block22528.hpExp256033, ht := by decide },
  { original := ⟨22549, by norm_num⟩, p := 256049, hp := Block22528.hp256049, r := 142375, t := 223498, hrt := by decide, hc1 := Block22528.hc1256049, hpExp := Block22528.hpExp256049, ht := by decide },
  { original := ⟨22550, by norm_num⟩, p := 256093, hp := Block22528.hp256093, r := 95986, t := 176553, hrt := by decide, hc1 := Block22528.hc1256093, hpExp := Block22528.hpExp256093, ht := by decide },
  { original := ⟨22551, by norm_num⟩, p := 256117, hp := Block22528.hp256117, r := 54820, t := 125604, hrt := by decide, hc1 := Block22528.hc1256117, hpExp := Block22528.hpExp256117, ht := by decide },
  { original := ⟨22552, by norm_num⟩, p := 256121, hp := Block22528.hp256121, r := 242364, t := 130080, hrt := by decide, hc1 := Block22528.hc1256121, hpExp := Block22528.hpExp256121, ht := by decide },
  { original := ⟨22553, by norm_num⟩, p := 256129, hp := Block22528.hp256129, r := 75313, t := 204090, hrt := by decide, hc1 := Block22528.hc1256129, hpExp := Block22528.hpExp256129, ht := by decide },
  { original := ⟨22554, by norm_num⟩, p := 256133, hp := Block22528.hp256133, r := 90503, t := 29370, hrt := by decide, hc1 := Block22528.hc1256133, hpExp := Block22528.hpExp256133, ht := by decide },
  { original := ⟨22555, by norm_num⟩, p := 256147, hp := Block22528.hp256147, r := 113665, t := 251681, hrt := by decide, hc1 := Block22528.hc1256147, hpExp := Block22528.hpExp256147, ht := by decide },
  { original := ⟨22556, by norm_num⟩, p := 256163, hp := Block22528.hp256163, r := 186454, t := 8217, hrt := by decide, hc1 := Block22528.hc1256163, hpExp := Block22528.hpExp256163, ht := by decide },
  { original := ⟨22557, by norm_num⟩, p := 256181, hp := Block22528.hp256181, r := 40745, t := 221752, hrt := by decide, hc1 := Block22528.hc1256181, hpExp := Block22528.hpExp256181, ht := by decide },
  { original := ⟨22558, by norm_num⟩, p := 256187, hp := Block22528.hp256187, r := 244212, t := 71619, hrt := by decide, hc1 := Block22528.hc1256187, hpExp := Block22528.hpExp256187, ht := by decide },
  { original := ⟨22559, by norm_num⟩, p := 256189, hp := Block22528.hp256189, r := 152939, t := 147969, hrt := by decide, hc1 := Block22528.hc1256189, hpExp := Block22528.hpExp256189, ht := by decide },
  { original := ⟨22560, by norm_num⟩, p := 256199, hp := Block22528.hp256199, r := 101422, t := 218632, hrt := by decide, hc1 := Block22528.hc1256199, hpExp := Block22528.hpExp256199, ht := by decide },
  { original := ⟨22561, by norm_num⟩, p := 256211, hp := Block22528.hp256211, r := 43514, t := 39845, hrt := by decide, hc1 := Block22528.hc1256211, hpExp := Block22528.hpExp256211, ht := by decide },
  { original := ⟨22562, by norm_num⟩, p := 256307, hp := Block22528.hp256307, r := 39882, t := 207384, hrt := by decide, hc1 := Block22528.hc1256307, hpExp := Block22528.hpExp256307, ht := by decide },
  { original := ⟨22563, by norm_num⟩, p := 256313, hp := Block22528.hp256313, r := 201580, t := 206313, hrt := by decide, hc1 := Block22528.hc1256313, hpExp := Block22528.hpExp256313, ht := by decide },
  { original := ⟨22564, by norm_num⟩, p := 256337, hp := Block22528.hp256337, r := 2284, t := 232960, hrt := by decide, hc1 := Block22528.hc1256337, hpExp := Block22528.hpExp256337, ht := by decide },
  { original := ⟨22565, by norm_num⟩, p := 256369, hp := Block22528.hp256369, r := 59701, t := 139128, hrt := by decide, hc1 := Block22528.hc1256369, hpExp := Block22528.hpExp256369, ht := by decide },
  { original := ⟨22566, by norm_num⟩, p := 256391, hp := Block22528.hp256391, r := 200768, t := 247813, hrt := by decide, hc1 := Block22528.hc1256391, hpExp := Block22528.hpExp256391, ht := by decide },
  { original := ⟨22567, by norm_num⟩, p := 256393, hp := Block22528.hp256393, r := 153985, t := 225285, hrt := by decide, hc1 := Block22528.hc1256393, hpExp := Block22528.hpExp256393, ht := by decide },
  { original := ⟨22568, by norm_num⟩, p := 256393, hp := Block22528.hp256393, r := 172256, t := 236155, hrt := by decide, hc1 := Block22528.hc1256393, hpExp := Block22528.hpExp256393, ht := by decide },
  { original := ⟨22569, by norm_num⟩, p := 256393, hp := Block22528.hp256393, r := 206297, t := 51346, hrt := by decide, hc1 := Block22528.hc1256393, hpExp := Block22528.hpExp256393, ht := by decide },
  { original := ⟨22570, by norm_num⟩, p := 256441, hp := Block22528.hp256441, r := 230464, t := 209248, hrt := by decide, hc1 := Block22528.hc1256441, hpExp := Block22528.hpExp256441, ht := by decide },
  { original := ⟨22571, by norm_num⟩, p := 256469, hp := Block22528.hp256469, r := 133139, t := 185300, hrt := by decide, hc1 := Block22528.hc1256469, hpExp := Block22528.hpExp256469, ht := by decide },
  { original := ⟨22572, by norm_num⟩, p := 256471, hp := Block22528.hp256471, r := 160530, t := 153151, hrt := by decide, hc1 := Block22528.hc1256471, hpExp := Block22528.hpExp256471, ht := by decide },
  { original := ⟨22573, by norm_num⟩, p := 256471, hp := Block22528.hp256471, r := 198507, t := 196133, hrt := by decide, hc1 := Block22528.hc1256471, hpExp := Block22528.hpExp256471, ht := by decide },
  { original := ⟨22574, by norm_num⟩, p := 256471, hp := Block22528.hp256471, r := 231995, t := 163658, hrt := by decide, hc1 := Block22528.hc1256471, hpExp := Block22528.hpExp256471, ht := by decide },
  { original := ⟨22575, by norm_num⟩, p := 256483, hp := Block22528.hp256483, r := 192440, t := 226552, hrt := by decide, hc1 := Block22528.hc1256483, hpExp := Block22528.hpExp256483, ht := by decide },
  { original := ⟨22576, by norm_num⟩, p := 256499, hp := Block22528.hp256499, r := 240158, t := 83755, hrt := by decide, hc1 := Block22528.hc1256499, hpExp := Block22528.hpExp256499, ht := by decide },
  { original := ⟨22577, by norm_num⟩, p := 256541, hp := Block22528.hp256541, r := 233517, t := 184137, hrt := by decide, hc1 := Block22528.hc1256541, hpExp := Block22528.hpExp256541, ht := by decide },
  { original := ⟨22578, by norm_num⟩, p := 256567, hp := Block22528.hp256567, r := 8861, t := 175620, hrt := by decide, hc1 := Block22528.hc1256567, hpExp := Block22528.hpExp256567, ht := by decide },
  { original := ⟨22579, by norm_num⟩, p := 256577, hp := Block22528.hp256577, r := 151297, t := 163190, hrt := by decide, hc1 := Block22528.hc1256577, hpExp := Block22528.hpExp256577, ht := by decide },
  { original := ⟨22580, by norm_num⟩, p := 256579, hp := Block22528.hp256579, r := 121338, t := 255944, hrt := by decide, hc1 := Block22528.hc1256579, hpExp := Block22528.hpExp256579, ht := by decide },
  { original := ⟨22581, by norm_num⟩, p := 256609, hp := Block22528.hp256609, r := 110867, t := 126464, hrt := by decide, hc1 := Block22528.hc1256609, hpExp := Block22528.hpExp256609, ht := by decide },
  { original := ⟨22582, by norm_num⟩, p := 256643, hp := Block22528.hp256643, r := 120477, t := 222753, hrt := by decide, hc1 := Block22528.hc1256643, hpExp := Block22528.hpExp256643, ht := by decide },
  { original := ⟨22583, by norm_num⟩, p := 256661, hp := Block22528.hp256661, r := 230829, t := 150153, hrt := by decide, hc1 := Block22528.hc1256661, hpExp := Block22528.hpExp256661, ht := by decide },
  { original := ⟨22584, by norm_num⟩, p := 256721, hp := Block22528.hp256721, r := 129625, t := 88901, hrt := by decide, hc1 := Block22528.hc1256721, hpExp := Block22528.hpExp256721, ht := by decide },
  { original := ⟨22585, by norm_num⟩, p := 256723, hp := Block22528.hp256723, r := 26012, t := 164680, hrt := by decide, hc1 := Block22528.hc1256723, hpExp := Block22528.hpExp256723, ht := by decide },
  { original := ⟨22586, by norm_num⟩, p := 256757, hp := Block22528.hp256757, r := 227173, t := 135933, hrt := by decide, hc1 := Block22528.hc1256757, hpExp := Block22528.hpExp256757, ht := by decide },
  { original := ⟨22587, by norm_num⟩, p := 256771, hp := Block22528.hp256771, r := 8454, t := 114491, hrt := by decide, hc1 := Block22528.hc1256771, hpExp := Block22528.hpExp256771, ht := by decide },
  { original := ⟨22588, by norm_num⟩, p := 256801, hp := Block22528.hp256801, r := 84110, t := 81756, hrt := by decide, hc1 := Block22528.hc1256801, hpExp := Block22528.hpExp256801, ht := by decide },
  { original := ⟨22589, by norm_num⟩, p := 256813, hp := Block22528.hp256813, r := 81507, t := 120685, hrt := by decide, hc1 := Block22528.hc1256813, hpExp := Block22528.hpExp256813, ht := by decide },
  { original := ⟨22590, by norm_num⟩, p := 256831, hp := Block22528.hp256831, r := 175574, t := 139347, hrt := by decide, hc1 := Block22528.hc1256831, hpExp := Block22528.hpExp256831, ht := by decide },
  { original := ⟨22591, by norm_num⟩, p := 256877, hp := Block22528.hp256877, r := 170773, t := 138522, hrt := by decide, hc1 := Block22528.hc1256877, hpExp := Block22528.hpExp256877, ht := by decide },
  { original := ⟨22592, by norm_num⟩, p := 256889, hp := Block22528.hp256889, r := 33231, t := 187759, hrt := by decide, hc1 := Block22528.hc1256889, hpExp := Block22528.hpExp256889, ht := by decide },
  { original := ⟨22593, by norm_num⟩, p := 256889, hp := Block22528.hp256889, r := 57147, t := 53088, hrt := by decide, hc1 := Block22528.hc1256889, hpExp := Block22528.hpExp256889, ht := by decide },
  { original := ⟨22594, by norm_num⟩, p := 256889, hp := Block22528.hp256889, r := 184650, t := 16042, hrt := by decide, hc1 := Block22528.hc1256889, hpExp := Block22528.hpExp256889, ht := by decide },
  { original := ⟨22595, by norm_num⟩, p := 256901, hp := Block22528.hp256901, r := 162417, t := 11924, hrt := by decide, hc1 := Block22528.hc1256901, hpExp := Block22528.hpExp256901, ht := by decide },
  { original := ⟨22596, by norm_num⟩, p := 256931, hp := Block22528.hp256931, r := 58165, t := 110011, hrt := by decide, hc1 := Block22528.hc1256931, hpExp := Block22528.hpExp256931, ht := by decide },
  { original := ⟨22597, by norm_num⟩, p := 256957, hp := Block22528.hp256957, r := 11288, t := 75676, hrt := by decide, hc1 := Block22528.hc1256957, hpExp := Block22528.hpExp256957, ht := by decide },
  { original := ⟨22598, by norm_num⟩, p := 256981, hp := Block22528.hp256981, r := 227148, t := 72217, hrt := by decide, hc1 := Block22528.hc1256981, hpExp := Block22528.hpExp256981, ht := by decide },
  { original := ⟨22599, by norm_num⟩, p := 257003, hp := Block22528.hp257003, r := 168998, t := 171492, hrt := by decide, hc1 := Block22528.hc1257003, hpExp := Block22528.hpExp257003, ht := by decide },
  { original := ⟨22600, by norm_num⟩, p := 257017, hp := Block22528.hp257017, r := 8320, t := 63267, hrt := by decide, hc1 := Block22528.hc1257017, hpExp := Block22528.hpExp257017, ht := by decide },
  { original := ⟨22601, by norm_num⟩, p := 257017, hp := Block22528.hp257017, r := 159684, t := 49305, hrt := by decide, hc1 := Block22528.hc1257017, hpExp := Block22528.hpExp257017, ht := by decide },
  { original := ⟨22602, by norm_num⟩, p := 257017, hp := Block22528.hp257017, r := 215343, t := 144445, hrt := by decide, hc1 := Block22528.hc1257017, hpExp := Block22528.hpExp257017, ht := by decide },
  { original := ⟨22603, by norm_num⟩, p := 257053, hp := Block22528.hp257053, r := 101050, t := 210583, hrt := by decide, hc1 := Block22528.hc1257053, hpExp := Block22528.hpExp257053, ht := by decide },
  { original := ⟨22604, by norm_num⟩, p := 257053, hp := Block22528.hp257053, r := 112186, t := 50903, hrt := by decide, hc1 := Block22528.hc1257053, hpExp := Block22528.hpExp257053, ht := by decide },
  { original := ⟨22605, by norm_num⟩, p := 257053, hp := Block22528.hp257053, r := 240399, t := 252620, hrt := by decide, hc1 := Block22528.hc1257053, hpExp := Block22528.hpExp257053, ht := by decide },
  { original := ⟨22606, by norm_num⟩, p := 257069, hp := Block22528.hp257069, r := 77440, t := 130566, hrt := by decide, hc1 := Block22528.hc1257069, hpExp := Block22528.hpExp257069, ht := by decide },
  { original := ⟨22607, by norm_num⟩, p := 257069, hp := Block22528.hp257069, r := 119709, t := 99094, hrt := by decide, hc1 := Block22528.hc1257069, hpExp := Block22528.hpExp257069, ht := by decide },
  { original := ⟨22608, by norm_num⟩, p := 257069, hp := Block22528.hp257069, r := 178699, t := 27409, hrt := by decide, hc1 := Block22528.hc1257069, hpExp := Block22528.hpExp257069, ht := by decide },
  { original := ⟨22609, by norm_num⟩, p := 257093, hp := Block22528.hp257093, r := 73316, t := 92586, hrt := by decide, hc1 := Block22528.hc1257093, hpExp := Block22528.hpExp257093, ht := by decide },
  { original := ⟨22610, by norm_num⟩, p := 257099, hp := Block22528.hp257099, r := 170302, t := 108403, hrt := by decide, hc1 := Block22528.hc1257099, hpExp := Block22528.hpExp257099, ht := by decide },
  { original := ⟨22611, by norm_num⟩, p := 257107, hp := Block22528.hp257107, r := 16355, t := 1281, hrt := by decide, hc1 := Block22528.hc1257107, hpExp := Block22528.hpExp257107, ht := by decide },
  { original := ⟨22612, by norm_num⟩, p := 257107, hp := Block22528.hp257107, r := 98532, t := 62314, hrt := by decide, hc1 := Block22528.hc1257107, hpExp := Block22528.hpExp257107, ht := by decide },
  { original := ⟨22613, by norm_num⟩, p := 257107, hp := Block22528.hp257107, r := 109471, t := 193512, hrt := by decide, hc1 := Block22528.hc1257107, hpExp := Block22528.hpExp257107, ht := by decide },
  { original := ⟨22614, by norm_num⟩, p := 257123, hp := Block22528.hp257123, r := 186287, t := 25941, hrt := by decide, hc1 := Block22528.hc1257123, hpExp := Block22528.hpExp257123, ht := by decide },
  { original := ⟨22615, by norm_num⟩, p := 257141, hp := Block22528.hp257141, r := 234952, t := 212090, hrt := by decide, hc1 := Block22528.hc1257141, hpExp := Block22528.hpExp257141, ht := by decide },
  { original := ⟨22616, by norm_num⟩, p := 257189, hp := Block22528.hp257189, r := 218719, t := 223296, hrt := by decide, hc1 := Block22528.hc1257189, hpExp := Block22528.hpExp257189, ht := by decide },
  { original := ⟨22617, by norm_num⟩, p := 257219, hp := Block22528.hp257219, r := 34116, t := 184708, hrt := by decide, hc1 := Block22528.hc1257219, hpExp := Block22528.hpExp257219, ht := by decide },
  { original := ⟨22618, by norm_num⟩, p := 257221, hp := Block22528.hp257221, r := 161386, t := 165497, hrt := by decide, hc1 := Block22528.hc1257221, hpExp := Block22528.hpExp257221, ht := by decide },
  { original := ⟨22619, by norm_num⟩, p := 257239, hp := Block22528.hp257239, r := 62410, t := 25972, hrt := by decide, hc1 := Block22528.hc1257239, hpExp := Block22528.hpExp257239, ht := by decide },
  { original := ⟨22620, by norm_num⟩, p := 257239, hp := Block22528.hp257239, r := 100353, t := 120623, hrt := by decide, hc1 := Block22528.hc1257239, hpExp := Block22528.hpExp257239, ht := by decide },
  { original := ⟨22621, by norm_num⟩, p := 257239, hp := Block22528.hp257239, r := 128637, t := 110644, hrt := by decide, hc1 := Block22528.hc1257239, hpExp := Block22528.hpExp257239, ht := by decide },
  { original := ⟨22622, by norm_num⟩, p := 257249, hp := Block22528.hp257249, r := 148562, t := 235309, hrt := by decide, hc1 := Block22528.hc1257249, hpExp := Block22528.hpExp257249, ht := by decide },
  { original := ⟨22623, by norm_num⟩, p := 257263, hp := Block22528.hp257263, r := 28144, t := 211719, hrt := by decide, hc1 := Block22528.hc1257263, hpExp := Block22528.hpExp257263, ht := by decide },
  { original := ⟨22624, by norm_num⟩, p := 257293, hp := Block22528.hp257293, r := 159176, t := 78549, hrt := by decide, hc1 := Block22528.hc1257293, hpExp := Block22528.hpExp257293, ht := by decide },
  { original := ⟨22625, by norm_num⟩, p := 257297, hp := Block22528.hp257297, r := 66943, t := 79233, hrt := by decide, hc1 := Block22528.hc1257297, hpExp := Block22528.hpExp257297, ht := by decide },
  { original := ⟨22626, by norm_num⟩, p := 257311, hp := Block22528.hp257311, r := 243370, t := 157892, hrt := by decide, hc1 := Block22528.hc1257311, hpExp := Block22528.hpExp257311, ht := by decide },
  { original := ⟨22627, by norm_num⟩, p := 257321, hp := Block22528.hp257321, r := 164887, t := 109001, hrt := by decide, hc1 := Block22528.hc1257321, hpExp := Block22528.hpExp257321, ht := by decide },
  { original := ⟨22628, by norm_num⟩, p := 257351, hp := Block22528.hp257351, r := 46379, t := 52698, hrt := by decide, hc1 := Block22528.hc1257351, hpExp := Block22528.hpExp257351, ht := by decide },
  { original := ⟨22629, by norm_num⟩, p := 257351, hp := Block22528.hp257351, r := 72814, t := 234145, hrt := by decide, hc1 := Block22528.hc1257351, hpExp := Block22528.hpExp257351, ht := by decide },
  { original := ⟨22630, by norm_num⟩, p := 257351, hp := Block22528.hp257351, r := 142250, t := 227859, hrt := by decide, hc1 := Block22528.hc1257351, hpExp := Block22528.hpExp257351, ht := by decide },
  { original := ⟨22631, by norm_num⟩, p := 257353, hp := Block22528.hp257353, r := 41222, t := 123976, hrt := by decide, hc1 := Block22528.hc1257353, hpExp := Block22528.hpExp257353, ht := by decide },
  { original := ⟨22632, by norm_num⟩, p := 257371, hp := Block22528.hp257371, r := 168156, t := 98397, hrt := by decide, hc1 := Block22528.hc1257371, hpExp := Block22528.hpExp257371, ht := by decide },
  { original := ⟨22633, by norm_num⟩, p := 257371, hp := Block22528.hp257371, r := 177601, t := 103268, hrt := by decide, hc1 := Block22528.hc1257371, hpExp := Block22528.hpExp257371, ht := by decide },
  { original := ⟨22634, by norm_num⟩, p := 257371, hp := Block22528.hp257371, r := 191316, t := 55706, hrt := by decide, hc1 := Block22528.hc1257371, hpExp := Block22528.hpExp257371, ht := by decide },
  { original := ⟨22635, by norm_num⟩, p := 257399, hp := Block22528.hp257399, r := 18697, t := 17651, hrt := by decide, hc1 := Block22528.hc1257399, hpExp := Block22528.hpExp257399, ht := by decide },
  { original := ⟨22636, by norm_num⟩, p := 257399, hp := Block22528.hp257399, r := 116391, t := 98970, hrt := by decide, hc1 := Block22528.hc1257399, hpExp := Block22528.hpExp257399, ht := by decide },
  { original := ⟨22637, by norm_num⟩, p := 257399, hp := Block22528.hp257399, r := 143318, t := 140778, hrt := by decide, hc1 := Block22528.hc1257399, hpExp := Block22528.hpExp257399, ht := by decide },
  { original := ⟨22638, by norm_num⟩, p := 257401, hp := Block22528.hp257401, r := 109439, t := 13394, hrt := by decide, hc1 := Block22528.hc1257401, hpExp := Block22528.hpExp257401, ht := by decide },
  { original := ⟨22639, by norm_num⟩, p := 257407, hp := Block22528.hp257407, r := 191987, t := 150693, hrt := by decide, hc1 := Block22528.hc1257407, hpExp := Block22528.hpExp257407, ht := by decide },
  { original := ⟨22640, by norm_num⟩, p := 257437, hp := Block22528.hp257437, r := 233921, t := 236318, hrt := by decide, hc1 := Block22528.hc1257437, hpExp := Block22528.hpExp257437, ht := by decide },
  { original := ⟨22641, by norm_num⟩, p := 257443, hp := Block22528.hp257443, r := 173461, t := 182480, hrt := by decide, hc1 := Block22528.hc1257443, hpExp := Block22528.hpExp257443, ht := by decide },
  { original := ⟨22642, by norm_num⟩, p := 257447, hp := Block22528.hp257447, r := 156409, t := 177900, hrt := by decide, hc1 := Block22528.hc1257447, hpExp := Block22528.hpExp257447, ht := by decide },
  { original := ⟨22643, by norm_num⟩, p := 257459, hp := Block22528.hp257459, r := 251684, t := 60775, hrt := by decide, hc1 := Block22528.hc1257459, hpExp := Block22528.hpExp257459, ht := by decide },
  { original := ⟨22644, by norm_num⟩, p := 257473, hp := Block22528.hp257473, r := 178912, t := 9321, hrt := by decide, hc1 := Block22528.hc1257473, hpExp := Block22528.hpExp257473, ht := by decide },
  { original := ⟨22645, by norm_num⟩, p := 257497, hp := Block22528.hp257497, r := 36055, t := 218540, hrt := by decide, hc1 := Block22528.hc1257497, hpExp := Block22528.hpExp257497, ht := by decide },
  { original := ⟨22646, by norm_num⟩, p := 257501, hp := Block22528.hp257501, r := 88181, t := 83185, hrt := by decide, hc1 := Block22528.hc1257501, hpExp := Block22528.hpExp257501, ht := by decide },
  { original := ⟨22647, by norm_num⟩, p := 257501, hp := Block22528.hp257501, r := 97472, t := 168260, hrt := by decide, hc1 := Block22528.hc1257501, hpExp := Block22528.hpExp257501, ht := by decide },
  { original := ⟨22648, by norm_num⟩, p := 257501, hp := Block22528.hp257501, r := 214869, t := 6056, hrt := by decide, hc1 := Block22528.hc1257501, hpExp := Block22528.hpExp257501, ht := by decide },
  { original := ⟨22649, by norm_num⟩, p := 257503, hp := Block22528.hp257503, r := 45866, t := 23236, hrt := by decide, hc1 := Block22528.hc1257503, hpExp := Block22528.hpExp257503, ht := by decide },
  { original := ⟨22650, by norm_num⟩, p := 257503, hp := Block22528.hp257503, r := 53626, t := 74317, hrt := by decide, hc1 := Block22528.hc1257503, hpExp := Block22528.hpExp257503, ht := by decide },
  { original := ⟨22651, by norm_num⟩, p := 257503, hp := Block22528.hp257503, r := 98671, t := 159950, hrt := by decide, hc1 := Block22528.hc1257503, hpExp := Block22528.hpExp257503, ht := by decide },
  { original := ⟨22652, by norm_num⟩, p := 257519, hp := Block22528.hp257519, r := 207357, t := 229205, hrt := by decide, hc1 := Block22528.hc1257519, hpExp := Block22528.hpExp257519, ht := by decide },
  { original := ⟨22653, by norm_num⟩, p := 257539, hp := Block22528.hp257539, r := 6058, t := 101027, hrt := by decide, hc1 := Block22528.hc1257539, hpExp := Block22528.hpExp257539, ht := by decide },
  { original := ⟨22654, by norm_num⟩, p := 257561, hp := Block22528.hp257561, r := 140128, t := 77845, hrt := by decide, hc1 := Block22528.hc1257561, hpExp := Block22528.hpExp257561, ht := by decide },
  { original := ⟨22655, by norm_num⟩, p := 257561, hp := Block22528.hp257561, r := 167392, t := 146898, hrt := by decide, hc1 := Block22528.hc1257561, hpExp := Block22528.hpExp257561, ht := by decide },
  { original := ⟨22656, by norm_num⟩, p := 257561, hp := Block22528.hp257561, r := 222733, t := 32818, hrt := by decide, hc1 := Block22528.hc1257561, hpExp := Block22528.hpExp257561, ht := by decide },
  { original := ⟨22657, by norm_num⟩, p := 257627, hp := Block22528.hp257627, r := 51520, t := 239333, hrt := by decide, hc1 := Block22528.hc1257627, hpExp := Block22528.hpExp257627, ht := by decide },
  { original := ⟨22658, by norm_num⟩, p := 257639, hp := Block22528.hp257639, r := 210934, t := 171218, hrt := by decide, hc1 := Block22528.hc1257639, hpExp := Block22528.hpExp257639, ht := by decide },
  { original := ⟨22659, by norm_num⟩, p := 257657, hp := Block22528.hp257657, r := 106219, t := 126195, hrt := by decide, hc1 := Block22528.hc1257657, hpExp := Block22528.hpExp257657, ht := by decide },
  { original := ⟨22660, by norm_num⟩, p := 257671, hp := Block22528.hp257671, r := 19967, t := 113477, hrt := by decide, hc1 := Block22528.hc1257671, hpExp := Block22528.hpExp257671, ht := by decide },
  { original := ⟨22661, by norm_num⟩, p := 257689, hp := Block22528.hp257689, r := 174610, t := 101865, hrt := by decide, hc1 := Block22528.hc1257689, hpExp := Block22528.hpExp257689, ht := by decide },
  { original := ⟨22662, by norm_num⟩, p := 257707, hp := Block22528.hp257707, r := 237316, t := 147912, hrt := by decide, hc1 := Block22528.hc1257707, hpExp := Block22528.hpExp257707, ht := by decide },
  { original := ⟨22663, by norm_num⟩, p := 257711, hp := Block22528.hp257711, r := 33412, t := 190417, hrt := by decide, hc1 := Block22528.hc1257711, hpExp := Block22528.hpExp257711, ht := by decide },
  { original := ⟨22664, by norm_num⟩, p := 257711, hp := Block22528.hp257711, r := 140104, t := 254822, hrt := by decide, hc1 := Block22528.hc1257711, hpExp := Block22528.hpExp257711, ht := by decide },
  { original := ⟨22665, by norm_num⟩, p := 257711, hp := Block22528.hp257711, r := 143416, t := 70183, hrt := by decide, hc1 := Block22528.hc1257711, hpExp := Block22528.hpExp257711, ht := by decide },
  { original := ⟨22666, by norm_num⟩, p := 257713, hp := Block22528.hp257713, r := 237657, t := 120294, hrt := by decide, hc1 := Block22528.hc1257713, hpExp := Block22528.hpExp257713, ht := by decide },
  { original := ⟨22667, by norm_num⟩, p := 257717, hp := Block22528.hp257717, r := 241861, t := 83459, hrt := by decide, hc1 := Block22528.hc1257717, hpExp := Block22528.hpExp257717, ht := by decide },
  { original := ⟨22668, by norm_num⟩, p := 257783, hp := Block22528.hp257783, r := 223833, t := 137596, hrt := by decide, hc1 := Block22528.hc1257783, hpExp := Block22528.hpExp257783, ht := by decide },
  { original := ⟨22669, by norm_num⟩, p := 257791, hp := Block22528.hp257791, r := 136449, t := 141142, hrt := by decide, hc1 := Block22528.hc1257791, hpExp := Block22528.hpExp257791, ht := by decide },
  { original := ⟨22670, by norm_num⟩, p := 257797, hp := Block22528.hp257797, r := 212890, t := 89227, hrt := by decide, hc1 := Block22528.hc1257797, hpExp := Block22528.hpExp257797, ht := by decide },
  { original := ⟨22671, by norm_num⟩, p := 257837, hp := Block22528.hp257837, r := 249504, t := 229555, hrt := by decide, hc1 := Block22528.hc1257837, hpExp := Block22528.hpExp257837, ht := by decide },
  { original := ⟨22672, by norm_num⟩, p := 257857, hp := Block22528.hp257857, r := 236105, t := 252684, hrt := by decide, hc1 := Block22528.hc1257857, hpExp := Block22528.hpExp257857, ht := by decide },
  { original := ⟨22673, by norm_num⟩, p := 257879, hp := Block22528.hp257879, r := 119707, t := 189987, hrt := by decide, hc1 := Block22528.hc1257879, hpExp := Block22528.hpExp257879, ht := by decide },
  { original := ⟨22674, by norm_num⟩, p := 257893, hp := Block22528.hp257893, r := 248535, t := 175850, hrt := by decide, hc1 := Block22528.hc1257893, hpExp := Block22528.hpExp257893, ht := by decide },
  { original := ⟨22675, by norm_num⟩, p := 257903, hp := Block22528.hp257903, r := 51540, t := 220026, hrt := by decide, hc1 := Block22528.hc1257903, hpExp := Block22528.hpExp257903, ht := by decide },
  { original := ⟨22676, by norm_num⟩, p := 257921, hp := Block22528.hp257921, r := 153600, t := 39361, hrt := by decide, hc1 := Block22528.hc1257921, hpExp := Block22528.hpExp257921, ht := by decide },
  { original := ⟨22677, by norm_num⟩, p := 257947, hp := Block22528.hp257947, r := 5176, t := 25041, hrt := by decide, hc1 := Block22528.hc1257947, hpExp := Block22528.hpExp257947, ht := by decide },
  { original := ⟨22678, by norm_num⟩, p := 257947, hp := Block22528.hp257947, r := 45715, t := 113171, hrt := by decide, hc1 := Block22528.hc1257947, hpExp := Block22528.hpExp257947, ht := by decide },
  { original := ⟨22679, by norm_num⟩, p := 257947, hp := Block22528.hp257947, r := 161689, t := 119735, hrt := by decide, hc1 := Block22528.hc1257947, hpExp := Block22528.hpExp257947, ht := by decide },
  { original := ⟨22680, by norm_num⟩, p := 257981, hp := Block22528.hp257981, r := 219628, t := 23151, hrt := by decide, hc1 := Block22528.hc1257981, hpExp := Block22528.hpExp257981, ht := by decide },
  { original := ⟨22681, by norm_num⟩, p := 257993, hp := Block22528.hp257993, r := 8925, t := 186653, hrt := by decide, hc1 := Block22528.hc1257993, hpExp := Block22528.hpExp257993, ht := by decide },
  { original := ⟨22682, by norm_num⟩, p := 257993, hp := Block22528.hp257993, r := 60055, t := 59970, hrt := by decide, hc1 := Block22528.hc1257993, hpExp := Block22528.hpExp257993, ht := by decide },
  { original := ⟨22683, by norm_num⟩, p := 257993, hp := Block22528.hp257993, r := 171100, t := 11370, hrt := by decide, hc1 := Block22528.hc1257993, hpExp := Block22528.hpExp257993, ht := by decide },
  { original := ⟨22684, by norm_num⟩, p := 258019, hp := Block22528.hp258019, r := 30157, t := 77499, hrt := by decide, hc1 := Block22528.hc1258019, hpExp := Block22528.hpExp258019, ht := by decide },
  { original := ⟨22685, by norm_num⟩, p := 258023, hp := Block22528.hp258023, r := 159459, t := 79333, hrt := by decide, hc1 := Block22528.hc1258023, hpExp := Block22528.hpExp258023, ht := by decide },
  { original := ⟨22686, by norm_num⟩, p := 258061, hp := Block22528.hp258061, r := 254246, t := 176731, hrt := by decide, hc1 := Block22528.hc1258061, hpExp := Block22528.hpExp258061, ht := by decide },
  { original := ⟨22687, by norm_num⟩, p := 258107, hp := Block22528.hp258107, r := 73200, t := 204800, hrt := by decide, hc1 := Block22528.hc1258107, hpExp := Block22528.hpExp258107, ht := by decide },
  { original := ⟨22688, by norm_num⟩, p := 258109, hp := Block22528.hp258109, r := 145831, t := 158221, hrt := by decide, hc1 := Block22528.hc1258109, hpExp := Block22528.hpExp258109, ht := by decide },
  { original := ⟨22689, by norm_num⟩, p := 258113, hp := Block22528.hp258113, r := 233402, t := 20007, hrt := by decide, hc1 := Block22528.hc1258113, hpExp := Block22528.hpExp258113, ht := by decide },
  { original := ⟨22690, by norm_num⟩, p := 258127, hp := Block22528.hp258127, r := 212769, t := 175807, hrt := by decide, hc1 := Block22528.hc1258127, hpExp := Block22528.hpExp258127, ht := by decide },
  { original := ⟨22691, by norm_num⟩, p := 258131, hp := Block22528.hp258131, r := 8218, t := 171375, hrt := by decide, hc1 := Block22528.hc1258131, hpExp := Block22528.hpExp258131, ht := by decide },
  { original := ⟨22692, by norm_num⟩, p := 258131, hp := Block22528.hp258131, r := 31178, t := 49215, hrt := by decide, hc1 := Block22528.hc1258131, hpExp := Block22528.hpExp258131, ht := by decide },
  { original := ⟨22693, by norm_num⟩, p := 258131, hp := Block22528.hp258131, r := 123980, t := 37541, hrt := by decide, hc1 := Block22528.hc1258131, hpExp := Block22528.hpExp258131, ht := by decide },
  { original := ⟨22694, by norm_num⟩, p := 258211, hp := Block22528.hp258211, r := 224802, t := 107694, hrt := by decide, hc1 := Block22528.hc1258211, hpExp := Block22528.hpExp258211, ht := by decide },
  { original := ⟨22695, by norm_num⟩, p := 258233, hp := Block22528.hp258233, r := 246111, t := 44575, hrt := by decide, hc1 := Block22528.hc1258233, hpExp := Block22528.hpExp258233, ht := by decide },
  { original := ⟨22696, by norm_num⟩, p := 258241, hp := Block22528.hp258241, r := 1894, t := 176755, hrt := by decide, hc1 := Block22528.hc1258241, hpExp := Block22528.hpExp258241, ht := by decide },
  { original := ⟨22697, by norm_num⟩, p := 258241, hp := Block22528.hp258241, r := 19742, t := 130165, hrt := by decide, hc1 := Block22528.hc1258241, hpExp := Block22528.hpExp258241, ht := by decide },
  { original := ⟨22698, by norm_num⟩, p := 258241, hp := Block22528.hp258241, r := 214953, t := 209562, hrt := by decide, hc1 := Block22528.hc1258241, hpExp := Block22528.hpExp258241, ht := by decide },
  { original := ⟨22699, by norm_num⟩, p := 258277, hp := Block22528.hp258277, r := 78672, t := 164108, hrt := by decide, hc1 := Block22528.hc1258277, hpExp := Block22528.hpExp258277, ht := by decide },
  { original := ⟨22700, by norm_num⟩, p := 258283, hp := Block22528.hp258283, r := 35971, t := 241617, hrt := by decide, hc1 := Block22528.hc1258283, hpExp := Block22528.hpExp258283, ht := by decide },
  { original := ⟨22701, by norm_num⟩, p := 258317, hp := Block22528.hp258317, r := 244517, t := 219053, hrt := by decide, hc1 := Block22528.hc1258317, hpExp := Block22528.hpExp258317, ht := by decide },
  { original := ⟨22702, by norm_num⟩, p := 258329, hp := Block22528.hp258329, r := 135421, t := 93959, hrt := by decide, hc1 := Block22528.hc1258329, hpExp := Block22528.hpExp258329, ht := by decide },
  { original := ⟨22703, by norm_num⟩, p := 258331, hp := Block22528.hp258331, r := 77069, t := 159696, hrt := by decide, hc1 := Block22528.hc1258331, hpExp := Block22528.hpExp258331, ht := by decide },
  { original := ⟨22704, by norm_num⟩, p := 258331, hp := Block22528.hp258331, r := 159481, t := 134612, hrt := by decide, hc1 := Block22528.hc1258331, hpExp := Block22528.hpExp258331, ht := by decide },
  { original := ⟨22705, by norm_num⟩, p := 258331, hp := Block22528.hp258331, r := 249211, t := 222354, hrt := by decide, hc1 := Block22528.hc1258331, hpExp := Block22528.hpExp258331, ht := by decide },
  { original := ⟨22706, by norm_num⟩, p := 258373, hp := Block22528.hp258373, r := 87612, t := 52116, hrt := by decide, hc1 := Block22528.hc1258373, hpExp := Block22528.hpExp258373, ht := by decide },
  { original := ⟨22707, by norm_num⟩, p := 258389, hp := Block22528.hp258389, r := 182004, t := 124375, hrt := by decide, hc1 := Block22528.hc1258389, hpExp := Block22528.hpExp258389, ht := by decide },
  { original := ⟨22708, by norm_num⟩, p := 258403, hp := Block22528.hp258403, r := 242117, t := 213512, hrt := by decide, hc1 := Block22528.hc1258403, hpExp := Block22528.hpExp258403, ht := by decide },
  { original := ⟨22709, by norm_num⟩, p := 258407, hp := Block22528.hp258407, r := 35703, t := 163649, hrt := by decide, hc1 := Block22528.hc1258407, hpExp := Block22528.hpExp258407, ht := by decide },
  { original := ⟨22710, by norm_num⟩, p := 258407, hp := Block22528.hp258407, r := 65228, t := 1149, hrt := by decide, hc1 := Block22528.hc1258407, hpExp := Block22528.hpExp258407, ht := by decide },
  { original := ⟨22711, by norm_num⟩, p := 258407, hp := Block22528.hp258407, r := 115217, t := 93609, hrt := by decide, hc1 := Block22528.hc1258407, hpExp := Block22528.hpExp258407, ht := by decide },
  { original := ⟨22712, by norm_num⟩, p := 258413, hp := Block22528.hp258413, r := 27809, t := 51923, hrt := by decide, hc1 := Block22528.hc1258413, hpExp := Block22528.hpExp258413, ht := by decide },
  { original := ⟨22713, by norm_num⟩, p := 258437, hp := Block22528.hp258437, r := 127848, t := 97857, hrt := by decide, hc1 := Block22528.hc1258437, hpExp := Block22528.hpExp258437, ht := by decide },
  { original := ⟨22714, by norm_num⟩, p := 258449, hp := Block22528.hp258449, r := 87150, t := 218363, hrt := by decide, hc1 := Block22528.hc1258449, hpExp := Block22528.hpExp258449, ht := by decide },
  { original := ⟨22715, by norm_num⟩, p := 258449, hp := Block22528.hp258449, r := 89246, t := 213273, hrt := by decide, hc1 := Block22528.hc1258449, hpExp := Block22528.hpExp258449, ht := by decide },
  { original := ⟨22716, by norm_num⟩, p := 258449, hp := Block22528.hp258449, r := 125508, t := 85262, hrt := by decide, hc1 := Block22528.hc1258449, hpExp := Block22528.hpExp258449, ht := by decide },
  { original := ⟨22717, by norm_num⟩, p := 258487, hp := Block22528.hp258487, r := 149518, t := 250142, hrt := by decide, hc1 := Block22528.hc1258487, hpExp := Block22528.hpExp258487, ht := by decide },
  { original := ⟨22718, by norm_num⟩, p := 258521, hp := Block22528.hp258521, r := 31920, t := 218455, hrt := by decide, hc1 := Block22528.hc1258521, hpExp := Block22528.hpExp258521, ht := by decide },
  { original := ⟨22719, by norm_num⟩, p := 258521, hp := Block22528.hp258521, r := 93667, t := 47838, hrt := by decide, hc1 := Block22528.hc1258521, hpExp := Block22528.hpExp258521, ht := by decide },
  { original := ⟨22720, by norm_num⟩, p := 258521, hp := Block22528.hp258521, r := 138545, t := 250749, hrt := by decide, hc1 := Block22528.hc1258521, hpExp := Block22528.hpExp258521, ht := by decide },
  { original := ⟨22721, by norm_num⟩, p := 258527, hp := Block22528.hp258527, r := 96105, t := 14582, hrt := by decide, hc1 := Block22528.hc1258527, hpExp := Block22528.hpExp258527, ht := by decide },
  { original := ⟨22722, by norm_num⟩, p := 258539, hp := Block22528.hp258539, r := 61731, t := 86287, hrt := by decide, hc1 := Block22528.hc1258539, hpExp := Block22528.hpExp258539, ht := by decide },
  { original := ⟨22723, by norm_num⟩, p := 258539, hp := Block22528.hp258539, r := 207176, t := 72671, hrt := by decide, hc1 := Block22528.hc1258539, hpExp := Block22528.hpExp258539, ht := by decide },
  { original := ⟨22724, by norm_num⟩, p := 258539, hp := Block22528.hp258539, r := 240279, t := 99581, hrt := by decide, hc1 := Block22528.hc1258539, hpExp := Block22528.hpExp258539, ht := by decide },
  { original := ⟨22725, by norm_num⟩, p := 258551, hp := Block22528.hp258551, r := 146852, t := 247161, hrt := by decide, hc1 := Block22528.hc1258551, hpExp := Block22528.hpExp258551, ht := by decide },
  { original := ⟨22726, by norm_num⟩, p := 258551, hp := Block22528.hp258551, r := 156556, t := 116854, hrt := by decide, hc1 := Block22528.hc1258551, hpExp := Block22528.hpExp258551, ht := by decide },
  { original := ⟨22727, by norm_num⟩, p := 258551, hp := Block22528.hp258551, r := 228643, t := 153087, hrt := by decide, hc1 := Block22528.hc1258551, hpExp := Block22528.hpExp258551, ht := by decide },
  { original := ⟨22728, by norm_num⟩, p := 258563, hp := Block22528.hp258563, r := 208708, t := 11822, hrt := by decide, hc1 := Block22528.hc1258563, hpExp := Block22528.hpExp258563, ht := by decide },
  { original := ⟨22729, by norm_num⟩, p := 258607, hp := Block22528.hp258607, r := 61521, t := 102100, hrt := by decide, hc1 := Block22528.hc1258607, hpExp := Block22528.hpExp258607, ht := by decide },
  { original := ⟨22730, by norm_num⟩, p := 258607, hp := Block22528.hp258607, r := 97358, t := 248759, hrt := by decide, hc1 := Block22528.hc1258607, hpExp := Block22528.hpExp258607, ht := by decide },
  { original := ⟨22731, by norm_num⟩, p := 258607, hp := Block22528.hp258607, r := 149878, t := 166355, hrt := by decide, hc1 := Block22528.hc1258607, hpExp := Block22528.hpExp258607, ht := by decide },
  { original := ⟨22732, by norm_num⟩, p := 258611, hp := Block22528.hp258611, r := 129406, t := 129229, hrt := by decide, hc1 := Block22528.hc1258611, hpExp := Block22528.hpExp258611, ht := by decide },
  { original := ⟨22733, by norm_num⟩, p := 258611, hp := Block22528.hp258611, r := 199239, t := 41867, hrt := by decide, hc1 := Block22528.hc1258611, hpExp := Block22528.hpExp258611, ht := by decide },
  { original := ⟨22734, by norm_num⟩, p := 258611, hp := Block22528.hp258611, r := 212476, t := 87515, hrt := by decide, hc1 := Block22528.hc1258611, hpExp := Block22528.hpExp258611, ht := by decide },
  { original := ⟨22735, by norm_num⟩, p := 258613, hp := Block22528.hp258613, r := 113937, t := 20325, hrt := by decide, hc1 := Block22528.hc1258613, hpExp := Block22528.hpExp258613, ht := by decide },
  { original := ⟨22736, by norm_num⟩, p := 258613, hp := Block22528.hp258613, r := 176938, t := 67206, hrt := by decide, hc1 := Block22528.hc1258613, hpExp := Block22528.hpExp258613, ht := by decide },
  { original := ⟨22737, by norm_num⟩, p := 258613, hp := Block22528.hp258613, r := 233913, t := 171082, hrt := by decide, hc1 := Block22528.hc1258613, hpExp := Block22528.hpExp258613, ht := by decide },
  { original := ⟨22738, by norm_num⟩, p := 258617, hp := Block22528.hp258617, r := 65363, t := 231274, hrt := by decide, hc1 := Block22528.hc1258617, hpExp := Block22528.hpExp258617, ht := by decide },
  { original := ⟨22739, by norm_num⟩, p := 258617, hp := Block22528.hp258617, r := 104110, t := 94756, hrt := by decide, hc1 := Block22528.hc1258617, hpExp := Block22528.hpExp258617, ht := by decide },
  { original := ⟨22740, by norm_num⟩, p := 258617, hp := Block22528.hp258617, r := 122379, t := 191204, hrt := by decide, hc1 := Block22528.hc1258617, hpExp := Block22528.hpExp258617, ht := by decide },
  { original := ⟨22741, by norm_num⟩, p := 258623, hp := Block22528.hp258623, r := 23430, t := 132428, hrt := by decide, hc1 := Block22528.hc1258623, hpExp := Block22528.hpExp258623, ht := by decide },
  { original := ⟨22742, by norm_num⟩, p := 258623, hp := Block22528.hp258623, r := 61606, t := 148355, hrt := by decide, hc1 := Block22528.hc1258623, hpExp := Block22528.hpExp258623, ht := by decide },
  { original := ⟨22743, by norm_num⟩, p := 258623, hp := Block22528.hp258623, r := 251426, t := 236463, hrt := by decide, hc1 := Block22528.hc1258623, hpExp := Block22528.hpExp258623, ht := by decide },
  { original := ⟨22744, by norm_num⟩, p := 258631, hp := Block22528.hp258631, r := 247181, t := 71649, hrt := by decide, hc1 := Block22528.hc1258631, hpExp := Block22528.hpExp258631, ht := by decide },
  { original := ⟨22745, by norm_num⟩, p := 258637, hp := Block22528.hp258637, r := 67965, t := 197219, hrt := by decide, hc1 := Block22528.hc1258637, hpExp := Block22528.hpExp258637, ht := by decide },
  { original := ⟨22746, by norm_num⟩, p := 258637, hp := Block22528.hp258637, r := 187794, t := 146349, hrt := by decide, hc1 := Block22528.hc1258637, hpExp := Block22528.hpExp258637, ht := by decide },
  { original := ⟨22747, by norm_num⟩, p := 258637, hp := Block22528.hp258637, r := 223558, t := 173706, hrt := by decide, hc1 := Block22528.hc1258637, hpExp := Block22528.hpExp258637, ht := by decide },
  { original := ⟨22748, by norm_num⟩, p := 258659, hp := Block22528.hp258659, r := 59783, t := 109692, hrt := by decide, hc1 := Block22528.hc1258659, hpExp := Block22528.hpExp258659, ht := by decide },
  { original := ⟨22749, by norm_num⟩, p := 258677, hp := Block22528.hp258677, r := 96193, t := 169314, hrt := by decide, hc1 := Block22528.hc1258677, hpExp := Block22528.hpExp258677, ht := by decide },
  { original := ⟨22750, by norm_num⟩, p := 258691, hp := Block22528.hp258691, r := 175902, t := 142091, hrt := by decide, hc1 := Block22528.hc1258691, hpExp := Block22528.hpExp258691, ht := by decide },
  { original := ⟨22751, by norm_num⟩, p := 258703, hp := Block22528.hp258703, r := 184636, t := 17785, hrt := by decide, hc1 := Block22528.hc1258703, hpExp := Block22528.hpExp258703, ht := by decide },
  { original := ⟨22752, by norm_num⟩, p := 258707, hp := Block22528.hp258707, r := 8728, t := 120661, hrt := by decide, hc1 := Block22528.hc1258707, hpExp := Block22528.hpExp258707, ht := by decide },
  { original := ⟨22753, by norm_num⟩, p := 258721, hp := Block22528.hp258721, r := 34874, t := 73589, hrt := by decide, hc1 := Block22528.hc1258721, hpExp := Block22528.hpExp258721, ht := by decide },
  { original := ⟨22754, by norm_num⟩, p := 258743, hp := Block22528.hp258743, r := 102200, t := 54596, hrt := by decide, hc1 := Block22528.hc1258743, hpExp := Block22528.hpExp258743, ht := by decide },
  { original := ⟨22755, by norm_num⟩, p := 258763, hp := Block22528.hp258763, r := 56600, t := 67535, hrt := by decide, hc1 := Block22528.hc1258763, hpExp := Block22528.hpExp258763, ht := by decide },
  { original := ⟨22756, by norm_num⟩, p := 258787, hp := Block22528.hp258787, r := 130039, t := 229952, hrt := by decide, hc1 := Block22528.hc1258787, hpExp := Block22528.hpExp258787, ht := by decide },
  { original := ⟨22757, by norm_num⟩, p := 258803, hp := Block22528.hp258803, r := 36207, t := 80998, hrt := by decide, hc1 := Block22528.hc1258803, hpExp := Block22528.hpExp258803, ht := by decide },
  { original := ⟨22758, by norm_num⟩, p := 258809, hp := Block22528.hp258809, r := 118888, t := 624, hrt := by decide, hc1 := Block22528.hc1258809, hpExp := Block22528.hpExp258809, ht := by decide },
  { original := ⟨22759, by norm_num⟩, p := 258871, hp := Block22528.hp258871, r := 29092, t := 17410, hrt := by decide, hc1 := Block22528.hc1258871, hpExp := Block22528.hpExp258871, ht := by decide },
  { original := ⟨22760, by norm_num⟩, p := 258887, hp := Block22528.hp258887, r := 209399, t := 211322, hrt := by decide, hc1 := Block22528.hc1258887, hpExp := Block22528.hpExp258887, ht := by decide },
  { original := ⟨22761, by norm_num⟩, p := 258917, hp := Block22528.hp258917, r := 213137, t := 183317, hrt := by decide, hc1 := Block22528.hc1258917, hpExp := Block22528.hpExp258917, ht := by decide },
  { original := ⟨22762, by norm_num⟩, p := 258919, hp := Block22528.hp258919, r := 116168, t := 19171, hrt := by decide, hc1 := Block22528.hc1258919, hpExp := Block22528.hpExp258919, ht := by decide },
  { original := ⟨22763, by norm_num⟩, p := 258919, hp := Block22528.hp258919, r := 121028, t := 238318, hrt := by decide, hc1 := Block22528.hc1258919, hpExp := Block22528.hpExp258919, ht := by decide },
  { original := ⟨22764, by norm_num⟩, p := 258919, hp := Block22528.hp258919, r := 199764, t := 1430, hrt := by decide, hc1 := Block22528.hc1258919, hpExp := Block22528.hpExp258919, ht := by decide },
  { original := ⟨22765, by norm_num⟩, p := 258949, hp := Block22528.hp258949, r := 147867, t := 80955, hrt := by decide, hc1 := Block22528.hc1258949, hpExp := Block22528.hpExp258949, ht := by decide },
  { original := ⟨22766, by norm_num⟩, p := 258967, hp := Block22528.hp258967, r := 41826, t := 253337, hrt := by decide, hc1 := Block22528.hc1258967, hpExp := Block22528.hpExp258967, ht := by decide },
  { original := ⟨22767, by norm_num⟩, p := 258967, hp := Block22528.hp258967, r := 70438, t := 27193, hrt := by decide, hc1 := Block22528.hc1258967, hpExp := Block22528.hpExp258967, ht := by decide },
  { original := ⟨22768, by norm_num⟩, p := 258967, hp := Block22528.hp258967, r := 202499, t := 237404, hrt := by decide, hc1 := Block22528.hc1258967, hpExp := Block22528.hpExp258967, ht := by decide },
  { original := ⟨22769, by norm_num⟩, p := 258971, hp := Block22528.hp258971, r := 133047, t := 135914, hrt := by decide, hc1 := Block22528.hc1258971, hpExp := Block22528.hpExp258971, ht := by decide },
  { original := ⟨22770, by norm_num⟩, p := 258971, hp := Block22528.hp258971, r := 177827, t := 857, hrt := by decide, hc1 := Block22528.hc1258971, hpExp := Block22528.hpExp258971, ht := by decide },
  { original := ⟨22771, by norm_num⟩, p := 258971, hp := Block22528.hp258971, r := 243852, t := 122200, hrt := by decide, hc1 := Block22528.hc1258971, hpExp := Block22528.hpExp258971, ht := by decide },
  { original := ⟨22772, by norm_num⟩, p := 258977, hp := Block22528.hp258977, r := 209163, t := 148413, hrt := by decide, hc1 := Block22528.hc1258977, hpExp := Block22528.hpExp258977, ht := by decide },
  { original := ⟨22773, by norm_num⟩, p := 258983, hp := Block22528.hp258983, r := 2534, t := 192269, hrt := by decide, hc1 := Block22528.hc1258983, hpExp := Block22528.hpExp258983, ht := by decide },
  { original := ⟨22774, by norm_num⟩, p := 258983, hp := Block22528.hp258983, r := 89888, t := 152785, hrt := by decide, hc1 := Block22528.hc1258983, hpExp := Block22528.hpExp258983, ht := by decide },
  { original := ⟨22775, by norm_num⟩, p := 258983, hp := Block22528.hp258983, r := 219873, t := 172912, hrt := by decide, hc1 := Block22528.hc1258983, hpExp := Block22528.hpExp258983, ht := by decide },
  { original := ⟨22776, by norm_num⟩, p := 258991, hp := Block22528.hp258991, r := 126162, t := 17366, hrt := by decide, hc1 := Block22528.hc1258991, hpExp := Block22528.hpExp258991, ht := by decide },
  { original := ⟨22777, by norm_num⟩, p := 259001, hp := Block22528.hp259001, r := 66381, t := 256390, hrt := by decide, hc1 := Block22528.hc1259001, hpExp := Block22528.hpExp259001, ht := by decide },
  { original := ⟨22778, by norm_num⟩, p := 259009, hp := Block22528.hp259009, r := 14029, t := 188613, hrt := by decide, hc1 := Block22528.hc1259009, hpExp := Block22528.hpExp259009, ht := by decide },
  { original := ⟨22779, by norm_num⟩, p := 259033, hp := Block22528.hp259033, r := 43637, t := 93505, hrt := by decide, hc1 := Block22528.hc1259033, hpExp := Block22528.hpExp259033, ht := by decide },
  { original := ⟨22780, by norm_num⟩, p := 259033, hp := Block22528.hp259033, r := 44697, t := 235015, hrt := by decide, hc1 := Block22528.hc1259033, hpExp := Block22528.hpExp259033, ht := by decide },
  { original := ⟨22781, by norm_num⟩, p := 259033, hp := Block22528.hp259033, r := 258762, t := 189546, hrt := by decide, hc1 := Block22528.hc1259033, hpExp := Block22528.hpExp259033, ht := by decide },
  { original := ⟨22782, by norm_num⟩, p := 259099, hp := Block22528.hp259099, r := 209781, t := 186667, hrt := by decide, hc1 := Block22528.hc1259099, hpExp := Block22528.hpExp259099, ht := by decide },
  { original := ⟨22783, by norm_num⟩, p := 259123, hp := Block22528.hp259123, r := 165986, t := 41586, hrt := by decide, hc1 := Block22528.hc1259123, hpExp := Block22528.hpExp259123, ht := by decide },
  { original := ⟨22784, by norm_num⟩, p := 259151, hp := Block22528.hp259151, r := 37368, t := 42797, hrt := by decide, hc1 := Block22528.hc1259151, hpExp := Block22528.hpExp259151, ht := by decide },
  { original := ⟨22785, by norm_num⟩, p := 259159, hp := Block22528.hp259159, r := 31383, t := 122103, hrt := by decide, hc1 := Block22528.hc1259159, hpExp := Block22528.hpExp259159, ht := by decide },
  { original := ⟨22786, by norm_num⟩, p := 259169, hp := Block22528.hp259169, r := 129195, t := 168043, hrt := by decide, hc1 := Block22528.hc1259169, hpExp := Block22528.hpExp259169, ht := by decide },
  { original := ⟨22787, by norm_num⟩, p := 259177, hp := Block22528.hp259177, r := 31176, t := 4494, hrt := by decide, hc1 := Block22528.hc1259177, hpExp := Block22528.hpExp259177, ht := by decide },
  { original := ⟨22788, by norm_num⟩, p := 259177, hp := Block22528.hp259177, r := 78703, t := 55035, hrt := by decide, hc1 := Block22528.hc1259177, hpExp := Block22528.hpExp259177, ht := by decide },
  { original := ⟨22789, by norm_num⟩, p := 259177, hp := Block22528.hp259177, r := 206441, t := 199648, hrt := by decide, hc1 := Block22528.hc1259177, hpExp := Block22528.hpExp259177, ht := by decide },
  { original := ⟨22790, by norm_num⟩, p := 259183, hp := Block22528.hp259183, r := 85751, t := 81026, hrt := by decide, hc1 := Block22528.hc1259183, hpExp := Block22528.hpExp259183, ht := by decide },
  { original := ⟨22791, by norm_num⟩, p := 259211, hp := Block22528.hp259211, r := 177030, t := 57235, hrt := by decide, hc1 := Block22528.hc1259211, hpExp := Block22528.hpExp259211, ht := by decide },
  { original := ⟨22792, by norm_num⟩, p := 259229, hp := Block22528.hp259229, r := 82455, t := 12206, hrt := by decide, hc1 := Block22528.hc1259229, hpExp := Block22528.hpExp259229, ht := by decide },
  { original := ⟨22793, by norm_num⟩, p := 259271, hp := Block22528.hp259271, r := 210570, t := 101838, hrt := by decide, hc1 := Block22528.hc1259271, hpExp := Block22528.hpExp259271, ht := by decide },
  { original := ⟨22794, by norm_num⟩, p := 259309, hp := Block22528.hp259309, r := 5259, t := 254842, hrt := by decide, hc1 := Block22528.hc1259309, hpExp := Block22528.hpExp259309, ht := by decide },
  { original := ⟨22795, by norm_num⟩, p := 259309, hp := Block22528.hp259309, r := 96989, t := 30217, hrt := by decide, hc1 := Block22528.hc1259309, hpExp := Block22528.hpExp259309, ht := by decide },
  { original := ⟨22796, by norm_num⟩, p := 259309, hp := Block22528.hp259309, r := 179885, t := 233559, hrt := by decide, hc1 := Block22528.hc1259309, hpExp := Block22528.hpExp259309, ht := by decide },
  { original := ⟨22797, by norm_num⟩, p := 259339, hp := Block22528.hp259339, r := 212022, t := 236811, hrt := by decide, hc1 := Block22528.hc1259339, hpExp := Block22528.hpExp259339, ht := by decide },
  { original := ⟨22798, by norm_num⟩, p := 259379, hp := Block22528.hp259379, r := 57814, t := 201436, hrt := by decide, hc1 := Block22528.hc1259379, hpExp := Block22528.hpExp259379, ht := by decide },
  { original := ⟨22799, by norm_num⟩, p := 259379, hp := Block22528.hp259379, r := 133976, t := 19189, hrt := by decide, hc1 := Block22528.hc1259379, hpExp := Block22528.hpExp259379, ht := by decide },
  { original := ⟨22800, by norm_num⟩, p := 259379, hp := Block22528.hp259379, r := 232556, t := 38754, hrt := by decide, hc1 := Block22528.hc1259379, hpExp := Block22528.hpExp259379, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime22528 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert22528 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert22528_original : CertSeq 22528 cert22528 := by intro i; fin_cases i <;> rfl

theorem cert22528_rawRoot (i : Fin 256) : rawEval (cert22528 i).p (cert22528 i).r = 0 := by
  exact cert_rawRoot (cert22528 i)

@[simp] theorem prime22528_absNorm (i : Fin 256) :
    (prime22528 i).asIdeal.absNorm = (cert22528 i).p := by
  simp [prime22528]

@[simp] theorem prime22528_inertiaDeg (i : Fin 256) :
    (prime22528 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime22528]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert22528_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert22528_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime22528_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime22528_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
