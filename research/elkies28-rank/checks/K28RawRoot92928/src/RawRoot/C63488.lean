import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block63488
theorem hp795983 : Nat.Prime 795983 := by norm_num
theorem hc1795983 : (K28Cubic.c1 : ZMod 795983) ≠ 0 := by decide
theorem hpExp795983 : ¬ 795983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp795997 : Nat.Prime 795997 := by norm_num
theorem hc1795997 : (K28Cubic.c1 : ZMod 795997) ≠ 0 := by decide
theorem hpExp795997 : ¬ 795997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 795997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796001 : Nat.Prime 796001 := by norm_num
theorem hc1796001 : (K28Cubic.c1 : ZMod 796001) ≠ 0 := by decide
theorem hpExp796001 : ¬ 796001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796063 : Nat.Prime 796063 := by norm_num
theorem hc1796063 : (K28Cubic.c1 : ZMod 796063) ≠ 0 := by decide
theorem hpExp796063 : ¬ 796063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796067 : Nat.Prime 796067 := by norm_num
theorem hc1796067 : (K28Cubic.c1 : ZMod 796067) ≠ 0 := by decide
theorem hpExp796067 : ¬ 796067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796091 : Nat.Prime 796091 := by norm_num
theorem hc1796091 : (K28Cubic.c1 : ZMod 796091) ≠ 0 := by decide
theorem hpExp796091 : ¬ 796091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796121 : Nat.Prime 796121 := by norm_num
theorem hc1796121 : (K28Cubic.c1 : ZMod 796121) ≠ 0 := by decide
theorem hpExp796121 : ¬ 796121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796139 : Nat.Prime 796139 := by norm_num
theorem hc1796139 : (K28Cubic.c1 : ZMod 796139) ≠ 0 := by decide
theorem hpExp796139 : ¬ 796139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796151 : Nat.Prime 796151 := by norm_num
theorem hc1796151 : (K28Cubic.c1 : ZMod 796151) ≠ 0 := by decide
theorem hpExp796151 : ¬ 796151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796171 : Nat.Prime 796171 := by norm_num
theorem hc1796171 : (K28Cubic.c1 : ZMod 796171) ≠ 0 := by decide
theorem hpExp796171 : ¬ 796171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796181 : Nat.Prime 796181 := by norm_num
theorem hc1796181 : (K28Cubic.c1 : ZMod 796181) ≠ 0 := by decide
theorem hpExp796181 : ¬ 796181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796193 : Nat.Prime 796193 := by norm_num
theorem hc1796193 : (K28Cubic.c1 : ZMod 796193) ≠ 0 := by decide
theorem hpExp796193 : ¬ 796193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796217 : Nat.Prime 796217 := by norm_num
theorem hc1796217 : (K28Cubic.c1 : ZMod 796217) ≠ 0 := by decide
theorem hpExp796217 : ¬ 796217 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796217 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796267 : Nat.Prime 796267 := by norm_num
theorem hc1796267 : (K28Cubic.c1 : ZMod 796267) ≠ 0 := by decide
theorem hpExp796267 : ¬ 796267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796303 : Nat.Prime 796303 := by norm_num
theorem hc1796303 : (K28Cubic.c1 : ZMod 796303) ≠ 0 := by decide
theorem hpExp796303 : ¬ 796303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796307 : Nat.Prime 796307 := by norm_num
theorem hc1796307 : (K28Cubic.c1 : ZMod 796307) ≠ 0 := by decide
theorem hpExp796307 : ¬ 796307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796361 : Nat.Prime 796361 := by norm_num
theorem hc1796361 : (K28Cubic.c1 : ZMod 796361) ≠ 0 := by decide
theorem hpExp796361 : ¬ 796361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796363 : Nat.Prime 796363 := by norm_num
theorem hc1796363 : (K28Cubic.c1 : ZMod 796363) ≠ 0 := by decide
theorem hpExp796363 : ¬ 796363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796373 : Nat.Prime 796373 := by norm_num
theorem hc1796373 : (K28Cubic.c1 : ZMod 796373) ≠ 0 := by decide
theorem hpExp796373 : ¬ 796373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796387 : Nat.Prime 796387 := by norm_num
theorem hc1796387 : (K28Cubic.c1 : ZMod 796387) ≠ 0 := by decide
theorem hpExp796387 : ¬ 796387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796391 : Nat.Prime 796391 := by norm_num
theorem hc1796391 : (K28Cubic.c1 : ZMod 796391) ≠ 0 := by decide
theorem hpExp796391 : ¬ 796391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796459 : Nat.Prime 796459 := by norm_num
theorem hc1796459 : (K28Cubic.c1 : ZMod 796459) ≠ 0 := by decide
theorem hpExp796459 : ¬ 796459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796487 : Nat.Prime 796487 := by norm_num
theorem hc1796487 : (K28Cubic.c1 : ZMod 796487) ≠ 0 := by decide
theorem hpExp796487 : ¬ 796487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796493 : Nat.Prime 796493 := by norm_num
theorem hc1796493 : (K28Cubic.c1 : ZMod 796493) ≠ 0 := by decide
theorem hpExp796493 : ¬ 796493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796531 : Nat.Prime 796531 := by norm_num
theorem hc1796531 : (K28Cubic.c1 : ZMod 796531) ≠ 0 := by decide
theorem hpExp796531 : ¬ 796531 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796531 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796541 : Nat.Prime 796541 := by norm_num
theorem hc1796541 : (K28Cubic.c1 : ZMod 796541) ≠ 0 := by decide
theorem hpExp796541 : ¬ 796541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796561 : Nat.Prime 796561 := by norm_num
theorem hc1796561 : (K28Cubic.c1 : ZMod 796561) ≠ 0 := by decide
theorem hpExp796561 : ¬ 796561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796571 : Nat.Prime 796571 := by norm_num
theorem hc1796571 : (K28Cubic.c1 : ZMod 796571) ≠ 0 := by decide
theorem hpExp796571 : ¬ 796571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796591 : Nat.Prime 796591 := by norm_num
theorem hc1796591 : (K28Cubic.c1 : ZMod 796591) ≠ 0 := by decide
theorem hpExp796591 : ¬ 796591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796619 : Nat.Prime 796619 := by norm_num
theorem hc1796619 : (K28Cubic.c1 : ZMod 796619) ≠ 0 := by decide
theorem hpExp796619 : ¬ 796619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796657 : Nat.Prime 796657 := by norm_num
theorem hc1796657 : (K28Cubic.c1 : ZMod 796657) ≠ 0 := by decide
theorem hpExp796657 : ¬ 796657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796673 : Nat.Prime 796673 := by norm_num
theorem hc1796673 : (K28Cubic.c1 : ZMod 796673) ≠ 0 := by decide
theorem hpExp796673 : ¬ 796673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796687 : Nat.Prime 796687 := by norm_num
theorem hc1796687 : (K28Cubic.c1 : ZMod 796687) ≠ 0 := by decide
theorem hpExp796687 : ¬ 796687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796693 : Nat.Prime 796693 := by norm_num
theorem hc1796693 : (K28Cubic.c1 : ZMod 796693) ≠ 0 := by decide
theorem hpExp796693 : ¬ 796693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796709 : Nat.Prime 796709 := by norm_num
theorem hc1796709 : (K28Cubic.c1 : ZMod 796709) ≠ 0 := by decide
theorem hpExp796709 : ¬ 796709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796711 : Nat.Prime 796711 := by norm_num
theorem hc1796711 : (K28Cubic.c1 : ZMod 796711) ≠ 0 := by decide
theorem hpExp796711 : ¬ 796711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796751 : Nat.Prime 796751 := by norm_num
theorem hc1796751 : (K28Cubic.c1 : ZMod 796751) ≠ 0 := by decide
theorem hpExp796751 : ¬ 796751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796759 : Nat.Prime 796759 := by norm_num
theorem hc1796759 : (K28Cubic.c1 : ZMod 796759) ≠ 0 := by decide
theorem hpExp796759 : ¬ 796759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796769 : Nat.Prime 796769 := by norm_num
theorem hc1796769 : (K28Cubic.c1 : ZMod 796769) ≠ 0 := by decide
theorem hpExp796769 : ¬ 796769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796777 : Nat.Prime 796777 := by norm_num
theorem hc1796777 : (K28Cubic.c1 : ZMod 796777) ≠ 0 := by decide
theorem hpExp796777 : ¬ 796777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796781 : Nat.Prime 796781 := by norm_num
theorem hc1796781 : (K28Cubic.c1 : ZMod 796781) ≠ 0 := by decide
theorem hpExp796781 : ¬ 796781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796799 : Nat.Prime 796799 := by norm_num
theorem hc1796799 : (K28Cubic.c1 : ZMod 796799) ≠ 0 := by decide
theorem hpExp796799 : ¬ 796799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796801 : Nat.Prime 796801 := by norm_num
theorem hc1796801 : (K28Cubic.c1 : ZMod 796801) ≠ 0 := by decide
theorem hpExp796801 : ¬ 796801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796819 : Nat.Prime 796819 := by norm_num
theorem hc1796819 : (K28Cubic.c1 : ZMod 796819) ≠ 0 := by decide
theorem hpExp796819 : ¬ 796819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796849 : Nat.Prime 796849 := by norm_num
theorem hc1796849 : (K28Cubic.c1 : ZMod 796849) ≠ 0 := by decide
theorem hpExp796849 : ¬ 796849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796889 : Nat.Prime 796889 := by norm_num
theorem hc1796889 : (K28Cubic.c1 : ZMod 796889) ≠ 0 := by decide
theorem hpExp796889 : ¬ 796889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796921 : Nat.Prime 796921 := by norm_num
theorem hc1796921 : (K28Cubic.c1 : ZMod 796921) ≠ 0 := by decide
theorem hpExp796921 : ¬ 796921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796931 : Nat.Prime 796931 := by norm_num
theorem hc1796931 : (K28Cubic.c1 : ZMod 796931) ≠ 0 := by decide
theorem hpExp796931 : ¬ 796931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796937 : Nat.Prime 796937 := by norm_num
theorem hc1796937 : (K28Cubic.c1 : ZMod 796937) ≠ 0 := by decide
theorem hpExp796937 : ¬ 796937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796951 : Nat.Prime 796951 := by norm_num
theorem hc1796951 : (K28Cubic.c1 : ZMod 796951) ≠ 0 := by decide
theorem hpExp796951 : ¬ 796951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796967 : Nat.Prime 796967 := by norm_num
theorem hc1796967 : (K28Cubic.c1 : ZMod 796967) ≠ 0 := by decide
theorem hpExp796967 : ¬ 796967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp796981 : Nat.Prime 796981 := by norm_num
theorem hc1796981 : (K28Cubic.c1 : ZMod 796981) ≠ 0 := by decide
theorem hpExp796981 : ¬ 796981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 796981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797003 : Nat.Prime 797003 := by norm_num
theorem hc1797003 : (K28Cubic.c1 : ZMod 797003) ≠ 0 := by decide
theorem hpExp797003 : ¬ 797003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797021 : Nat.Prime 797021 := by norm_num
theorem hc1797021 : (K28Cubic.c1 : ZMod 797021) ≠ 0 := by decide
theorem hpExp797021 : ¬ 797021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797029 : Nat.Prime 797029 := by norm_num
theorem hc1797029 : (K28Cubic.c1 : ZMod 797029) ≠ 0 := by decide
theorem hpExp797029 : ¬ 797029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797039 : Nat.Prime 797039 := by norm_num
theorem hc1797039 : (K28Cubic.c1 : ZMod 797039) ≠ 0 := by decide
theorem hpExp797039 : ¬ 797039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797051 : Nat.Prime 797051 := by norm_num
theorem hc1797051 : (K28Cubic.c1 : ZMod 797051) ≠ 0 := by decide
theorem hpExp797051 : ¬ 797051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797057 : Nat.Prime 797057 := by norm_num
theorem hc1797057 : (K28Cubic.c1 : ZMod 797057) ≠ 0 := by decide
theorem hpExp797057 : ¬ 797057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797063 : Nat.Prime 797063 := by norm_num
theorem hc1797063 : (K28Cubic.c1 : ZMod 797063) ≠ 0 := by decide
theorem hpExp797063 : ¬ 797063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797119 : Nat.Prime 797119 := by norm_num
theorem hc1797119 : (K28Cubic.c1 : ZMod 797119) ≠ 0 := by decide
theorem hpExp797119 : ¬ 797119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797131 : Nat.Prime 797131 := by norm_num
theorem hc1797131 : (K28Cubic.c1 : ZMod 797131) ≠ 0 := by decide
theorem hpExp797131 : ¬ 797131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797143 : Nat.Prime 797143 := by norm_num
theorem hc1797143 : (K28Cubic.c1 : ZMod 797143) ≠ 0 := by decide
theorem hpExp797143 : ¬ 797143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797161 : Nat.Prime 797161 := by norm_num
theorem hc1797161 : (K28Cubic.c1 : ZMod 797161) ≠ 0 := by decide
theorem hpExp797161 : ¬ 797161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797201 : Nat.Prime 797201 := by norm_num
theorem hc1797201 : (K28Cubic.c1 : ZMod 797201) ≠ 0 := by decide
theorem hpExp797201 : ¬ 797201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797273 : Nat.Prime 797273 := by norm_num
theorem hc1797273 : (K28Cubic.c1 : ZMod 797273) ≠ 0 := by decide
theorem hpExp797273 : ¬ 797273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797281 : Nat.Prime 797281 := by norm_num
theorem hc1797281 : (K28Cubic.c1 : ZMod 797281) ≠ 0 := by decide
theorem hpExp797281 : ¬ 797281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797287 : Nat.Prime 797287 := by norm_num
theorem hc1797287 : (K28Cubic.c1 : ZMod 797287) ≠ 0 := by decide
theorem hpExp797287 : ¬ 797287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797359 : Nat.Prime 797359 := by norm_num
theorem hc1797359 : (K28Cubic.c1 : ZMod 797359) ≠ 0 := by decide
theorem hpExp797359 : ¬ 797359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797383 : Nat.Prime 797383 := by norm_num
theorem hc1797383 : (K28Cubic.c1 : ZMod 797383) ≠ 0 := by decide
theorem hpExp797383 : ¬ 797383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797389 : Nat.Prime 797389 := by norm_num
theorem hc1797389 : (K28Cubic.c1 : ZMod 797389) ≠ 0 := by decide
theorem hpExp797389 : ¬ 797389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797429 : Nat.Prime 797429 := by norm_num
theorem hc1797429 : (K28Cubic.c1 : ZMod 797429) ≠ 0 := by decide
theorem hpExp797429 : ¬ 797429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797473 : Nat.Prime 797473 := by norm_num
theorem hc1797473 : (K28Cubic.c1 : ZMod 797473) ≠ 0 := by decide
theorem hpExp797473 : ¬ 797473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797507 : Nat.Prime 797507 := by norm_num
theorem hc1797507 : (K28Cubic.c1 : ZMod 797507) ≠ 0 := by decide
theorem hpExp797507 : ¬ 797507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797509 : Nat.Prime 797509 := by norm_num
theorem hc1797509 : (K28Cubic.c1 : ZMod 797509) ≠ 0 := by decide
theorem hpExp797509 : ¬ 797509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797551 : Nat.Prime 797551 := by norm_num
theorem hc1797551 : (K28Cubic.c1 : ZMod 797551) ≠ 0 := by decide
theorem hpExp797551 : ¬ 797551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797557 : Nat.Prime 797557 := by norm_num
theorem hc1797557 : (K28Cubic.c1 : ZMod 797557) ≠ 0 := by decide
theorem hpExp797557 : ¬ 797557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797567 : Nat.Prime 797567 := by norm_num
theorem hc1797567 : (K28Cubic.c1 : ZMod 797567) ≠ 0 := by decide
theorem hpExp797567 : ¬ 797567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797591 : Nat.Prime 797591 := by norm_num
theorem hc1797591 : (K28Cubic.c1 : ZMod 797591) ≠ 0 := by decide
theorem hpExp797591 : ¬ 797591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797611 : Nat.Prime 797611 := by norm_num
theorem hc1797611 : (K28Cubic.c1 : ZMod 797611) ≠ 0 := by decide
theorem hpExp797611 : ¬ 797611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797627 : Nat.Prime 797627 := by norm_num
theorem hc1797627 : (K28Cubic.c1 : ZMod 797627) ≠ 0 := by decide
theorem hpExp797627 : ¬ 797627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797689 : Nat.Prime 797689 := by norm_num
theorem hc1797689 : (K28Cubic.c1 : ZMod 797689) ≠ 0 := by decide
theorem hpExp797689 : ¬ 797689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797701 : Nat.Prime 797701 := by norm_num
theorem hc1797701 : (K28Cubic.c1 : ZMod 797701) ≠ 0 := by decide
theorem hpExp797701 : ¬ 797701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797729 : Nat.Prime 797729 := by norm_num
theorem hc1797729 : (K28Cubic.c1 : ZMod 797729) ≠ 0 := by decide
theorem hpExp797729 : ¬ 797729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797743 : Nat.Prime 797743 := by norm_num
theorem hc1797743 : (K28Cubic.c1 : ZMod 797743) ≠ 0 := by decide
theorem hpExp797743 : ¬ 797743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797813 : Nat.Prime 797813 := by norm_num
theorem hc1797813 : (K28Cubic.c1 : ZMod 797813) ≠ 0 := by decide
theorem hpExp797813 : ¬ 797813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797869 : Nat.Prime 797869 := by norm_num
theorem hc1797869 : (K28Cubic.c1 : ZMod 797869) ≠ 0 := by decide
theorem hpExp797869 : ¬ 797869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797887 : Nat.Prime 797887 := by norm_num
theorem hc1797887 : (K28Cubic.c1 : ZMod 797887) ≠ 0 := by decide
theorem hpExp797887 : ¬ 797887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797897 : Nat.Prime 797897 := by norm_num
theorem hc1797897 : (K28Cubic.c1 : ZMod 797897) ≠ 0 := by decide
theorem hpExp797897 : ¬ 797897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797933 : Nat.Prime 797933 := by norm_num
theorem hc1797933 : (K28Cubic.c1 : ZMod 797933) ≠ 0 := by decide
theorem hpExp797933 : ¬ 797933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797947 : Nat.Prime 797947 := by norm_num
theorem hc1797947 : (K28Cubic.c1 : ZMod 797947) ≠ 0 := by decide
theorem hpExp797947 : ¬ 797947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp797957 : Nat.Prime 797957 := by norm_num
theorem hc1797957 : (K28Cubic.c1 : ZMod 797957) ≠ 0 := by decide
theorem hpExp797957 : ¬ 797957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 797957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798023 : Nat.Prime 798023 := by norm_num
theorem hc1798023 : (K28Cubic.c1 : ZMod 798023) ≠ 0 := by decide
theorem hpExp798023 : ¬ 798023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798043 : Nat.Prime 798043 := by norm_num
theorem hc1798043 : (K28Cubic.c1 : ZMod 798043) ≠ 0 := by decide
theorem hpExp798043 : ¬ 798043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798067 : Nat.Prime 798067 := by norm_num
theorem hc1798067 : (K28Cubic.c1 : ZMod 798067) ≠ 0 := by decide
theorem hpExp798067 : ¬ 798067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798071 : Nat.Prime 798071 := by norm_num
theorem hc1798071 : (K28Cubic.c1 : ZMod 798071) ≠ 0 := by decide
theorem hpExp798071 : ¬ 798071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798079 : Nat.Prime 798079 := by norm_num
theorem hc1798079 : (K28Cubic.c1 : ZMod 798079) ≠ 0 := by decide
theorem hpExp798079 : ¬ 798079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798089 : Nat.Prime 798089 := by norm_num
theorem hc1798089 : (K28Cubic.c1 : ZMod 798089) ≠ 0 := by decide
theorem hpExp798089 : ¬ 798089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798097 : Nat.Prime 798097 := by norm_num
theorem hc1798097 : (K28Cubic.c1 : ZMod 798097) ≠ 0 := by decide
theorem hpExp798097 : ¬ 798097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798139 : Nat.Prime 798139 := by norm_num
theorem hc1798139 : (K28Cubic.c1 : ZMod 798139) ≠ 0 := by decide
theorem hpExp798139 : ¬ 798139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798143 : Nat.Prime 798143 := by norm_num
theorem hc1798143 : (K28Cubic.c1 : ZMod 798143) ≠ 0 := by decide
theorem hpExp798143 : ¬ 798143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798151 : Nat.Prime 798151 := by norm_num
theorem hc1798151 : (K28Cubic.c1 : ZMod 798151) ≠ 0 := by decide
theorem hpExp798151 : ¬ 798151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798179 : Nat.Prime 798179 := by norm_num
theorem hc1798179 : (K28Cubic.c1 : ZMod 798179) ≠ 0 := by decide
theorem hpExp798179 : ¬ 798179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798197 : Nat.Prime 798197 := by norm_num
theorem hc1798197 : (K28Cubic.c1 : ZMod 798197) ≠ 0 := by decide
theorem hpExp798197 : ¬ 798197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798199 : Nat.Prime 798199 := by norm_num
theorem hc1798199 : (K28Cubic.c1 : ZMod 798199) ≠ 0 := by decide
theorem hpExp798199 : ¬ 798199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798221 : Nat.Prime 798221 := by norm_num
theorem hc1798221 : (K28Cubic.c1 : ZMod 798221) ≠ 0 := by decide
theorem hpExp798221 : ¬ 798221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798251 : Nat.Prime 798251 := by norm_num
theorem hc1798251 : (K28Cubic.c1 : ZMod 798251) ≠ 0 := by decide
theorem hpExp798251 : ¬ 798251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798319 : Nat.Prime 798319 := by norm_num
theorem hc1798319 : (K28Cubic.c1 : ZMod 798319) ≠ 0 := by decide
theorem hpExp798319 : ¬ 798319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798331 : Nat.Prime 798331 := by norm_num
theorem hc1798331 : (K28Cubic.c1 : ZMod 798331) ≠ 0 := by decide
theorem hpExp798331 : ¬ 798331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798403 : Nat.Prime 798403 := by norm_num
theorem hc1798403 : (K28Cubic.c1 : ZMod 798403) ≠ 0 := by decide
theorem hpExp798403 : ¬ 798403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798409 : Nat.Prime 798409 := by norm_num
theorem hc1798409 : (K28Cubic.c1 : ZMod 798409) ≠ 0 := by decide
theorem hpExp798409 : ¬ 798409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798443 : Nat.Prime 798443 := by norm_num
theorem hc1798443 : (K28Cubic.c1 : ZMod 798443) ≠ 0 := by decide
theorem hpExp798443 : ¬ 798443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798451 : Nat.Prime 798451 := by norm_num
theorem hc1798451 : (K28Cubic.c1 : ZMod 798451) ≠ 0 := by decide
theorem hpExp798451 : ¬ 798451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798487 : Nat.Prime 798487 := by norm_num
theorem hc1798487 : (K28Cubic.c1 : ZMod 798487) ≠ 0 := by decide
theorem hpExp798487 : ¬ 798487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798503 : Nat.Prime 798503 := by norm_num
theorem hc1798503 : (K28Cubic.c1 : ZMod 798503) ≠ 0 := by decide
theorem hpExp798503 : ¬ 798503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798521 : Nat.Prime 798521 := by norm_num
theorem hc1798521 : (K28Cubic.c1 : ZMod 798521) ≠ 0 := by decide
theorem hpExp798521 : ¬ 798521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798527 : Nat.Prime 798527 := by norm_num
theorem hc1798527 : (K28Cubic.c1 : ZMod 798527) ≠ 0 := by decide
theorem hpExp798527 : ¬ 798527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798533 : Nat.Prime 798533 := by norm_num
theorem hc1798533 : (K28Cubic.c1 : ZMod 798533) ≠ 0 := by decide
theorem hpExp798533 : ¬ 798533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798641 : Nat.Prime 798641 := by norm_num
theorem hc1798641 : (K28Cubic.c1 : ZMod 798641) ≠ 0 := by decide
theorem hpExp798641 : ¬ 798641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798647 : Nat.Prime 798647 := by norm_num
theorem hc1798647 : (K28Cubic.c1 : ZMod 798647) ≠ 0 := by decide
theorem hpExp798647 : ¬ 798647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798649 : Nat.Prime 798649 := by norm_num
theorem hc1798649 : (K28Cubic.c1 : ZMod 798649) ≠ 0 := by decide
theorem hpExp798649 : ¬ 798649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798667 : Nat.Prime 798667 := by norm_num
theorem hc1798667 : (K28Cubic.c1 : ZMod 798667) ≠ 0 := by decide
theorem hpExp798667 : ¬ 798667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798697 : Nat.Prime 798697 := by norm_num
theorem hc1798697 : (K28Cubic.c1 : ZMod 798697) ≠ 0 := by decide
theorem hpExp798697 : ¬ 798697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798713 : Nat.Prime 798713 := by norm_num
theorem hc1798713 : (K28Cubic.c1 : ZMod 798713) ≠ 0 := by decide
theorem hpExp798713 : ¬ 798713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798727 : Nat.Prime 798727 := by norm_num
theorem hc1798727 : (K28Cubic.c1 : ZMod 798727) ≠ 0 := by decide
theorem hpExp798727 : ¬ 798727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798737 : Nat.Prime 798737 := by norm_num
theorem hc1798737 : (K28Cubic.c1 : ZMod 798737) ≠ 0 := by decide
theorem hpExp798737 : ¬ 798737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798757 : Nat.Prime 798757 := by norm_num
theorem hc1798757 : (K28Cubic.c1 : ZMod 798757) ≠ 0 := by decide
theorem hpExp798757 : ¬ 798757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798799 : Nat.Prime 798799 := by norm_num
theorem hc1798799 : (K28Cubic.c1 : ZMod 798799) ≠ 0 := by decide
theorem hpExp798799 : ¬ 798799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798823 : Nat.Prime 798823 := by norm_num
theorem hc1798823 : (K28Cubic.c1 : ZMod 798823) ≠ 0 := by decide
theorem hpExp798823 : ¬ 798823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798887 : Nat.Prime 798887 := by norm_num
theorem hc1798887 : (K28Cubic.c1 : ZMod 798887) ≠ 0 := by decide
theorem hpExp798887 : ¬ 798887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798923 : Nat.Prime 798923 := by norm_num
theorem hc1798923 : (K28Cubic.c1 : ZMod 798923) ≠ 0 := by decide
theorem hpExp798923 : ¬ 798923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798929 : Nat.Prime 798929 := by norm_num
theorem hc1798929 : (K28Cubic.c1 : ZMod 798929) ≠ 0 := by decide
theorem hpExp798929 : ¬ 798929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798937 : Nat.Prime 798937 := by norm_num
theorem hc1798937 : (K28Cubic.c1 : ZMod 798937) ≠ 0 := by decide
theorem hpExp798937 : ¬ 798937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp798961 : Nat.Prime 798961 := by norm_num
theorem hc1798961 : (K28Cubic.c1 : ZMod 798961) ≠ 0 := by decide
theorem hpExp798961 : ¬ 798961 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 798961 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799003 : Nat.Prime 799003 := by norm_num
theorem hc1799003 : (K28Cubic.c1 : ZMod 799003) ≠ 0 := by decide
theorem hpExp799003 : ¬ 799003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799021 : Nat.Prime 799021 := by norm_num
theorem hc1799021 : (K28Cubic.c1 : ZMod 799021) ≠ 0 := by decide
theorem hpExp799021 : ¬ 799021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799031 : Nat.Prime 799031 := by norm_num
theorem hc1799031 : (K28Cubic.c1 : ZMod 799031) ≠ 0 := by decide
theorem hpExp799031 : ¬ 799031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799061 : Nat.Prime 799061 := by norm_num
theorem hc1799061 : (K28Cubic.c1 : ZMod 799061) ≠ 0 := by decide
theorem hpExp799061 : ¬ 799061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799063 : Nat.Prime 799063 := by norm_num
theorem hc1799063 : (K28Cubic.c1 : ZMod 799063) ≠ 0 := by decide
theorem hpExp799063 : ¬ 799063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799091 : Nat.Prime 799091 := by norm_num
theorem hc1799091 : (K28Cubic.c1 : ZMod 799091) ≠ 0 := by decide
theorem hpExp799091 : ¬ 799091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799093 : Nat.Prime 799093 := by norm_num
theorem hc1799093 : (K28Cubic.c1 : ZMod 799093) ≠ 0 := by decide
theorem hpExp799093 : ¬ 799093 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799093 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799103 : Nat.Prime 799103 := by norm_num
theorem hc1799103 : (K28Cubic.c1 : ZMod 799103) ≠ 0 := by decide
theorem hpExp799103 : ¬ 799103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799147 : Nat.Prime 799147 := by norm_num
theorem hc1799147 : (K28Cubic.c1 : ZMod 799147) ≠ 0 := by decide
theorem hpExp799147 : ¬ 799147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799151 : Nat.Prime 799151 := by norm_num
theorem hc1799151 : (K28Cubic.c1 : ZMod 799151) ≠ 0 := by decide
theorem hpExp799151 : ¬ 799151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799219 : Nat.Prime 799219 := by norm_num
theorem hc1799219 : (K28Cubic.c1 : ZMod 799219) ≠ 0 := by decide
theorem hpExp799219 : ¬ 799219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799223 : Nat.Prime 799223 := by norm_num
theorem hc1799223 : (K28Cubic.c1 : ZMod 799223) ≠ 0 := by decide
theorem hpExp799223 : ¬ 799223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799259 : Nat.Prime 799259 := by norm_num
theorem hc1799259 : (K28Cubic.c1 : ZMod 799259) ≠ 0 := by decide
theorem hpExp799259 : ¬ 799259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799291 : Nat.Prime 799291 := by norm_num
theorem hc1799291 : (K28Cubic.c1 : ZMod 799291) ≠ 0 := by decide
theorem hpExp799291 : ¬ 799291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799303 : Nat.Prime 799303 := by norm_num
theorem hc1799303 : (K28Cubic.c1 : ZMod 799303) ≠ 0 := by decide
theorem hpExp799303 : ¬ 799303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799307 : Nat.Prime 799307 := by norm_num
theorem hc1799307 : (K28Cubic.c1 : ZMod 799307) ≠ 0 := by decide
theorem hpExp799307 : ¬ 799307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799343 : Nat.Prime 799343 := by norm_num
theorem hc1799343 : (K28Cubic.c1 : ZMod 799343) ≠ 0 := by decide
theorem hpExp799343 : ¬ 799343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799361 : Nat.Prime 799361 := by norm_num
theorem hc1799361 : (K28Cubic.c1 : ZMod 799361) ≠ 0 := by decide
theorem hpExp799361 : ¬ 799361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799363 : Nat.Prime 799363 := by norm_num
theorem hc1799363 : (K28Cubic.c1 : ZMod 799363) ≠ 0 := by decide
theorem hpExp799363 : ¬ 799363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799369 : Nat.Prime 799369 := by norm_num
theorem hc1799369 : (K28Cubic.c1 : ZMod 799369) ≠ 0 := by decide
theorem hpExp799369 : ¬ 799369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799417 : Nat.Prime 799417 := by norm_num
theorem hc1799417 : (K28Cubic.c1 : ZMod 799417) ≠ 0 := by decide
theorem hpExp799417 : ¬ 799417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799427 : Nat.Prime 799427 := by norm_num
theorem hc1799427 : (K28Cubic.c1 : ZMod 799427) ≠ 0 := by decide
theorem hpExp799427 : ¬ 799427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799441 : Nat.Prime 799441 := by norm_num
theorem hc1799441 : (K28Cubic.c1 : ZMod 799441) ≠ 0 := by decide
theorem hpExp799441 : ¬ 799441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799471 : Nat.Prime 799471 := by norm_num
theorem hc1799471 : (K28Cubic.c1 : ZMod 799471) ≠ 0 := by decide
theorem hpExp799471 : ¬ 799471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799481 : Nat.Prime 799481 := by norm_num
theorem hc1799481 : (K28Cubic.c1 : ZMod 799481) ≠ 0 := by decide
theorem hpExp799481 : ¬ 799481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799489 : Nat.Prime 799489 := by norm_num
theorem hc1799489 : (K28Cubic.c1 : ZMod 799489) ≠ 0 := by decide
theorem hpExp799489 : ¬ 799489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799507 : Nat.Prime 799507 := by norm_num
theorem hc1799507 : (K28Cubic.c1 : ZMod 799507) ≠ 0 := by decide
theorem hpExp799507 : ¬ 799507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799523 : Nat.Prime 799523 := by norm_num
theorem hc1799523 : (K28Cubic.c1 : ZMod 799523) ≠ 0 := by decide
theorem hpExp799523 : ¬ 799523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799529 : Nat.Prime 799529 := by norm_num
theorem hc1799529 : (K28Cubic.c1 : ZMod 799529) ≠ 0 := by decide
theorem hpExp799529 : ¬ 799529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799543 : Nat.Prime 799543 := by norm_num
theorem hc1799543 : (K28Cubic.c1 : ZMod 799543) ≠ 0 := by decide
theorem hpExp799543 : ¬ 799543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799553 : Nat.Prime 799553 := by norm_num
theorem hc1799553 : (K28Cubic.c1 : ZMod 799553) ≠ 0 := by decide
theorem hpExp799553 : ¬ 799553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799573 : Nat.Prime 799573 := by norm_num
theorem hc1799573 : (K28Cubic.c1 : ZMod 799573) ≠ 0 := by decide
theorem hpExp799573 : ¬ 799573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799609 : Nat.Prime 799609 := by norm_num
theorem hc1799609 : (K28Cubic.c1 : ZMod 799609) ≠ 0 := by decide
theorem hpExp799609 : ¬ 799609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799621 : Nat.Prime 799621 := by norm_num
theorem hc1799621 : (K28Cubic.c1 : ZMod 799621) ≠ 0 := by decide
theorem hpExp799621 : ¬ 799621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799633 : Nat.Prime 799633 := by norm_num
theorem hc1799633 : (K28Cubic.c1 : ZMod 799633) ≠ 0 := by decide
theorem hpExp799633 : ¬ 799633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799637 : Nat.Prime 799637 := by norm_num
theorem hc1799637 : (K28Cubic.c1 : ZMod 799637) ≠ 0 := by decide
theorem hpExp799637 : ¬ 799637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799651 : Nat.Prime 799651 := by norm_num
theorem hc1799651 : (K28Cubic.c1 : ZMod 799651) ≠ 0 := by decide
theorem hpExp799651 : ¬ 799651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799657 : Nat.Prime 799657 := by norm_num
theorem hc1799657 : (K28Cubic.c1 : ZMod 799657) ≠ 0 := by decide
theorem hpExp799657 : ¬ 799657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799661 : Nat.Prime 799661 := by norm_num
theorem hc1799661 : (K28Cubic.c1 : ZMod 799661) ≠ 0 := by decide
theorem hpExp799661 : ¬ 799661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799727 : Nat.Prime 799727 := by norm_num
theorem hc1799727 : (K28Cubic.c1 : ZMod 799727) ≠ 0 := by decide
theorem hpExp799727 : ¬ 799727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp799739 : Nat.Prime 799739 := by norm_num
theorem hc1799739 : (K28Cubic.c1 : ZMod 799739) ≠ 0 := by decide
theorem hpExp799739 : ¬ 799739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 799739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block63488

/-- Raw-root certificates 63488 through 63743; original columns are stored explicitly. -/
def cert63488 : Fin 256 → RootCert := ![
  { original := ⟨63505, by norm_num⟩, p := 795983, hp := Block63488.hp795983, r := 614977, t := 793758, hrt := by decide, hc1 := Block63488.hc1795983, hpExp := Block63488.hpExp795983, ht := by decide },
  { original := ⟨63506, by norm_num⟩, p := 795997, hp := Block63488.hp795997, r := 271264, t := 694829, hrt := by decide, hc1 := Block63488.hc1795997, hpExp := Block63488.hpExp795997, ht := by decide },
  { original := ⟨63507, by norm_num⟩, p := 795997, hp := Block63488.hp795997, r := 317935, t := 276996, hrt := by decide, hc1 := Block63488.hc1795997, hpExp := Block63488.hpExp795997, ht := by decide },
  { original := ⟨63508, by norm_num⟩, p := 795997, hp := Block63488.hp795997, r := 509426, t := 620169, hrt := by decide, hc1 := Block63488.hc1795997, hpExp := Block63488.hpExp795997, ht := by decide },
  { original := ⟨63509, by norm_num⟩, p := 796001, hp := Block63488.hp796001, r := 366872, t := 529738, hrt := by decide, hc1 := Block63488.hc1796001, hpExp := Block63488.hpExp796001, ht := by decide },
  { original := ⟨63510, by norm_num⟩, p := 796063, hp := Block63488.hp796063, r := 498259, t := 787438, hrt := by decide, hc1 := Block63488.hc1796063, hpExp := Block63488.hpExp796063, ht := by decide },
  { original := ⟨63511, by norm_num⟩, p := 796063, hp := Block63488.hp796063, r := 535530, t := 133901, hrt := by decide, hc1 := Block63488.hc1796063, hpExp := Block63488.hpExp796063, ht := by decide },
  { original := ⟨63512, by norm_num⟩, p := 796063, hp := Block63488.hp796063, r := 540761, t := 670787, hrt := by decide, hc1 := Block63488.hc1796063, hpExp := Block63488.hpExp796063, ht := by decide },
  { original := ⟨63513, by norm_num⟩, p := 796067, hp := Block63488.hp796067, r := 412825, t := 306294, hrt := by decide, hc1 := Block63488.hc1796067, hpExp := Block63488.hpExp796067, ht := by decide },
  { original := ⟨63514, by norm_num⟩, p := 796091, hp := Block63488.hp796091, r := 371809, t := 540687, hrt := by decide, hc1 := Block63488.hc1796091, hpExp := Block63488.hpExp796091, ht := by decide },
  { original := ⟨63515, by norm_num⟩, p := 796121, hp := Block63488.hp796121, r := 301221, t := 562453, hrt := by decide, hc1 := Block63488.hc1796121, hpExp := Block63488.hpExp796121, ht := by decide },
  { original := ⟨63516, by norm_num⟩, p := 796139, hp := Block63488.hp796139, r := 518037, t := 268071, hrt := by decide, hc1 := Block63488.hc1796139, hpExp := Block63488.hpExp796139, ht := by decide },
  { original := ⟨63517, by norm_num⟩, p := 796151, hp := Block63488.hp796151, r := 771165, t := 328068, hrt := by decide, hc1 := Block63488.hc1796151, hpExp := Block63488.hpExp796151, ht := by decide },
  { original := ⟨63518, by norm_num⟩, p := 796171, hp := Block63488.hp796171, r := 129957, t := 191624, hrt := by decide, hc1 := Block63488.hc1796171, hpExp := Block63488.hpExp796171, ht := by decide },
  { original := ⟨63519, by norm_num⟩, p := 796171, hp := Block63488.hp796171, r := 377790, t := 109285, hrt := by decide, hc1 := Block63488.hc1796171, hpExp := Block63488.hpExp796171, ht := by decide },
  { original := ⟨63520, by norm_num⟩, p := 796171, hp := Block63488.hp796171, r := 788979, t := 495262, hrt := by decide, hc1 := Block63488.hc1796171, hpExp := Block63488.hpExp796171, ht := by decide },
  { original := ⟨63521, by norm_num⟩, p := 796181, hp := Block63488.hp796181, r := 23124, t := 666785, hrt := by decide, hc1 := Block63488.hc1796181, hpExp := Block63488.hpExp796181, ht := by decide },
  { original := ⟨63522, by norm_num⟩, p := 796181, hp := Block63488.hp796181, r := 442326, t := 709761, hrt := by decide, hc1 := Block63488.hc1796181, hpExp := Block63488.hpExp796181, ht := by decide },
  { original := ⟨63523, by norm_num⟩, p := 796181, hp := Block63488.hp796181, r := 462558, t := 215816, hrt := by decide, hc1 := Block63488.hc1796181, hpExp := Block63488.hpExp796181, ht := by decide },
  { original := ⟨63524, by norm_num⟩, p := 796193, hp := Block63488.hp796193, r := 309338, t := 478834, hrt := by decide, hc1 := Block63488.hc1796193, hpExp := Block63488.hpExp796193, ht := by decide },
  { original := ⟨63525, by norm_num⟩, p := 796217, hp := Block63488.hp796217, r := 239002, t := 416332, hrt := by decide, hc1 := Block63488.hc1796217, hpExp := Block63488.hpExp796217, ht := by decide },
  { original := ⟨63526, by norm_num⟩, p := 796217, hp := Block63488.hp796217, r := 550208, t := 666686, hrt := by decide, hc1 := Block63488.hc1796217, hpExp := Block63488.hpExp796217, ht := by decide },
  { original := ⟨63527, by norm_num⟩, p := 796217, hp := Block63488.hp796217, r := 653443, t := 509416, hrt := by decide, hc1 := Block63488.hc1796217, hpExp := Block63488.hpExp796217, ht := by decide },
  { original := ⟨63528, by norm_num⟩, p := 796267, hp := Block63488.hp796267, r := 180943, t := 484627, hrt := by decide, hc1 := Block63488.hc1796267, hpExp := Block63488.hpExp796267, ht := by decide },
  { original := ⟨63529, by norm_num⟩, p := 796303, hp := Block63488.hp796303, r := 633519, t := 73082, hrt := by decide, hc1 := Block63488.hc1796303, hpExp := Block63488.hpExp796303, ht := by decide },
  { original := ⟨63530, by norm_num⟩, p := 796307, hp := Block63488.hp796307, r := 92674, t := 535431, hrt := by decide, hc1 := Block63488.hc1796307, hpExp := Block63488.hpExp796307, ht := by decide },
  { original := ⟨63531, by norm_num⟩, p := 796361, hp := Block63488.hp796361, r := 665890, t := 585459, hrt := by decide, hc1 := Block63488.hc1796361, hpExp := Block63488.hpExp796361, ht := by decide },
  { original := ⟨63532, by norm_num⟩, p := 796363, hp := Block63488.hp796363, r := 19231, t := 68490, hrt := by decide, hc1 := Block63488.hc1796363, hpExp := Block63488.hpExp796363, ht := by decide },
  { original := ⟨63533, by norm_num⟩, p := 796373, hp := Block63488.hp796373, r := 273211, t := 686203, hrt := by decide, hc1 := Block63488.hc1796373, hpExp := Block63488.hpExp796373, ht := by decide },
  { original := ⟨63534, by norm_num⟩, p := 796387, hp := Block63488.hp796387, r := 64378, t := 548583, hrt := by decide, hc1 := Block63488.hc1796387, hpExp := Block63488.hpExp796387, ht := by decide },
  { original := ⟨63535, by norm_num⟩, p := 796391, hp := Block63488.hp796391, r := 215776, t := 192564, hrt := by decide, hc1 := Block63488.hc1796391, hpExp := Block63488.hpExp796391, ht := by decide },
  { original := ⟨63536, by norm_num⟩, p := 796459, hp := Block63488.hp796459, r := 718219, t := 389548, hrt := by decide, hc1 := Block63488.hc1796459, hpExp := Block63488.hpExp796459, ht := by decide },
  { original := ⟨63537, by norm_num⟩, p := 796487, hp := Block63488.hp796487, r := 540689, t := 730157, hrt := by decide, hc1 := Block63488.hc1796487, hpExp := Block63488.hpExp796487, ht := by decide },
  { original := ⟨63538, by norm_num⟩, p := 796493, hp := Block63488.hp796493, r := 81184, t := 131528, hrt := by decide, hc1 := Block63488.hc1796493, hpExp := Block63488.hpExp796493, ht := by decide },
  { original := ⟨63539, by norm_num⟩, p := 796493, hp := Block63488.hp796493, r := 532588, t := 343250, hrt := by decide, hc1 := Block63488.hc1796493, hpExp := Block63488.hpExp796493, ht := by decide },
  { original := ⟨63540, by norm_num⟩, p := 796493, hp := Block63488.hp796493, r := 656437, t := 321715, hrt := by decide, hc1 := Block63488.hc1796493, hpExp := Block63488.hpExp796493, ht := by decide },
  { original := ⟨63541, by norm_num⟩, p := 796531, hp := Block63488.hp796531, r := 303958, t := 651861, hrt := by decide, hc1 := Block63488.hc1796531, hpExp := Block63488.hpExp796531, ht := by decide },
  { original := ⟨63542, by norm_num⟩, p := 796541, hp := Block63488.hp796541, r := 41092, t := 78607, hrt := by decide, hc1 := Block63488.hc1796541, hpExp := Block63488.hpExp796541, ht := by decide },
  { original := ⟨63543, by norm_num⟩, p := 796561, hp := Block63488.hp796561, r := 107181, t := 510876, hrt := by decide, hc1 := Block63488.hc1796561, hpExp := Block63488.hpExp796561, ht := by decide },
  { original := ⟨63544, by norm_num⟩, p := 796561, hp := Block63488.hp796561, r := 491126, t := 318991, hrt := by decide, hc1 := Block63488.hc1796561, hpExp := Block63488.hpExp796561, ht := by decide },
  { original := ⟨63545, by norm_num⟩, p := 796561, hp := Block63488.hp796561, r := 664288, t := 763255, hrt := by decide, hc1 := Block63488.hc1796561, hpExp := Block63488.hpExp796561, ht := by decide },
  { original := ⟨63546, by norm_num⟩, p := 796571, hp := Block63488.hp796571, r := 441525, t := 545489, hrt := by decide, hc1 := Block63488.hc1796571, hpExp := Block63488.hpExp796571, ht := by decide },
  { original := ⟨63547, by norm_num⟩, p := 796591, hp := Block63488.hp796591, r := 241311, t := 332044, hrt := by decide, hc1 := Block63488.hc1796591, hpExp := Block63488.hpExp796591, ht := by decide },
  { original := ⟨63548, by norm_num⟩, p := 796591, hp := Block63488.hp796591, r := 285210, t := 83476, hrt := by decide, hc1 := Block63488.hc1796591, hpExp := Block63488.hpExp796591, ht := by decide },
  { original := ⟨63549, by norm_num⟩, p := 796591, hp := Block63488.hp796591, r := 535662, t := 381071, hrt := by decide, hc1 := Block63488.hc1796591, hpExp := Block63488.hpExp796591, ht := by decide },
  { original := ⟨63550, by norm_num⟩, p := 796619, hp := Block63488.hp796619, r := 268372, t := 2521, hrt := by decide, hc1 := Block63488.hc1796619, hpExp := Block63488.hpExp796619, ht := by decide },
  { original := ⟨63551, by norm_num⟩, p := 796619, hp := Block63488.hp796619, r := 417413, t := 143006, hrt := by decide, hc1 := Block63488.hc1796619, hpExp := Block63488.hpExp796619, ht := by decide },
  { original := ⟨63552, by norm_num⟩, p := 796619, hp := Block63488.hp796619, r := 426513, t := 651092, hrt := by decide, hc1 := Block63488.hc1796619, hpExp := Block63488.hpExp796619, ht := by decide },
  { original := ⟨63553, by norm_num⟩, p := 796657, hp := Block63488.hp796657, r := 114455, t := 618089, hrt := by decide, hc1 := Block63488.hc1796657, hpExp := Block63488.hpExp796657, ht := by decide },
  { original := ⟨63554, by norm_num⟩, p := 796673, hp := Block63488.hp796673, r := 399182, t := 219953, hrt := by decide, hc1 := Block63488.hc1796673, hpExp := Block63488.hpExp796673, ht := by decide },
  { original := ⟨63555, by norm_num⟩, p := 796687, hp := Block63488.hp796687, r := 515527, t := 681678, hrt := by decide, hc1 := Block63488.hc1796687, hpExp := Block63488.hpExp796687, ht := by decide },
  { original := ⟨63556, by norm_num⟩, p := 796687, hp := Block63488.hp796687, r := 647589, t := 576339, hrt := by decide, hc1 := Block63488.hc1796687, hpExp := Block63488.hpExp796687, ht := by decide },
  { original := ⟨63557, by norm_num⟩, p := 796687, hp := Block63488.hp796687, r := 771148, t := 335357, hrt := by decide, hc1 := Block63488.hc1796687, hpExp := Block63488.hpExp796687, ht := by decide },
  { original := ⟨63558, by norm_num⟩, p := 796693, hp := Block63488.hp796693, r := 656129, t := 121407, hrt := by decide, hc1 := Block63488.hc1796693, hpExp := Block63488.hpExp796693, ht := by decide },
  { original := ⟨63559, by norm_num⟩, p := 796709, hp := Block63488.hp796709, r := 112648, t := 26445, hrt := by decide, hc1 := Block63488.hc1796709, hpExp := Block63488.hpExp796709, ht := by decide },
  { original := ⟨63560, by norm_num⟩, p := 796709, hp := Block63488.hp796709, r := 132450, t := 23511, hrt := by decide, hc1 := Block63488.hc1796709, hpExp := Block63488.hpExp796709, ht := by decide },
  { original := ⟨63561, by norm_num⟩, p := 796709, hp := Block63488.hp796709, r := 711382, t := 746753, hrt := by decide, hc1 := Block63488.hc1796709, hpExp := Block63488.hpExp796709, ht := by decide },
  { original := ⟨63562, by norm_num⟩, p := 796711, hp := Block63488.hp796711, r := 722180, t := 530249, hrt := by decide, hc1 := Block63488.hc1796711, hpExp := Block63488.hpExp796711, ht := by decide },
  { original := ⟨63563, by norm_num⟩, p := 796751, hp := Block63488.hp796751, r := 219769, t := 8809, hrt := by decide, hc1 := Block63488.hc1796751, hpExp := Block63488.hpExp796751, ht := by decide },
  { original := ⟨63564, by norm_num⟩, p := 796759, hp := Block63488.hp796759, r := 771480, t := 148721, hrt := by decide, hc1 := Block63488.hc1796759, hpExp := Block63488.hpExp796759, ht := by decide },
  { original := ⟨63565, by norm_num⟩, p := 796769, hp := Block63488.hp796769, r := 263633, t := 235386, hrt := by decide, hc1 := Block63488.hc1796769, hpExp := Block63488.hpExp796769, ht := by decide },
  { original := ⟨63566, by norm_num⟩, p := 796777, hp := Block63488.hp796777, r := 305733, t := 187277, hrt := by decide, hc1 := Block63488.hc1796777, hpExp := Block63488.hpExp796777, ht := by decide },
  { original := ⟨63567, by norm_num⟩, p := 796781, hp := Block63488.hp796781, r := 224525, t := 329682, hrt := by decide, hc1 := Block63488.hc1796781, hpExp := Block63488.hpExp796781, ht := by decide },
  { original := ⟨63568, by norm_num⟩, p := 796799, hp := Block63488.hp796799, r := 92896, t := 774019, hrt := by decide, hc1 := Block63488.hc1796799, hpExp := Block63488.hpExp796799, ht := by decide },
  { original := ⟨63569, by norm_num⟩, p := 796801, hp := Block63488.hp796801, r := 175432, t := 98076, hrt := by decide, hc1 := Block63488.hc1796801, hpExp := Block63488.hpExp796801, ht := by decide },
  { original := ⟨63570, by norm_num⟩, p := 796801, hp := Block63488.hp796801, r := 286229, t := 788501, hrt := by decide, hc1 := Block63488.hc1796801, hpExp := Block63488.hpExp796801, ht := by decide },
  { original := ⟨63571, by norm_num⟩, p := 796801, hp := Block63488.hp796801, r := 618305, t := 707025, hrt := by decide, hc1 := Block63488.hc1796801, hpExp := Block63488.hpExp796801, ht := by decide },
  { original := ⟨63572, by norm_num⟩, p := 796819, hp := Block63488.hp796819, r := 657632, t := 234895, hrt := by decide, hc1 := Block63488.hc1796819, hpExp := Block63488.hpExp796819, ht := by decide },
  { original := ⟨63573, by norm_num⟩, p := 796849, hp := Block63488.hp796849, r := 426428, t := 384427, hrt := by decide, hc1 := Block63488.hc1796849, hpExp := Block63488.hpExp796849, ht := by decide },
  { original := ⟨63574, by norm_num⟩, p := 796889, hp := Block63488.hp796889, r := 702849, t := 638100, hrt := by decide, hc1 := Block63488.hc1796889, hpExp := Block63488.hpExp796889, ht := by decide },
  { original := ⟨63575, by norm_num⟩, p := 796921, hp := Block63488.hp796921, r := 242280, t := 375765, hrt := by decide, hc1 := Block63488.hc1796921, hpExp := Block63488.hpExp796921, ht := by decide },
  { original := ⟨63576, by norm_num⟩, p := 796931, hp := Block63488.hp796931, r := 745504, t := 196358, hrt := by decide, hc1 := Block63488.hc1796931, hpExp := Block63488.hpExp796931, ht := by decide },
  { original := ⟨63577, by norm_num⟩, p := 796937, hp := Block63488.hp796937, r := 593561, t := 560917, hrt := by decide, hc1 := Block63488.hc1796937, hpExp := Block63488.hpExp796937, ht := by decide },
  { original := ⟨63578, by norm_num⟩, p := 796951, hp := Block63488.hp796951, r := 449480, t := 18892, hrt := by decide, hc1 := Block63488.hc1796951, hpExp := Block63488.hpExp796951, ht := by decide },
  { original := ⟨63579, by norm_num⟩, p := 796967, hp := Block63488.hp796967, r := 303676, t := 316485, hrt := by decide, hc1 := Block63488.hc1796967, hpExp := Block63488.hpExp796967, ht := by decide },
  { original := ⟨63580, by norm_num⟩, p := 796981, hp := Block63488.hp796981, r := 10287, t := 539216, hrt := by decide, hc1 := Block63488.hc1796981, hpExp := Block63488.hpExp796981, ht := by decide },
  { original := ⟨63581, by norm_num⟩, p := 797003, hp := Block63488.hp797003, r := 50364, t := 354341, hrt := by decide, hc1 := Block63488.hc1797003, hpExp := Block63488.hpExp797003, ht := by decide },
  { original := ⟨63582, by norm_num⟩, p := 797003, hp := Block63488.hp797003, r := 387186, t := 161832, hrt := by decide, hc1 := Block63488.hc1797003, hpExp := Block63488.hpExp797003, ht := by decide },
  { original := ⟨63583, by norm_num⟩, p := 797003, hp := Block63488.hp797003, r := 447487, t := 280830, hrt := by decide, hc1 := Block63488.hc1797003, hpExp := Block63488.hpExp797003, ht := by decide },
  { original := ⟨63584, by norm_num⟩, p := 797021, hp := Block63488.hp797021, r := 61298, t := 453763, hrt := by decide, hc1 := Block63488.hc1797021, hpExp := Block63488.hpExp797021, ht := by decide },
  { original := ⟨63585, by norm_num⟩, p := 797021, hp := Block63488.hp797021, r := 200837, t := 687361, hrt := by decide, hc1 := Block63488.hc1797021, hpExp := Block63488.hpExp797021, ht := by decide },
  { original := ⟨63586, by norm_num⟩, p := 797021, hp := Block63488.hp797021, r := 651614, t := 452918, hrt := by decide, hc1 := Block63488.hc1797021, hpExp := Block63488.hpExp797021, ht := by decide },
  { original := ⟨63587, by norm_num⟩, p := 797029, hp := Block63488.hp797029, r := 179944, t := 600814, hrt := by decide, hc1 := Block63488.hc1797029, hpExp := Block63488.hpExp797029, ht := by decide },
  { original := ⟨63588, by norm_num⟩, p := 797039, hp := Block63488.hp797039, r := 94370, t := 276312, hrt := by decide, hc1 := Block63488.hc1797039, hpExp := Block63488.hpExp797039, ht := by decide },
  { original := ⟨63589, by norm_num⟩, p := 797051, hp := Block63488.hp797051, r := 218701, t := 516829, hrt := by decide, hc1 := Block63488.hc1797051, hpExp := Block63488.hpExp797051, ht := by decide },
  { original := ⟨63590, by norm_num⟩, p := 797057, hp := Block63488.hp797057, r := 111711, t := 508300, hrt := by decide, hc1 := Block63488.hc1797057, hpExp := Block63488.hpExp797057, ht := by decide },
  { original := ⟨63591, by norm_num⟩, p := 797057, hp := Block63488.hp797057, r := 336637, t := 5109, hrt := by decide, hc1 := Block63488.hc1797057, hpExp := Block63488.hpExp797057, ht := by decide },
  { original := ⟨63592, by norm_num⟩, p := 797057, hp := Block63488.hp797057, r := 756152, t := 283648, hrt := by decide, hc1 := Block63488.hc1797057, hpExp := Block63488.hpExp797057, ht := by decide },
  { original := ⟨63593, by norm_num⟩, p := 797063, hp := Block63488.hp797063, r := 433016, t := 267474, hrt := by decide, hc1 := Block63488.hc1797063, hpExp := Block63488.hpExp797063, ht := by decide },
  { original := ⟨63594, by norm_num⟩, p := 797119, hp := Block63488.hp797119, r := 442397, t := 456003, hrt := by decide, hc1 := Block63488.hc1797119, hpExp := Block63488.hpExp797119, ht := by decide },
  { original := ⟨63595, by norm_num⟩, p := 797131, hp := Block63488.hp797131, r := 449725, t := 144315, hrt := by decide, hc1 := Block63488.hc1797131, hpExp := Block63488.hpExp797131, ht := by decide },
  { original := ⟨63596, by norm_num⟩, p := 797131, hp := Block63488.hp797131, r := 645776, t := 760293, hrt := by decide, hc1 := Block63488.hc1797131, hpExp := Block63488.hpExp797131, ht := by decide },
  { original := ⟨63597, by norm_num⟩, p := 797131, hp := Block63488.hp797131, r := 742325, t := 689654, hrt := by decide, hc1 := Block63488.hc1797131, hpExp := Block63488.hpExp797131, ht := by decide },
  { original := ⟨63598, by norm_num⟩, p := 797143, hp := Block63488.hp797143, r := 676739, t := 33368, hrt := by decide, hc1 := Block63488.hc1797143, hpExp := Block63488.hpExp797143, ht := by decide },
  { original := ⟨63599, by norm_num⟩, p := 797161, hp := Block63488.hp797161, r := 661127, t := 723887, hrt := by decide, hc1 := Block63488.hc1797161, hpExp := Block63488.hpExp797161, ht := by decide },
  { original := ⟨63600, by norm_num⟩, p := 797201, hp := Block63488.hp797201, r := 418062, t := 273647, hrt := by decide, hc1 := Block63488.hc1797201, hpExp := Block63488.hpExp797201, ht := by decide },
  { original := ⟨63601, by norm_num⟩, p := 797273, hp := Block63488.hp797273, r := 338721, t := 503929, hrt := by decide, hc1 := Block63488.hc1797273, hpExp := Block63488.hpExp797273, ht := by decide },
  { original := ⟨63602, by norm_num⟩, p := 797281, hp := Block63488.hp797281, r := 294826, t := 2049, hrt := by decide, hc1 := Block63488.hc1797281, hpExp := Block63488.hpExp797281, ht := by decide },
  { original := ⟨63603, by norm_num⟩, p := 797287, hp := Block63488.hp797287, r := 278611, t := 85121, hrt := by decide, hc1 := Block63488.hc1797287, hpExp := Block63488.hpExp797287, ht := by decide },
  { original := ⟨63604, by norm_num⟩, p := 797359, hp := Block63488.hp797359, r := 613542, t := 780121, hrt := by decide, hc1 := Block63488.hc1797359, hpExp := Block63488.hpExp797359, ht := by decide },
  { original := ⟨63605, by norm_num⟩, p := 797383, hp := Block63488.hp797383, r := 76748, t := 486967, hrt := by decide, hc1 := Block63488.hc1797383, hpExp := Block63488.hpExp797383, ht := by decide },
  { original := ⟨63606, by norm_num⟩, p := 797389, hp := Block63488.hp797389, r := 289114, t := 86845, hrt := by decide, hc1 := Block63488.hc1797389, hpExp := Block63488.hpExp797389, ht := by decide },
  { original := ⟨63607, by norm_num⟩, p := 797429, hp := Block63488.hp797429, r := 639561, t := 424799, hrt := by decide, hc1 := Block63488.hc1797429, hpExp := Block63488.hpExp797429, ht := by decide },
  { original := ⟨63608, by norm_num⟩, p := 797473, hp := Block63488.hp797473, r := 521790, t := 273686, hrt := by decide, hc1 := Block63488.hc1797473, hpExp := Block63488.hpExp797473, ht := by decide },
  { original := ⟨63609, by norm_num⟩, p := 797507, hp := Block63488.hp797507, r := 290369, t := 298697, hrt := by decide, hc1 := Block63488.hc1797507, hpExp := Block63488.hpExp797507, ht := by decide },
  { original := ⟨63610, by norm_num⟩, p := 797509, hp := Block63488.hp797509, r := 477348, t := 456378, hrt := by decide, hc1 := Block63488.hc1797509, hpExp := Block63488.hpExp797509, ht := by decide },
  { original := ⟨63611, by norm_num⟩, p := 797551, hp := Block63488.hp797551, r := 80778, t := 392034, hrt := by decide, hc1 := Block63488.hc1797551, hpExp := Block63488.hpExp797551, ht := by decide },
  { original := ⟨63612, by norm_num⟩, p := 797551, hp := Block63488.hp797551, r := 84313, t := 536385, hrt := by decide, hc1 := Block63488.hc1797551, hpExp := Block63488.hpExp797551, ht := by decide },
  { original := ⟨63613, by norm_num⟩, p := 797551, hp := Block63488.hp797551, r := 569965, t := 666683, hrt := by decide, hc1 := Block63488.hc1797551, hpExp := Block63488.hpExp797551, ht := by decide },
  { original := ⟨63614, by norm_num⟩, p := 797557, hp := Block63488.hp797557, r := 533505, t := 508101, hrt := by decide, hc1 := Block63488.hc1797557, hpExp := Block63488.hpExp797557, ht := by decide },
  { original := ⟨63615, by norm_num⟩, p := 797567, hp := Block63488.hp797567, r := 339750, t := 23681, hrt := by decide, hc1 := Block63488.hc1797567, hpExp := Block63488.hpExp797567, ht := by decide },
  { original := ⟨63616, by norm_num⟩, p := 797591, hp := Block63488.hp797591, r := 153383, t := 110393, hrt := by decide, hc1 := Block63488.hc1797591, hpExp := Block63488.hpExp797591, ht := by decide },
  { original := ⟨63617, by norm_num⟩, p := 797611, hp := Block63488.hp797611, r := 264802, t := 501362, hrt := by decide, hc1 := Block63488.hc1797611, hpExp := Block63488.hpExp797611, ht := by decide },
  { original := ⟨63618, by norm_num⟩, p := 797627, hp := Block63488.hp797627, r := 142901, t := 361935, hrt := by decide, hc1 := Block63488.hc1797627, hpExp := Block63488.hpExp797627, ht := by decide },
  { original := ⟨63619, by norm_num⟩, p := 797627, hp := Block63488.hp797627, r := 308641, t := 646613, hrt := by decide, hc1 := Block63488.hc1797627, hpExp := Block63488.hpExp797627, ht := by decide },
  { original := ⟨63620, by norm_num⟩, p := 797627, hp := Block63488.hp797627, r := 341596, t := 586706, hrt := by decide, hc1 := Block63488.hc1797627, hpExp := Block63488.hpExp797627, ht := by decide },
  { original := ⟨63621, by norm_num⟩, p := 797689, hp := Block63488.hp797689, r := 309021, t := 16959, hrt := by decide, hc1 := Block63488.hc1797689, hpExp := Block63488.hpExp797689, ht := by decide },
  { original := ⟨63622, by norm_num⟩, p := 797701, hp := Block63488.hp797701, r := 631558, t := 420356, hrt := by decide, hc1 := Block63488.hc1797701, hpExp := Block63488.hpExp797701, ht := by decide },
  { original := ⟨63623, by norm_num⟩, p := 797729, hp := Block63488.hp797729, r := 212489, t := 272402, hrt := by decide, hc1 := Block63488.hc1797729, hpExp := Block63488.hpExp797729, ht := by decide },
  { original := ⟨63624, by norm_num⟩, p := 797729, hp := Block63488.hp797729, r := 253715, t := 559696, hrt := by decide, hc1 := Block63488.hc1797729, hpExp := Block63488.hpExp797729, ht := by decide },
  { original := ⟨63625, by norm_num⟩, p := 797729, hp := Block63488.hp797729, r := 431005, t := 763360, hrt := by decide, hc1 := Block63488.hc1797729, hpExp := Block63488.hpExp797729, ht := by decide },
  { original := ⟨63626, by norm_num⟩, p := 797743, hp := Block63488.hp797743, r := 280750, t := 396072, hrt := by decide, hc1 := Block63488.hc1797743, hpExp := Block63488.hpExp797743, ht := by decide },
  { original := ⟨63627, by norm_num⟩, p := 797813, hp := Block63488.hp797813, r := 163078, t := 709697, hrt := by decide, hc1 := Block63488.hc1797813, hpExp := Block63488.hpExp797813, ht := by decide },
  { original := ⟨63628, by norm_num⟩, p := 797869, hp := Block63488.hp797869, r := 498162, t := 340050, hrt := by decide, hc1 := Block63488.hc1797869, hpExp := Block63488.hpExp797869, ht := by decide },
  { original := ⟨63629, by norm_num⟩, p := 797869, hp := Block63488.hp797869, r := 611166, t := 686073, hrt := by decide, hc1 := Block63488.hc1797869, hpExp := Block63488.hpExp797869, ht := by decide },
  { original := ⟨63630, by norm_num⟩, p := 797869, hp := Block63488.hp797869, r := 775594, t := 569615, hrt := by decide, hc1 := Block63488.hc1797869, hpExp := Block63488.hpExp797869, ht := by decide },
  { original := ⟨63631, by norm_num⟩, p := 797887, hp := Block63488.hp797887, r := 247762, t := 351663, hrt := by decide, hc1 := Block63488.hc1797887, hpExp := Block63488.hpExp797887, ht := by decide },
  { original := ⟨63632, by norm_num⟩, p := 797897, hp := Block63488.hp797897, r := 115820, t := 507782, hrt := by decide, hc1 := Block63488.hc1797897, hpExp := Block63488.hpExp797897, ht := by decide },
  { original := ⟨63633, by norm_num⟩, p := 797897, hp := Block63488.hp797897, r := 303838, t := 267565, hrt := by decide, hc1 := Block63488.hc1797897, hpExp := Block63488.hpExp797897, ht := by decide },
  { original := ⟨63634, by norm_num⟩, p := 797897, hp := Block63488.hp797897, r := 376025, t := 22550, hrt := by decide, hc1 := Block63488.hc1797897, hpExp := Block63488.hpExp797897, ht := by decide },
  { original := ⟨63635, by norm_num⟩, p := 797933, hp := Block63488.hp797933, r := 364965, t := 209528, hrt := by decide, hc1 := Block63488.hc1797933, hpExp := Block63488.hpExp797933, ht := by decide },
  { original := ⟨63636, by norm_num⟩, p := 797933, hp := Block63488.hp797933, r := 485110, t := 496665, hrt := by decide, hc1 := Block63488.hc1797933, hpExp := Block63488.hpExp797933, ht := by decide },
  { original := ⟨63637, by norm_num⟩, p := 797933, hp := Block63488.hp797933, r := 743076, t := 91740, hrt := by decide, hc1 := Block63488.hc1797933, hpExp := Block63488.hpExp797933, ht := by decide },
  { original := ⟨63638, by norm_num⟩, p := 797947, hp := Block63488.hp797947, r := 249419, t := 737477, hrt := by decide, hc1 := Block63488.hc1797947, hpExp := Block63488.hpExp797947, ht := by decide },
  { original := ⟨63639, by norm_num⟩, p := 797947, hp := Block63488.hp797947, r := 281109, t := 660632, hrt := by decide, hc1 := Block63488.hc1797947, hpExp := Block63488.hpExp797947, ht := by decide },
  { original := ⟨63640, by norm_num⟩, p := 797947, hp := Block63488.hp797947, r := 698194, t := 197785, hrt := by decide, hc1 := Block63488.hc1797947, hpExp := Block63488.hpExp797947, ht := by decide },
  { original := ⟨63641, by norm_num⟩, p := 797957, hp := Block63488.hp797957, r := 257365, t := 533391, hrt := by decide, hc1 := Block63488.hc1797957, hpExp := Block63488.hpExp797957, ht := by decide },
  { original := ⟨63642, by norm_num⟩, p := 798023, hp := Block63488.hp798023, r := 505795, t := 189688, hrt := by decide, hc1 := Block63488.hc1798023, hpExp := Block63488.hpExp798023, ht := by decide },
  { original := ⟨63643, by norm_num⟩, p := 798043, hp := Block63488.hp798043, r := 19551, t := 508970, hrt := by decide, hc1 := Block63488.hc1798043, hpExp := Block63488.hpExp798043, ht := by decide },
  { original := ⟨63644, by norm_num⟩, p := 798067, hp := Block63488.hp798067, r := 47981, t := 258807, hrt := by decide, hc1 := Block63488.hc1798067, hpExp := Block63488.hpExp798067, ht := by decide },
  { original := ⟨63645, by norm_num⟩, p := 798067, hp := Block63488.hp798067, r := 78872, t := 492246, hrt := by decide, hc1 := Block63488.hc1798067, hpExp := Block63488.hpExp798067, ht := by decide },
  { original := ⟨63646, by norm_num⟩, p := 798067, hp := Block63488.hp798067, r := 173931, t := 47014, hrt := by decide, hc1 := Block63488.hc1798067, hpExp := Block63488.hpExp798067, ht := by decide },
  { original := ⟨63647, by norm_num⟩, p := 798071, hp := Block63488.hp798071, r := 152060, t := 148147, hrt := by decide, hc1 := Block63488.hc1798071, hpExp := Block63488.hpExp798071, ht := by decide },
  { original := ⟨63648, by norm_num⟩, p := 798079, hp := Block63488.hp798079, r := 194068, t := 680241, hrt := by decide, hc1 := Block63488.hc1798079, hpExp := Block63488.hpExp798079, ht := by decide },
  { original := ⟨63649, by norm_num⟩, p := 798079, hp := Block63488.hp798079, r := 484096, t := 159496, hrt := by decide, hc1 := Block63488.hc1798079, hpExp := Block63488.hpExp798079, ht := by decide },
  { original := ⟨63650, by norm_num⟩, p := 798079, hp := Block63488.hp798079, r := 708990, t := 756421, hrt := by decide, hc1 := Block63488.hc1798079, hpExp := Block63488.hpExp798079, ht := by decide },
  { original := ⟨63651, by norm_num⟩, p := 798089, hp := Block63488.hp798089, r := 437851, t := 418718, hrt := by decide, hc1 := Block63488.hc1798089, hpExp := Block63488.hpExp798089, ht := by decide },
  { original := ⟨63652, by norm_num⟩, p := 798097, hp := Block63488.hp798097, r := 727433, t := 288070, hrt := by decide, hc1 := Block63488.hc1798097, hpExp := Block63488.hpExp798097, ht := by decide },
  { original := ⟨63653, by norm_num⟩, p := 798139, hp := Block63488.hp798139, r := 49450, t := 782067, hrt := by decide, hc1 := Block63488.hc1798139, hpExp := Block63488.hpExp798139, ht := by decide },
  { original := ⟨63654, by norm_num⟩, p := 798143, hp := Block63488.hp798143, r := 499665, t := 260623, hrt := by decide, hc1 := Block63488.hc1798143, hpExp := Block63488.hpExp798143, ht := by decide },
  { original := ⟨63655, by norm_num⟩, p := 798151, hp := Block63488.hp798151, r := 252453, t := 669369, hrt := by decide, hc1 := Block63488.hc1798151, hpExp := Block63488.hpExp798151, ht := by decide },
  { original := ⟨63656, by norm_num⟩, p := 798179, hp := Block63488.hp798179, r := 148504, t := 122933, hrt := by decide, hc1 := Block63488.hc1798179, hpExp := Block63488.hpExp798179, ht := by decide },
  { original := ⟨63657, by norm_num⟩, p := 798179, hp := Block63488.hp798179, r := 430750, t := 315309, hrt := by decide, hc1 := Block63488.hc1798179, hpExp := Block63488.hpExp798179, ht := by decide },
  { original := ⟨63658, by norm_num⟩, p := 798179, hp := Block63488.hp798179, r := 791606, t := 359937, hrt := by decide, hc1 := Block63488.hc1798179, hpExp := Block63488.hpExp798179, ht := by decide },
  { original := ⟨63659, by norm_num⟩, p := 798197, hp := Block63488.hp798197, r := 11768, t := 69409, hrt := by decide, hc1 := Block63488.hc1798197, hpExp := Block63488.hpExp798197, ht := by decide },
  { original := ⟨63660, by norm_num⟩, p := 798199, hp := Block63488.hp798199, r := 19701, t := 602357, hrt := by decide, hc1 := Block63488.hc1798199, hpExp := Block63488.hpExp798199, ht := by decide },
  { original := ⟨63661, by norm_num⟩, p := 798221, hp := Block63488.hp798221, r := 141236, t := 373497, hrt := by decide, hc1 := Block63488.hc1798221, hpExp := Block63488.hpExp798221, ht := by decide },
  { original := ⟨63662, by norm_num⟩, p := 798221, hp := Block63488.hp798221, r := 186441, t := 291899, hrt := by decide, hc1 := Block63488.hc1798221, hpExp := Block63488.hpExp798221, ht := by decide },
  { original := ⟨63663, by norm_num⟩, p := 798221, hp := Block63488.hp798221, r := 486199, t := 132825, hrt := by decide, hc1 := Block63488.hc1798221, hpExp := Block63488.hpExp798221, ht := by decide },
  { original := ⟨63664, by norm_num⟩, p := 798251, hp := Block63488.hp798251, r := 780417, t := 402948, hrt := by decide, hc1 := Block63488.hc1798251, hpExp := Block63488.hpExp798251, ht := by decide },
  { original := ⟨63665, by norm_num⟩, p := 798319, hp := Block63488.hp798319, r := 107458, t := 702755, hrt := by decide, hc1 := Block63488.hc1798319, hpExp := Block63488.hpExp798319, ht := by decide },
  { original := ⟨63666, by norm_num⟩, p := 798331, hp := Block63488.hp798331, r := 643103, t := 299852, hrt := by decide, hc1 := Block63488.hc1798331, hpExp := Block63488.hpExp798331, ht := by decide },
  { original := ⟨63667, by norm_num⟩, p := 798403, hp := Block63488.hp798403, r := 515339, t := 494101, hrt := by decide, hc1 := Block63488.hc1798403, hpExp := Block63488.hpExp798403, ht := by decide },
  { original := ⟨63668, by norm_num⟩, p := 798409, hp := Block63488.hp798409, r := 480719, t := 530847, hrt := by decide, hc1 := Block63488.hc1798409, hpExp := Block63488.hpExp798409, ht := by decide },
  { original := ⟨63669, by norm_num⟩, p := 798443, hp := Block63488.hp798443, r := 505691, t := 491221, hrt := by decide, hc1 := Block63488.hc1798443, hpExp := Block63488.hpExp798443, ht := by decide },
  { original := ⟨63670, by norm_num⟩, p := 798451, hp := Block63488.hp798451, r := 349794, t := 495481, hrt := by decide, hc1 := Block63488.hc1798451, hpExp := Block63488.hpExp798451, ht := by decide },
  { original := ⟨63671, by norm_num⟩, p := 798487, hp := Block63488.hp798487, r := 518023, t := 140145, hrt := by decide, hc1 := Block63488.hc1798487, hpExp := Block63488.hpExp798487, ht := by decide },
  { original := ⟨63672, by norm_num⟩, p := 798503, hp := Block63488.hp798503, r := 18534, t := 513725, hrt := by decide, hc1 := Block63488.hc1798503, hpExp := Block63488.hpExp798503, ht := by decide },
  { original := ⟨63673, by norm_num⟩, p := 798503, hp := Block63488.hp798503, r := 548114, t := 221702, hrt := by decide, hc1 := Block63488.hc1798503, hpExp := Block63488.hpExp798503, ht := by decide },
  { original := ⟨63674, by norm_num⟩, p := 798503, hp := Block63488.hp798503, r := 658532, t := 63076, hrt := by decide, hc1 := Block63488.hc1798503, hpExp := Block63488.hpExp798503, ht := by decide },
  { original := ⟨63675, by norm_num⟩, p := 798521, hp := Block63488.hp798521, r := 238191, t := 417601, hrt := by decide, hc1 := Block63488.hc1798521, hpExp := Block63488.hpExp798521, ht := by decide },
  { original := ⟨63676, by norm_num⟩, p := 798527, hp := Block63488.hp798527, r := 457527, t := 680319, hrt := by decide, hc1 := Block63488.hc1798527, hpExp := Block63488.hpExp798527, ht := by decide },
  { original := ⟨63677, by norm_num⟩, p := 798533, hp := Block63488.hp798533, r := 223145, t := 257536, hrt := by decide, hc1 := Block63488.hc1798533, hpExp := Block63488.hpExp798533, ht := by decide },
  { original := ⟨63678, by norm_num⟩, p := 798641, hp := Block63488.hp798641, r := 523128, t := 23759, hrt := by decide, hc1 := Block63488.hc1798641, hpExp := Block63488.hpExp798641, ht := by decide },
  { original := ⟨63679, by norm_num⟩, p := 798647, hp := Block63488.hp798647, r := 620089, t := 17169, hrt := by decide, hc1 := Block63488.hc1798647, hpExp := Block63488.hpExp798647, ht := by decide },
  { original := ⟨63680, by norm_num⟩, p := 798649, hp := Block63488.hp798649, r := 684951, t := 495086, hrt := by decide, hc1 := Block63488.hc1798649, hpExp := Block63488.hpExp798649, ht := by decide },
  { original := ⟨63681, by norm_num⟩, p := 798667, hp := Block63488.hp798667, r := 305495, t := 214637, hrt := by decide, hc1 := Block63488.hc1798667, hpExp := Block63488.hpExp798667, ht := by decide },
  { original := ⟨63682, by norm_num⟩, p := 798667, hp := Block63488.hp798667, r := 486243, t := 202414, hrt := by decide, hc1 := Block63488.hc1798667, hpExp := Block63488.hpExp798667, ht := by decide },
  { original := ⟨63683, by norm_num⟩, p := 798667, hp := Block63488.hp798667, r := 648709, t := 381616, hrt := by decide, hc1 := Block63488.hc1798667, hpExp := Block63488.hpExp798667, ht := by decide },
  { original := ⟨63684, by norm_num⟩, p := 798697, hp := Block63488.hp798697, r := 690412, t := 190320, hrt := by decide, hc1 := Block63488.hc1798697, hpExp := Block63488.hpExp798697, ht := by decide },
  { original := ⟨63685, by norm_num⟩, p := 798713, hp := Block63488.hp798713, r := 99059, t := 356379, hrt := by decide, hc1 := Block63488.hc1798713, hpExp := Block63488.hpExp798713, ht := by decide },
  { original := ⟨63686, by norm_num⟩, p := 798727, hp := Block63488.hp798727, r := 200605, t := 153334, hrt := by decide, hc1 := Block63488.hc1798727, hpExp := Block63488.hpExp798727, ht := by decide },
  { original := ⟨63687, by norm_num⟩, p := 798737, hp := Block63488.hp798737, r := 742988, t := 128407, hrt := by decide, hc1 := Block63488.hc1798737, hpExp := Block63488.hpExp798737, ht := by decide },
  { original := ⟨63688, by norm_num⟩, p := 798757, hp := Block63488.hp798757, r := 21718, t := 747971, hrt := by decide, hc1 := Block63488.hc1798757, hpExp := Block63488.hpExp798757, ht := by decide },
  { original := ⟨63689, by norm_num⟩, p := 798799, hp := Block63488.hp798799, r := 37209, t := 716837, hrt := by decide, hc1 := Block63488.hc1798799, hpExp := Block63488.hpExp798799, ht := by decide },
  { original := ⟨63690, by norm_num⟩, p := 798799, hp := Block63488.hp798799, r := 291321, t := 300149, hrt := by decide, hc1 := Block63488.hc1798799, hpExp := Block63488.hpExp798799, ht := by decide },
  { original := ⟨63691, by norm_num⟩, p := 798799, hp := Block63488.hp798799, r := 749956, t := 580612, hrt := by decide, hc1 := Block63488.hc1798799, hpExp := Block63488.hpExp798799, ht := by decide },
  { original := ⟨63692, by norm_num⟩, p := 798823, hp := Block63488.hp798823, r := 633773, t := 199122, hrt := by decide, hc1 := Block63488.hc1798823, hpExp := Block63488.hpExp798823, ht := by decide },
  { original := ⟨63693, by norm_num⟩, p := 798887, hp := Block63488.hp798887, r := 328311, t := 399117, hrt := by decide, hc1 := Block63488.hc1798887, hpExp := Block63488.hpExp798887, ht := by decide },
  { original := ⟨63694, by norm_num⟩, p := 798923, hp := Block63488.hp798923, r := 194837, t := 155204, hrt := by decide, hc1 := Block63488.hc1798923, hpExp := Block63488.hpExp798923, ht := by decide },
  { original := ⟨63695, by norm_num⟩, p := 798929, hp := Block63488.hp798929, r := 277409, t := 18377, hrt := by decide, hc1 := Block63488.hc1798929, hpExp := Block63488.hpExp798929, ht := by decide },
  { original := ⟨63696, by norm_num⟩, p := 798929, hp := Block63488.hp798929, r := 411865, t := 223475, hrt := by decide, hc1 := Block63488.hc1798929, hpExp := Block63488.hpExp798929, ht := by decide },
  { original := ⟨63697, by norm_num⟩, p := 798929, hp := Block63488.hp798929, r := 675244, t := 557077, hrt := by decide, hc1 := Block63488.hc1798929, hpExp := Block63488.hpExp798929, ht := by decide },
  { original := ⟨63698, by norm_num⟩, p := 798937, hp := Block63488.hp798937, r := 495265, t := 197340, hrt := by decide, hc1 := Block63488.hc1798937, hpExp := Block63488.hpExp798937, ht := by decide },
  { original := ⟨63699, by norm_num⟩, p := 798961, hp := Block63488.hp798961, r := 270650, t := 170926, hrt := by decide, hc1 := Block63488.hc1798961, hpExp := Block63488.hpExp798961, ht := by decide },
  { original := ⟨63700, by norm_num⟩, p := 798961, hp := Block63488.hp798961, r := 768297, t := 536909, hrt := by decide, hc1 := Block63488.hc1798961, hpExp := Block63488.hpExp798961, ht := by decide },
  { original := ⟨63701, by norm_num⟩, p := 798961, hp := Block63488.hp798961, r := 787386, t := 91126, hrt := by decide, hc1 := Block63488.hc1798961, hpExp := Block63488.hpExp798961, ht := by decide },
  { original := ⟨63702, by norm_num⟩, p := 799003, hp := Block63488.hp799003, r := 347356, t := 770057, hrt := by decide, hc1 := Block63488.hc1799003, hpExp := Block63488.hpExp799003, ht := by decide },
  { original := ⟨63703, by norm_num⟩, p := 799003, hp := Block63488.hp799003, r := 476418, t := 753032, hrt := by decide, hc1 := Block63488.hc1799003, hpExp := Block63488.hpExp799003, ht := by decide },
  { original := ⟨63704, by norm_num⟩, p := 799003, hp := Block63488.hp799003, r := 670014, t := 74917, hrt := by decide, hc1 := Block63488.hc1799003, hpExp := Block63488.hpExp799003, ht := by decide },
  { original := ⟨63705, by norm_num⟩, p := 799021, hp := Block63488.hp799021, r := 392622, t := 177299, hrt := by decide, hc1 := Block63488.hc1799021, hpExp := Block63488.hpExp799021, ht := by decide },
  { original := ⟨63706, by norm_num⟩, p := 799021, hp := Block63488.hp799021, r := 502790, t := 97773, hrt := by decide, hc1 := Block63488.hc1799021, hpExp := Block63488.hpExp799021, ht := by decide },
  { original := ⟨63707, by norm_num⟩, p := 799021, hp := Block63488.hp799021, r := 561862, t := 523949, hrt := by decide, hc1 := Block63488.hc1799021, hpExp := Block63488.hpExp799021, ht := by decide },
  { original := ⟨63708, by norm_num⟩, p := 799031, hp := Block63488.hp799031, r := 301622, t := 743026, hrt := by decide, hc1 := Block63488.hc1799031, hpExp := Block63488.hpExp799031, ht := by decide },
  { original := ⟨63709, by norm_num⟩, p := 799061, hp := Block63488.hp799061, r := 334122, t := 11580, hrt := by decide, hc1 := Block63488.hc1799061, hpExp := Block63488.hpExp799061, ht := by decide },
  { original := ⟨63710, by norm_num⟩, p := 799061, hp := Block63488.hp799061, r := 363839, t := 793056, hrt := by decide, hc1 := Block63488.hc1799061, hpExp := Block63488.hpExp799061, ht := by decide },
  { original := ⟨63711, by norm_num⟩, p := 799061, hp := Block63488.hp799061, r := 557368, t := 793486, hrt := by decide, hc1 := Block63488.hc1799061, hpExp := Block63488.hpExp799061, ht := by decide },
  { original := ⟨63712, by norm_num⟩, p := 799063, hp := Block63488.hp799063, r := 553549, t := 720672, hrt := by decide, hc1 := Block63488.hc1799063, hpExp := Block63488.hpExp799063, ht := by decide },
  { original := ⟨63713, by norm_num⟩, p := 799091, hp := Block63488.hp799091, r := 593644, t := 521513, hrt := by decide, hc1 := Block63488.hc1799091, hpExp := Block63488.hpExp799091, ht := by decide },
  { original := ⟨63714, by norm_num⟩, p := 799093, hp := Block63488.hp799093, r := 298447, t := 477304, hrt := by decide, hc1 := Block63488.hc1799093, hpExp := Block63488.hpExp799093, ht := by decide },
  { original := ⟨63715, by norm_num⟩, p := 799103, hp := Block63488.hp799103, r := 634490, t := 751864, hrt := by decide, hc1 := Block63488.hc1799103, hpExp := Block63488.hpExp799103, ht := by decide },
  { original := ⟨63716, by norm_num⟩, p := 799147, hp := Block63488.hp799147, r := 166505, t := 650318, hrt := by decide, hc1 := Block63488.hc1799147, hpExp := Block63488.hpExp799147, ht := by decide },
  { original := ⟨63717, by norm_num⟩, p := 799151, hp := Block63488.hp799151, r := 119689, t := 516852, hrt := by decide, hc1 := Block63488.hc1799151, hpExp := Block63488.hpExp799151, ht := by decide },
  { original := ⟨63718, by norm_num⟩, p := 799151, hp := Block63488.hp799151, r := 133438, t := 414008, hrt := by decide, hc1 := Block63488.hc1799151, hpExp := Block63488.hpExp799151, ht := by decide },
  { original := ⟨63719, by norm_num⟩, p := 799151, hp := Block63488.hp799151, r := 464880, t := 667442, hrt := by decide, hc1 := Block63488.hc1799151, hpExp := Block63488.hpExp799151, ht := by decide },
  { original := ⟨63720, by norm_num⟩, p := 799219, hp := Block63488.hp799219, r := 33228, t := 404752, hrt := by decide, hc1 := Block63488.hc1799219, hpExp := Block63488.hpExp799219, ht := by decide },
  { original := ⟨63721, by norm_num⟩, p := 799223, hp := Block63488.hp799223, r := 677716, t := 643616, hrt := by decide, hc1 := Block63488.hc1799223, hpExp := Block63488.hpExp799223, ht := by decide },
  { original := ⟨63722, by norm_num⟩, p := 799259, hp := Block63488.hp799259, r := 378858, t := 37367, hrt := by decide, hc1 := Block63488.hc1799259, hpExp := Block63488.hpExp799259, ht := by decide },
  { original := ⟨63723, by norm_num⟩, p := 799259, hp := Block63488.hp799259, r := 569814, t := 446866, hrt := by decide, hc1 := Block63488.hc1799259, hpExp := Block63488.hpExp799259, ht := by decide },
  { original := ⟨63724, by norm_num⟩, p := 799259, hp := Block63488.hp799259, r := 756461, t := 315026, hrt := by decide, hc1 := Block63488.hc1799259, hpExp := Block63488.hpExp799259, ht := by decide },
  { original := ⟨63725, by norm_num⟩, p := 799291, hp := Block63488.hp799291, r := 566330, t := 574431, hrt := by decide, hc1 := Block63488.hc1799291, hpExp := Block63488.hpExp799291, ht := by decide },
  { original := ⟨63726, by norm_num⟩, p := 799303, hp := Block63488.hp799303, r := 742886, t := 164550, hrt := by decide, hc1 := Block63488.hc1799303, hpExp := Block63488.hpExp799303, ht := by decide },
  { original := ⟨63727, by norm_num⟩, p := 799307, hp := Block63488.hp799307, r := 140387, t := 589715, hrt := by decide, hc1 := Block63488.hc1799307, hpExp := Block63488.hpExp799307, ht := by decide },
  { original := ⟨63728, by norm_num⟩, p := 799307, hp := Block63488.hp799307, r := 266243, t := 89063, hrt := by decide, hc1 := Block63488.hc1799307, hpExp := Block63488.hpExp799307, ht := by decide },
  { original := ⟨63729, by norm_num⟩, p := 799307, hp := Block63488.hp799307, r := 535823, t := 120529, hrt := by decide, hc1 := Block63488.hc1799307, hpExp := Block63488.hpExp799307, ht := by decide },
  { original := ⟨63730, by norm_num⟩, p := 799343, hp := Block63488.hp799343, r := 500791, t := 632399, hrt := by decide, hc1 := Block63488.hc1799343, hpExp := Block63488.hpExp799343, ht := by decide },
  { original := ⟨63731, by norm_num⟩, p := 799343, hp := Block63488.hp799343, r := 558706, t := 683981, hrt := by decide, hc1 := Block63488.hc1799343, hpExp := Block63488.hpExp799343, ht := by decide },
  { original := ⟨63732, by norm_num⟩, p := 799343, hp := Block63488.hp799343, r := 591347, t := 282306, hrt := by decide, hc1 := Block63488.hc1799343, hpExp := Block63488.hpExp799343, ht := by decide },
  { original := ⟨63733, by norm_num⟩, p := 799361, hp := Block63488.hp799361, r := 99489, t := 167958, hrt := by decide, hc1 := Block63488.hc1799361, hpExp := Block63488.hpExp799361, ht := by decide },
  { original := ⟨63734, by norm_num⟩, p := 799361, hp := Block63488.hp799361, r := 301493, t := 396995, hrt := by decide, hc1 := Block63488.hc1799361, hpExp := Block63488.hpExp799361, ht := by decide },
  { original := ⟨63735, by norm_num⟩, p := 799361, hp := Block63488.hp799361, r := 315070, t := 234408, hrt := by decide, hc1 := Block63488.hc1799361, hpExp := Block63488.hpExp799361, ht := by decide },
  { original := ⟨63736, by norm_num⟩, p := 799363, hp := Block63488.hp799363, r := 64164, t := 124999, hrt := by decide, hc1 := Block63488.hc1799363, hpExp := Block63488.hpExp799363, ht := by decide },
  { original := ⟨63737, by norm_num⟩, p := 799369, hp := Block63488.hp799369, r := 763731, t := 617008, hrt := by decide, hc1 := Block63488.hc1799369, hpExp := Block63488.hpExp799369, ht := by decide },
  { original := ⟨63738, by norm_num⟩, p := 799417, hp := Block63488.hp799417, r := 436147, t := 796559, hrt := by decide, hc1 := Block63488.hc1799417, hpExp := Block63488.hpExp799417, ht := by decide },
  { original := ⟨63739, by norm_num⟩, p := 799427, hp := Block63488.hp799427, r := 142836, t := 77596, hrt := by decide, hc1 := Block63488.hc1799427, hpExp := Block63488.hpExp799427, ht := by decide },
  { original := ⟨63740, by norm_num⟩, p := 799441, hp := Block63488.hp799441, r := 501078, t := 645234, hrt := by decide, hc1 := Block63488.hc1799441, hpExp := Block63488.hpExp799441, ht := by decide },
  { original := ⟨63741, by norm_num⟩, p := 799471, hp := Block63488.hp799471, r := 84523, t := 386656, hrt := by decide, hc1 := Block63488.hc1799471, hpExp := Block63488.hpExp799471, ht := by decide },
  { original := ⟨63742, by norm_num⟩, p := 799481, hp := Block63488.hp799481, r := 52618, t := 85116, hrt := by decide, hc1 := Block63488.hc1799481, hpExp := Block63488.hpExp799481, ht := by decide },
  { original := ⟨63743, by norm_num⟩, p := 799489, hp := Block63488.hp799489, r := 375231, t := 536908, hrt := by decide, hc1 := Block63488.hc1799489, hpExp := Block63488.hpExp799489, ht := by decide },
  { original := ⟨63744, by norm_num⟩, p := 799507, hp := Block63488.hp799507, r := 682948, t := 344097, hrt := by decide, hc1 := Block63488.hc1799507, hpExp := Block63488.hpExp799507, ht := by decide },
  { original := ⟨63745, by norm_num⟩, p := 799523, hp := Block63488.hp799523, r := 31612, t := 40407, hrt := by decide, hc1 := Block63488.hc1799523, hpExp := Block63488.hpExp799523, ht := by decide },
  { original := ⟨63746, by norm_num⟩, p := 799529, hp := Block63488.hp799529, r := 68094, t := 23357, hrt := by decide, hc1 := Block63488.hc1799529, hpExp := Block63488.hpExp799529, ht := by decide },
  { original := ⟨63747, by norm_num⟩, p := 799543, hp := Block63488.hp799543, r := 245448, t := 280788, hrt := by decide, hc1 := Block63488.hc1799543, hpExp := Block63488.hpExp799543, ht := by decide },
  { original := ⟨63748, by norm_num⟩, p := 799543, hp := Block63488.hp799543, r := 586456, t := 684106, hrt := by decide, hc1 := Block63488.hc1799543, hpExp := Block63488.hpExp799543, ht := by decide },
  { original := ⟨63749, by norm_num⟩, p := 799543, hp := Block63488.hp799543, r := 679339, t := 634192, hrt := by decide, hc1 := Block63488.hc1799543, hpExp := Block63488.hpExp799543, ht := by decide },
  { original := ⟨63750, by norm_num⟩, p := 799553, hp := Block63488.hp799553, r := 443049, t := 337601, hrt := by decide, hc1 := Block63488.hc1799553, hpExp := Block63488.hpExp799553, ht := by decide },
  { original := ⟨63751, by norm_num⟩, p := 799573, hp := Block63488.hp799573, r := 165141, t := 427956, hrt := by decide, hc1 := Block63488.hc1799573, hpExp := Block63488.hpExp799573, ht := by decide },
  { original := ⟨63752, by norm_num⟩, p := 799609, hp := Block63488.hp799609, r := 363682, t := 685500, hrt := by decide, hc1 := Block63488.hc1799609, hpExp := Block63488.hpExp799609, ht := by decide },
  { original := ⟨63753, by norm_num⟩, p := 799621, hp := Block63488.hp799621, r := 169559, t := 171919, hrt := by decide, hc1 := Block63488.hc1799621, hpExp := Block63488.hpExp799621, ht := by decide },
  { original := ⟨63754, by norm_num⟩, p := 799633, hp := Block63488.hp799633, r := 428396, t := 270718, hrt := by decide, hc1 := Block63488.hc1799633, hpExp := Block63488.hpExp799633, ht := by decide },
  { original := ⟨63755, by norm_num⟩, p := 799637, hp := Block63488.hp799637, r := 682074, t := 368256, hrt := by decide, hc1 := Block63488.hc1799637, hpExp := Block63488.hpExp799637, ht := by decide },
  { original := ⟨63756, by norm_num⟩, p := 799651, hp := Block63488.hp799651, r := 130071, t := 589238, hrt := by decide, hc1 := Block63488.hc1799651, hpExp := Block63488.hpExp799651, ht := by decide },
  { original := ⟨63757, by norm_num⟩, p := 799657, hp := Block63488.hp799657, r := 432235, t := 237670, hrt := by decide, hc1 := Block63488.hc1799657, hpExp := Block63488.hpExp799657, ht := by decide },
  { original := ⟨63758, by norm_num⟩, p := 799661, hp := Block63488.hp799661, r := 306977, t := 619297, hrt := by decide, hc1 := Block63488.hc1799661, hpExp := Block63488.hpExp799661, ht := by decide },
  { original := ⟨63759, by norm_num⟩, p := 799727, hp := Block63488.hp799727, r := 490683, t := 395404, hrt := by decide, hc1 := Block63488.hc1799727, hpExp := Block63488.hpExp799727, ht := by decide },
  { original := ⟨63760, by norm_num⟩, p := 799739, hp := Block63488.hp799739, r := 234171, t := 447288, hrt := by decide, hc1 := Block63488.hc1799739, hpExp := Block63488.hpExp799739, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime63488 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert63488 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert63488_original : CertSeq 63488 cert63488 := by intro i; fin_cases i <;> rfl

theorem cert63488_rawRoot (i : Fin 256) : rawEval (cert63488 i).p (cert63488 i).r = 0 := by
  exact cert_rawRoot (cert63488 i)

@[simp] theorem prime63488_absNorm (i : Fin 256) :
    (prime63488 i).asIdeal.absNorm = (cert63488 i).p := by
  simp [prime63488]

@[simp] theorem prime63488_inertiaDeg (i : Fin 256) :
    (prime63488 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime63488]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert63488_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert63488_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime63488_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime63488_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
