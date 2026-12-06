import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block17664
theorem hp195977 : Nat.Prime 195977 := by norm_num
theorem hc1195977 : (K28Cubic.c1 : ZMod 195977) ≠ 0 := by decide
theorem hpExp195977 : ¬ 195977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195991 : Nat.Prime 195991 := by norm_num
theorem hc1195991 : (K28Cubic.c1 : ZMod 195991) ≠ 0 := by decide
theorem hpExp195991 : ¬ 195991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp195997 : Nat.Prime 195997 := by norm_num
theorem hc1195997 : (K28Cubic.c1 : ZMod 195997) ≠ 0 := by decide
theorem hpExp195997 : ¬ 195997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 195997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196039 : Nat.Prime 196039 := by norm_num
theorem hc1196039 : (K28Cubic.c1 : ZMod 196039) ≠ 0 := by decide
theorem hpExp196039 : ¬ 196039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196043 : Nat.Prime 196043 := by norm_num
theorem hc1196043 : (K28Cubic.c1 : ZMod 196043) ≠ 0 := by decide
theorem hpExp196043 : ¬ 196043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196051 : Nat.Prime 196051 := by norm_num
theorem hc1196051 : (K28Cubic.c1 : ZMod 196051) ≠ 0 := by decide
theorem hpExp196051 : ¬ 196051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196081 : Nat.Prime 196081 := by norm_num
theorem hc1196081 : (K28Cubic.c1 : ZMod 196081) ≠ 0 := by decide
theorem hpExp196081 : ¬ 196081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196087 : Nat.Prime 196087 := by norm_num
theorem hc1196087 : (K28Cubic.c1 : ZMod 196087) ≠ 0 := by decide
theorem hpExp196087 : ¬ 196087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196159 : Nat.Prime 196159 := by norm_num
theorem hc1196159 : (K28Cubic.c1 : ZMod 196159) ≠ 0 := by decide
theorem hpExp196159 : ¬ 196159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196171 : Nat.Prime 196171 := by norm_num
theorem hc1196171 : (K28Cubic.c1 : ZMod 196171) ≠ 0 := by decide
theorem hpExp196171 : ¬ 196171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196177 : Nat.Prime 196177 := by norm_num
theorem hc1196177 : (K28Cubic.c1 : ZMod 196177) ≠ 0 := by decide
theorem hpExp196177 : ¬ 196177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196181 : Nat.Prime 196181 := by norm_num
theorem hc1196181 : (K28Cubic.c1 : ZMod 196181) ≠ 0 := by decide
theorem hpExp196181 : ¬ 196181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196193 : Nat.Prime 196193 := by norm_num
theorem hc1196193 : (K28Cubic.c1 : ZMod 196193) ≠ 0 := by decide
theorem hpExp196193 : ¬ 196193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196277 : Nat.Prime 196277 := by norm_num
theorem hc1196277 : (K28Cubic.c1 : ZMod 196277) ≠ 0 := by decide
theorem hpExp196277 : ¬ 196277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196279 : Nat.Prime 196279 := by norm_num
theorem hc1196279 : (K28Cubic.c1 : ZMod 196279) ≠ 0 := by decide
theorem hpExp196279 : ¬ 196279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196303 : Nat.Prime 196303 := by norm_num
theorem hc1196303 : (K28Cubic.c1 : ZMod 196303) ≠ 0 := by decide
theorem hpExp196303 : ¬ 196303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196307 : Nat.Prime 196307 := by norm_num
theorem hc1196307 : (K28Cubic.c1 : ZMod 196307) ≠ 0 := by decide
theorem hpExp196307 : ¬ 196307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196331 : Nat.Prime 196331 := by norm_num
theorem hc1196331 : (K28Cubic.c1 : ZMod 196331) ≠ 0 := by decide
theorem hpExp196331 : ¬ 196331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196387 : Nat.Prime 196387 := by norm_num
theorem hc1196387 : (K28Cubic.c1 : ZMod 196387) ≠ 0 := by decide
theorem hpExp196387 : ¬ 196387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196459 : Nat.Prime 196459 := by norm_num
theorem hc1196459 : (K28Cubic.c1 : ZMod 196459) ≠ 0 := by decide
theorem hpExp196459 : ¬ 196459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196499 : Nat.Prime 196499 := by norm_num
theorem hc1196499 : (K28Cubic.c1 : ZMod 196499) ≠ 0 := by decide
theorem hpExp196499 : ¬ 196499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196501 : Nat.Prime 196501 := by norm_num
theorem hc1196501 : (K28Cubic.c1 : ZMod 196501) ≠ 0 := by decide
theorem hpExp196501 : ¬ 196501 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196501 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196519 : Nat.Prime 196519 := by norm_num
theorem hc1196519 : (K28Cubic.c1 : ZMod 196519) ≠ 0 := by decide
theorem hpExp196519 : ¬ 196519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196541 : Nat.Prime 196541 := by norm_num
theorem hc1196541 : (K28Cubic.c1 : ZMod 196541) ≠ 0 := by decide
theorem hpExp196541 : ¬ 196541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196549 : Nat.Prime 196549 := by norm_num
theorem hc1196549 : (K28Cubic.c1 : ZMod 196549) ≠ 0 := by decide
theorem hpExp196549 : ¬ 196549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196561 : Nat.Prime 196561 := by norm_num
theorem hc1196561 : (K28Cubic.c1 : ZMod 196561) ≠ 0 := by decide
theorem hpExp196561 : ¬ 196561 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196561 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196579 : Nat.Prime 196579 := by norm_num
theorem hc1196579 : (K28Cubic.c1 : ZMod 196579) ≠ 0 := by decide
theorem hpExp196579 : ¬ 196579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196583 : Nat.Prime 196583 := by norm_num
theorem hc1196583 : (K28Cubic.c1 : ZMod 196583) ≠ 0 := by decide
theorem hpExp196583 : ¬ 196583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196597 : Nat.Prime 196597 := by norm_num
theorem hc1196597 : (K28Cubic.c1 : ZMod 196597) ≠ 0 := by decide
theorem hpExp196597 : ¬ 196597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196661 : Nat.Prime 196661 := by norm_num
theorem hc1196661 : (K28Cubic.c1 : ZMod 196661) ≠ 0 := by decide
theorem hpExp196661 : ¬ 196661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196663 : Nat.Prime 196663 := by norm_num
theorem hc1196663 : (K28Cubic.c1 : ZMod 196663) ≠ 0 := by decide
theorem hpExp196663 : ¬ 196663 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196663 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196681 : Nat.Prime 196681 := by norm_num
theorem hc1196681 : (K28Cubic.c1 : ZMod 196681) ≠ 0 := by decide
theorem hpExp196681 : ¬ 196681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196709 : Nat.Prime 196709 := by norm_num
theorem hc1196709 : (K28Cubic.c1 : ZMod 196709) ≠ 0 := by decide
theorem hpExp196709 : ¬ 196709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196727 : Nat.Prime 196727 := by norm_num
theorem hc1196727 : (K28Cubic.c1 : ZMod 196727) ≠ 0 := by decide
theorem hpExp196727 : ¬ 196727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196739 : Nat.Prime 196739 := by norm_num
theorem hc1196739 : (K28Cubic.c1 : ZMod 196739) ≠ 0 := by decide
theorem hpExp196739 : ¬ 196739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196751 : Nat.Prime 196751 := by norm_num
theorem hc1196751 : (K28Cubic.c1 : ZMod 196751) ≠ 0 := by decide
theorem hpExp196751 : ¬ 196751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196769 : Nat.Prime 196769 := by norm_num
theorem hc1196769 : (K28Cubic.c1 : ZMod 196769) ≠ 0 := by decide
theorem hpExp196769 : ¬ 196769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196799 : Nat.Prime 196799 := by norm_num
theorem hc1196799 : (K28Cubic.c1 : ZMod 196799) ≠ 0 := by decide
theorem hpExp196799 : ¬ 196799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196817 : Nat.Prime 196817 := by norm_num
theorem hc1196817 : (K28Cubic.c1 : ZMod 196817) ≠ 0 := by decide
theorem hpExp196817 : ¬ 196817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196837 : Nat.Prime 196837 := by norm_num
theorem hc1196837 : (K28Cubic.c1 : ZMod 196837) ≠ 0 := by decide
theorem hpExp196837 : ¬ 196837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196871 : Nat.Prime 196871 := by norm_num
theorem hc1196871 : (K28Cubic.c1 : ZMod 196871) ≠ 0 := by decide
theorem hpExp196871 : ¬ 196871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196873 : Nat.Prime 196873 := by norm_num
theorem hc1196873 : (K28Cubic.c1 : ZMod 196873) ≠ 0 := by decide
theorem hpExp196873 : ¬ 196873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196901 : Nat.Prime 196901 := by norm_num
theorem hc1196901 : (K28Cubic.c1 : ZMod 196901) ≠ 0 := by decide
theorem hpExp196901 : ¬ 196901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196907 : Nat.Prime 196907 := by norm_num
theorem hc1196907 : (K28Cubic.c1 : ZMod 196907) ≠ 0 := by decide
theorem hpExp196907 : ¬ 196907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196919 : Nat.Prime 196919 := by norm_num
theorem hc1196919 : (K28Cubic.c1 : ZMod 196919) ≠ 0 := by decide
theorem hpExp196919 : ¬ 196919 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196919 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196991 : Nat.Prime 196991 := by norm_num
theorem hc1196991 : (K28Cubic.c1 : ZMod 196991) ≠ 0 := by decide
theorem hpExp196991 : ¬ 196991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp196993 : Nat.Prime 196993 := by norm_num
theorem hc1196993 : (K28Cubic.c1 : ZMod 196993) ≠ 0 := by decide
theorem hpExp196993 : ¬ 196993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 196993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197003 : Nat.Prime 197003 := by norm_num
theorem hc1197003 : (K28Cubic.c1 : ZMod 197003) ≠ 0 := by decide
theorem hpExp197003 : ¬ 197003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197009 : Nat.Prime 197009 := by norm_num
theorem hc1197009 : (K28Cubic.c1 : ZMod 197009) ≠ 0 := by decide
theorem hpExp197009 : ¬ 197009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197023 : Nat.Prime 197023 := by norm_num
theorem hc1197023 : (K28Cubic.c1 : ZMod 197023) ≠ 0 := by decide
theorem hpExp197023 : ¬ 197023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197033 : Nat.Prime 197033 := by norm_num
theorem hc1197033 : (K28Cubic.c1 : ZMod 197033) ≠ 0 := by decide
theorem hpExp197033 : ¬ 197033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197059 : Nat.Prime 197059 := by norm_num
theorem hc1197059 : (K28Cubic.c1 : ZMod 197059) ≠ 0 := by decide
theorem hpExp197059 : ¬ 197059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197063 : Nat.Prime 197063 := by norm_num
theorem hc1197063 : (K28Cubic.c1 : ZMod 197063) ≠ 0 := by decide
theorem hpExp197063 : ¬ 197063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197089 : Nat.Prime 197089 := by norm_num
theorem hc1197089 : (K28Cubic.c1 : ZMod 197089) ≠ 0 := by decide
theorem hpExp197089 : ¬ 197089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197123 : Nat.Prime 197123 := by norm_num
theorem hc1197123 : (K28Cubic.c1 : ZMod 197123) ≠ 0 := by decide
theorem hpExp197123 : ¬ 197123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197137 : Nat.Prime 197137 := by norm_num
theorem hc1197137 : (K28Cubic.c1 : ZMod 197137) ≠ 0 := by decide
theorem hpExp197137 : ¬ 197137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197147 : Nat.Prime 197147 := by norm_num
theorem hc1197147 : (K28Cubic.c1 : ZMod 197147) ≠ 0 := by decide
theorem hpExp197147 : ¬ 197147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197159 : Nat.Prime 197159 := by norm_num
theorem hc1197159 : (K28Cubic.c1 : ZMod 197159) ≠ 0 := by decide
theorem hpExp197159 : ¬ 197159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197161 : Nat.Prime 197161 := by norm_num
theorem hc1197161 : (K28Cubic.c1 : ZMod 197161) ≠ 0 := by decide
theorem hpExp197161 : ¬ 197161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197207 : Nat.Prime 197207 := by norm_num
theorem hc1197207 : (K28Cubic.c1 : ZMod 197207) ≠ 0 := by decide
theorem hpExp197207 : ¬ 197207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197221 : Nat.Prime 197221 := by norm_num
theorem hc1197221 : (K28Cubic.c1 : ZMod 197221) ≠ 0 := by decide
theorem hpExp197221 : ¬ 197221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197243 : Nat.Prime 197243 := by norm_num
theorem hc1197243 : (K28Cubic.c1 : ZMod 197243) ≠ 0 := by decide
theorem hpExp197243 : ¬ 197243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197257 : Nat.Prime 197257 := by norm_num
theorem hc1197257 : (K28Cubic.c1 : ZMod 197257) ≠ 0 := by decide
theorem hpExp197257 : ¬ 197257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197261 : Nat.Prime 197261 := by norm_num
theorem hc1197261 : (K28Cubic.c1 : ZMod 197261) ≠ 0 := by decide
theorem hpExp197261 : ¬ 197261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197279 : Nat.Prime 197279 := by norm_num
theorem hc1197279 : (K28Cubic.c1 : ZMod 197279) ≠ 0 := by decide
theorem hpExp197279 : ¬ 197279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197293 : Nat.Prime 197293 := by norm_num
theorem hc1197293 : (K28Cubic.c1 : ZMod 197293) ≠ 0 := by decide
theorem hpExp197293 : ¬ 197293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197299 : Nat.Prime 197299 := by norm_num
theorem hc1197299 : (K28Cubic.c1 : ZMod 197299) ≠ 0 := by decide
theorem hpExp197299 : ¬ 197299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197339 : Nat.Prime 197339 := by norm_num
theorem hc1197339 : (K28Cubic.c1 : ZMod 197339) ≠ 0 := by decide
theorem hpExp197339 : ¬ 197339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197341 : Nat.Prime 197341 := by norm_num
theorem hc1197341 : (K28Cubic.c1 : ZMod 197341) ≠ 0 := by decide
theorem hpExp197341 : ¬ 197341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197347 : Nat.Prime 197347 := by norm_num
theorem hc1197347 : (K28Cubic.c1 : ZMod 197347) ≠ 0 := by decide
theorem hpExp197347 : ¬ 197347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197359 : Nat.Prime 197359 := by norm_num
theorem hc1197359 : (K28Cubic.c1 : ZMod 197359) ≠ 0 := by decide
theorem hpExp197359 : ¬ 197359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197381 : Nat.Prime 197381 := by norm_num
theorem hc1197381 : (K28Cubic.c1 : ZMod 197381) ≠ 0 := by decide
theorem hpExp197381 : ¬ 197381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197389 : Nat.Prime 197389 := by norm_num
theorem hc1197389 : (K28Cubic.c1 : ZMod 197389) ≠ 0 := by decide
theorem hpExp197389 : ¬ 197389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197419 : Nat.Prime 197419 := by norm_num
theorem hc1197419 : (K28Cubic.c1 : ZMod 197419) ≠ 0 := by decide
theorem hpExp197419 : ¬ 197419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197423 : Nat.Prime 197423 := by norm_num
theorem hc1197423 : (K28Cubic.c1 : ZMod 197423) ≠ 0 := by decide
theorem hpExp197423 : ¬ 197423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197441 : Nat.Prime 197441 := by norm_num
theorem hc1197441 : (K28Cubic.c1 : ZMod 197441) ≠ 0 := by decide
theorem hpExp197441 : ¬ 197441 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197441 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197479 : Nat.Prime 197479 := by norm_num
theorem hc1197479 : (K28Cubic.c1 : ZMod 197479) ≠ 0 := by decide
theorem hpExp197479 : ¬ 197479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197539 : Nat.Prime 197539 := by norm_num
theorem hc1197539 : (K28Cubic.c1 : ZMod 197539) ≠ 0 := by decide
theorem hpExp197539 : ¬ 197539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197551 : Nat.Prime 197551 := by norm_num
theorem hc1197551 : (K28Cubic.c1 : ZMod 197551) ≠ 0 := by decide
theorem hpExp197551 : ¬ 197551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197567 : Nat.Prime 197567 := by norm_num
theorem hc1197567 : (K28Cubic.c1 : ZMod 197567) ≠ 0 := by decide
theorem hpExp197567 : ¬ 197567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197569 : Nat.Prime 197569 := by norm_num
theorem hc1197569 : (K28Cubic.c1 : ZMod 197569) ≠ 0 := by decide
theorem hpExp197569 : ¬ 197569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197573 : Nat.Prime 197573 := by norm_num
theorem hc1197573 : (K28Cubic.c1 : ZMod 197573) ≠ 0 := by decide
theorem hpExp197573 : ¬ 197573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197599 : Nat.Prime 197599 := by norm_num
theorem hc1197599 : (K28Cubic.c1 : ZMod 197599) ≠ 0 := by decide
theorem hpExp197599 : ¬ 197599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197609 : Nat.Prime 197609 := by norm_num
theorem hc1197609 : (K28Cubic.c1 : ZMod 197609) ≠ 0 := by decide
theorem hpExp197609 : ¬ 197609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197641 : Nat.Prime 197641 := by norm_num
theorem hc1197641 : (K28Cubic.c1 : ZMod 197641) ≠ 0 := by decide
theorem hpExp197641 : ¬ 197641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197677 : Nat.Prime 197677 := by norm_num
theorem hc1197677 : (K28Cubic.c1 : ZMod 197677) ≠ 0 := by decide
theorem hpExp197677 : ¬ 197677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197689 : Nat.Prime 197689 := by norm_num
theorem hc1197689 : (K28Cubic.c1 : ZMod 197689) ≠ 0 := by decide
theorem hpExp197689 : ¬ 197689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197699 : Nat.Prime 197699 := by norm_num
theorem hc1197699 : (K28Cubic.c1 : ZMod 197699) ≠ 0 := by decide
theorem hpExp197699 : ¬ 197699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197711 : Nat.Prime 197711 := by norm_num
theorem hc1197711 : (K28Cubic.c1 : ZMod 197711) ≠ 0 := by decide
theorem hpExp197711 : ¬ 197711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197713 : Nat.Prime 197713 := by norm_num
theorem hc1197713 : (K28Cubic.c1 : ZMod 197713) ≠ 0 := by decide
theorem hpExp197713 : ¬ 197713 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197713 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197741 : Nat.Prime 197741 := by norm_num
theorem hc1197741 : (K28Cubic.c1 : ZMod 197741) ≠ 0 := by decide
theorem hpExp197741 : ¬ 197741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197753 : Nat.Prime 197753 := by norm_num
theorem hc1197753 : (K28Cubic.c1 : ZMod 197753) ≠ 0 := by decide
theorem hpExp197753 : ¬ 197753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197759 : Nat.Prime 197759 := by norm_num
theorem hc1197759 : (K28Cubic.c1 : ZMod 197759) ≠ 0 := by decide
theorem hpExp197759 : ¬ 197759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197767 : Nat.Prime 197767 := by norm_num
theorem hc1197767 : (K28Cubic.c1 : ZMod 197767) ≠ 0 := by decide
theorem hpExp197767 : ¬ 197767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197779 : Nat.Prime 197779 := by norm_num
theorem hc1197779 : (K28Cubic.c1 : ZMod 197779) ≠ 0 := by decide
theorem hpExp197779 : ¬ 197779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197803 : Nat.Prime 197803 := by norm_num
theorem hc1197803 : (K28Cubic.c1 : ZMod 197803) ≠ 0 := by decide
theorem hpExp197803 : ¬ 197803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197807 : Nat.Prime 197807 := by norm_num
theorem hc1197807 : (K28Cubic.c1 : ZMod 197807) ≠ 0 := by decide
theorem hpExp197807 : ¬ 197807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197837 : Nat.Prime 197837 := by norm_num
theorem hc1197837 : (K28Cubic.c1 : ZMod 197837) ≠ 0 := by decide
theorem hpExp197837 : ¬ 197837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197887 : Nat.Prime 197887 := by norm_num
theorem hc1197887 : (K28Cubic.c1 : ZMod 197887) ≠ 0 := by decide
theorem hpExp197887 : ¬ 197887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197891 : Nat.Prime 197891 := by norm_num
theorem hc1197891 : (K28Cubic.c1 : ZMod 197891) ≠ 0 := by decide
theorem hpExp197891 : ¬ 197891 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197891 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197909 : Nat.Prime 197909 := by norm_num
theorem hc1197909 : (K28Cubic.c1 : ZMod 197909) ≠ 0 := by decide
theorem hpExp197909 : ¬ 197909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197927 : Nat.Prime 197927 := by norm_num
theorem hc1197927 : (K28Cubic.c1 : ZMod 197927) ≠ 0 := by decide
theorem hpExp197927 : ¬ 197927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197933 : Nat.Prime 197933 := by norm_num
theorem hc1197933 : (K28Cubic.c1 : ZMod 197933) ≠ 0 := by decide
theorem hpExp197933 : ¬ 197933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp197959 : Nat.Prime 197959 := by norm_num
theorem hc1197959 : (K28Cubic.c1 : ZMod 197959) ≠ 0 := by decide
theorem hpExp197959 : ¬ 197959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 197959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198013 : Nat.Prime 198013 := by norm_num
theorem hc1198013 : (K28Cubic.c1 : ZMod 198013) ≠ 0 := by decide
theorem hpExp198013 : ¬ 198013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198017 : Nat.Prime 198017 := by norm_num
theorem hc1198017 : (K28Cubic.c1 : ZMod 198017) ≠ 0 := by decide
theorem hpExp198017 : ¬ 198017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198031 : Nat.Prime 198031 := by norm_num
theorem hc1198031 : (K28Cubic.c1 : ZMod 198031) ≠ 0 := by decide
theorem hpExp198031 : ¬ 198031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198043 : Nat.Prime 198043 := by norm_num
theorem hc1198043 : (K28Cubic.c1 : ZMod 198043) ≠ 0 := by decide
theorem hpExp198043 : ¬ 198043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198073 : Nat.Prime 198073 := by norm_num
theorem hc1198073 : (K28Cubic.c1 : ZMod 198073) ≠ 0 := by decide
theorem hpExp198073 : ¬ 198073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198083 : Nat.Prime 198083 := by norm_num
theorem hc1198083 : (K28Cubic.c1 : ZMod 198083) ≠ 0 := by decide
theorem hpExp198083 : ¬ 198083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198091 : Nat.Prime 198091 := by norm_num
theorem hc1198091 : (K28Cubic.c1 : ZMod 198091) ≠ 0 := by decide
theorem hpExp198091 : ¬ 198091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198097 : Nat.Prime 198097 := by norm_num
theorem hc1198097 : (K28Cubic.c1 : ZMod 198097) ≠ 0 := by decide
theorem hpExp198097 : ¬ 198097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198109 : Nat.Prime 198109 := by norm_num
theorem hc1198109 : (K28Cubic.c1 : ZMod 198109) ≠ 0 := by decide
theorem hpExp198109 : ¬ 198109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198127 : Nat.Prime 198127 := by norm_num
theorem hc1198127 : (K28Cubic.c1 : ZMod 198127) ≠ 0 := by decide
theorem hpExp198127 : ¬ 198127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198139 : Nat.Prime 198139 := by norm_num
theorem hc1198139 : (K28Cubic.c1 : ZMod 198139) ≠ 0 := by decide
theorem hpExp198139 : ¬ 198139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198179 : Nat.Prime 198179 := by norm_num
theorem hc1198179 : (K28Cubic.c1 : ZMod 198179) ≠ 0 := by decide
theorem hpExp198179 : ¬ 198179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198193 : Nat.Prime 198193 := by norm_num
theorem hc1198193 : (K28Cubic.c1 : ZMod 198193) ≠ 0 := by decide
theorem hpExp198193 : ¬ 198193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198197 : Nat.Prime 198197 := by norm_num
theorem hc1198197 : (K28Cubic.c1 : ZMod 198197) ≠ 0 := by decide
theorem hpExp198197 : ¬ 198197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198221 : Nat.Prime 198221 := by norm_num
theorem hc1198221 : (K28Cubic.c1 : ZMod 198221) ≠ 0 := by decide
theorem hpExp198221 : ¬ 198221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198223 : Nat.Prime 198223 := by norm_num
theorem hc1198223 : (K28Cubic.c1 : ZMod 198223) ≠ 0 := by decide
theorem hpExp198223 : ¬ 198223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198241 : Nat.Prime 198241 := by norm_num
theorem hc1198241 : (K28Cubic.c1 : ZMod 198241) ≠ 0 := by decide
theorem hpExp198241 : ¬ 198241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198257 : Nat.Prime 198257 := by norm_num
theorem hc1198257 : (K28Cubic.c1 : ZMod 198257) ≠ 0 := by decide
theorem hpExp198257 : ¬ 198257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198259 : Nat.Prime 198259 := by norm_num
theorem hc1198259 : (K28Cubic.c1 : ZMod 198259) ≠ 0 := by decide
theorem hpExp198259 : ¬ 198259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198277 : Nat.Prime 198277 := by norm_num
theorem hc1198277 : (K28Cubic.c1 : ZMod 198277) ≠ 0 := by decide
theorem hpExp198277 : ¬ 198277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198281 : Nat.Prime 198281 := by norm_num
theorem hc1198281 : (K28Cubic.c1 : ZMod 198281) ≠ 0 := by decide
theorem hpExp198281 : ¬ 198281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198301 : Nat.Prime 198301 := by norm_num
theorem hc1198301 : (K28Cubic.c1 : ZMod 198301) ≠ 0 := by decide
theorem hpExp198301 : ¬ 198301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198313 : Nat.Prime 198313 := by norm_num
theorem hc1198313 : (K28Cubic.c1 : ZMod 198313) ≠ 0 := by decide
theorem hpExp198313 : ¬ 198313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198323 : Nat.Prime 198323 := by norm_num
theorem hc1198323 : (K28Cubic.c1 : ZMod 198323) ≠ 0 := by decide
theorem hpExp198323 : ¬ 198323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198349 : Nat.Prime 198349 := by norm_num
theorem hc1198349 : (K28Cubic.c1 : ZMod 198349) ≠ 0 := by decide
theorem hpExp198349 : ¬ 198349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198377 : Nat.Prime 198377 := by norm_num
theorem hc1198377 : (K28Cubic.c1 : ZMod 198377) ≠ 0 := by decide
theorem hpExp198377 : ¬ 198377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198397 : Nat.Prime 198397 := by norm_num
theorem hc1198397 : (K28Cubic.c1 : ZMod 198397) ≠ 0 := by decide
theorem hpExp198397 : ¬ 198397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198409 : Nat.Prime 198409 := by norm_num
theorem hc1198409 : (K28Cubic.c1 : ZMod 198409) ≠ 0 := by decide
theorem hpExp198409 : ¬ 198409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198427 : Nat.Prime 198427 := by norm_num
theorem hc1198427 : (K28Cubic.c1 : ZMod 198427) ≠ 0 := by decide
theorem hpExp198427 : ¬ 198427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198437 : Nat.Prime 198437 := by norm_num
theorem hc1198437 : (K28Cubic.c1 : ZMod 198437) ≠ 0 := by decide
theorem hpExp198437 : ¬ 198437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198463 : Nat.Prime 198463 := by norm_num
theorem hc1198463 : (K28Cubic.c1 : ZMod 198463) ≠ 0 := by decide
theorem hpExp198463 : ¬ 198463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198469 : Nat.Prime 198469 := by norm_num
theorem hc1198469 : (K28Cubic.c1 : ZMod 198469) ≠ 0 := by decide
theorem hpExp198469 : ¬ 198469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198529 : Nat.Prime 198529 := by norm_num
theorem hc1198529 : (K28Cubic.c1 : ZMod 198529) ≠ 0 := by decide
theorem hpExp198529 : ¬ 198529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198571 : Nat.Prime 198571 := by norm_num
theorem hc1198571 : (K28Cubic.c1 : ZMod 198571) ≠ 0 := by decide
theorem hpExp198571 : ¬ 198571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198589 : Nat.Prime 198589 := by norm_num
theorem hc1198589 : (K28Cubic.c1 : ZMod 198589) ≠ 0 := by decide
theorem hpExp198589 : ¬ 198589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198599 : Nat.Prime 198599 := by norm_num
theorem hc1198599 : (K28Cubic.c1 : ZMod 198599) ≠ 0 := by decide
theorem hpExp198599 : ¬ 198599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198623 : Nat.Prime 198623 := by norm_num
theorem hc1198623 : (K28Cubic.c1 : ZMod 198623) ≠ 0 := by decide
theorem hpExp198623 : ¬ 198623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198637 : Nat.Prime 198637 := by norm_num
theorem hc1198637 : (K28Cubic.c1 : ZMod 198637) ≠ 0 := by decide
theorem hpExp198637 : ¬ 198637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198647 : Nat.Prime 198647 := by norm_num
theorem hc1198647 : (K28Cubic.c1 : ZMod 198647) ≠ 0 := by decide
theorem hpExp198647 : ¬ 198647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198659 : Nat.Prime 198659 := by norm_num
theorem hc1198659 : (K28Cubic.c1 : ZMod 198659) ≠ 0 := by decide
theorem hpExp198659 : ¬ 198659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198673 : Nat.Prime 198673 := by norm_num
theorem hc1198673 : (K28Cubic.c1 : ZMod 198673) ≠ 0 := by decide
theorem hpExp198673 : ¬ 198673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198701 : Nat.Prime 198701 := by norm_num
theorem hc1198701 : (K28Cubic.c1 : ZMod 198701) ≠ 0 := by decide
theorem hpExp198701 : ¬ 198701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198719 : Nat.Prime 198719 := by norm_num
theorem hc1198719 : (K28Cubic.c1 : ZMod 198719) ≠ 0 := by decide
theorem hpExp198719 : ¬ 198719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198733 : Nat.Prime 198733 := by norm_num
theorem hc1198733 : (K28Cubic.c1 : ZMod 198733) ≠ 0 := by decide
theorem hpExp198733 : ¬ 198733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198769 : Nat.Prime 198769 := by norm_num
theorem hc1198769 : (K28Cubic.c1 : ZMod 198769) ≠ 0 := by decide
theorem hpExp198769 : ¬ 198769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198811 : Nat.Prime 198811 := by norm_num
theorem hc1198811 : (K28Cubic.c1 : ZMod 198811) ≠ 0 := by decide
theorem hpExp198811 : ¬ 198811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198817 : Nat.Prime 198817 := by norm_num
theorem hc1198817 : (K28Cubic.c1 : ZMod 198817) ≠ 0 := by decide
theorem hpExp198817 : ¬ 198817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198823 : Nat.Prime 198823 := by norm_num
theorem hc1198823 : (K28Cubic.c1 : ZMod 198823) ≠ 0 := by decide
theorem hpExp198823 : ¬ 198823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198833 : Nat.Prime 198833 := by norm_num
theorem hc1198833 : (K28Cubic.c1 : ZMod 198833) ≠ 0 := by decide
theorem hpExp198833 : ¬ 198833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198841 : Nat.Prime 198841 := by norm_num
theorem hc1198841 : (K28Cubic.c1 : ZMod 198841) ≠ 0 := by decide
theorem hpExp198841 : ¬ 198841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198851 : Nat.Prime 198851 := by norm_num
theorem hc1198851 : (K28Cubic.c1 : ZMod 198851) ≠ 0 := by decide
theorem hpExp198851 : ¬ 198851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198899 : Nat.Prime 198899 := by norm_num
theorem hc1198899 : (K28Cubic.c1 : ZMod 198899) ≠ 0 := by decide
theorem hpExp198899 : ¬ 198899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198901 : Nat.Prime 198901 := by norm_num
theorem hc1198901 : (K28Cubic.c1 : ZMod 198901) ≠ 0 := by decide
theorem hpExp198901 : ¬ 198901 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198901 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198937 : Nat.Prime 198937 := by norm_num
theorem hc1198937 : (K28Cubic.c1 : ZMod 198937) ≠ 0 := by decide
theorem hpExp198937 : ¬ 198937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198941 : Nat.Prime 198941 := by norm_num
theorem hc1198941 : (K28Cubic.c1 : ZMod 198941) ≠ 0 := by decide
theorem hpExp198941 : ¬ 198941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198943 : Nat.Prime 198943 := by norm_num
theorem hc1198943 : (K28Cubic.c1 : ZMod 198943) ≠ 0 := by decide
theorem hpExp198943 : ¬ 198943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198953 : Nat.Prime 198953 := by norm_num
theorem hc1198953 : (K28Cubic.c1 : ZMod 198953) ≠ 0 := by decide
theorem hpExp198953 : ¬ 198953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198959 : Nat.Prime 198959 := by norm_num
theorem hc1198959 : (K28Cubic.c1 : ZMod 198959) ≠ 0 := by decide
theorem hpExp198959 : ¬ 198959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp198967 : Nat.Prime 198967 := by norm_num
theorem hc1198967 : (K28Cubic.c1 : ZMod 198967) ≠ 0 := by decide
theorem hpExp198967 : ¬ 198967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 198967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block17664

/-- Raw-root certificates 17664 through 17919; original columns are stored explicitly. -/
def cert17664 : Fin 256 → RootCert := ![
  { original := ⟨17681, by norm_num⟩, p := 195977, hp := Block17664.hp195977, r := 149512, t := 108077, hrt := by decide, hc1 := Block17664.hc1195977, hpExp := Block17664.hpExp195977, ht := by decide },
  { original := ⟨17682, by norm_num⟩, p := 195977, hp := Block17664.hp195977, r := 195168, t := 146604, hrt := by decide, hc1 := Block17664.hc1195977, hpExp := Block17664.hpExp195977, ht := by decide },
  { original := ⟨17683, by norm_num⟩, p := 195991, hp := Block17664.hp195991, r := 27889, t := 178709, hrt := by decide, hc1 := Block17664.hc1195991, hpExp := Block17664.hpExp195991, ht := by decide },
  { original := ⟨17684, by norm_num⟩, p := 195991, hp := Block17664.hp195991, r := 126189, t := 133372, hrt := by decide, hc1 := Block17664.hc1195991, hpExp := Block17664.hpExp195991, ht := by decide },
  { original := ⟨17685, by norm_num⟩, p := 195991, hp := Block17664.hp195991, r := 142541, t := 79901, hrt := by decide, hc1 := Block17664.hc1195991, hpExp := Block17664.hpExp195991, ht := by decide },
  { original := ⟨17686, by norm_num⟩, p := 195997, hp := Block17664.hp195997, r := 34214, t := 43442, hrt := by decide, hc1 := Block17664.hc1195997, hpExp := Block17664.hpExp195997, ht := by decide },
  { original := ⟨17687, by norm_num⟩, p := 195997, hp := Block17664.hp195997, r := 51881, t := 100427, hrt := by decide, hc1 := Block17664.hc1195997, hpExp := Block17664.hpExp195997, ht := by decide },
  { original := ⟨17688, by norm_num⟩, p := 195997, hp := Block17664.hp195997, r := 62321, t := 52128, hrt := by decide, hc1 := Block17664.hc1195997, hpExp := Block17664.hpExp195997, ht := by decide },
  { original := ⟨17689, by norm_num⟩, p := 196039, hp := Block17664.hp196039, r := 78971, t := 9959, hrt := by decide, hc1 := Block17664.hc1196039, hpExp := Block17664.hpExp196039, ht := by decide },
  { original := ⟨17690, by norm_num⟩, p := 196039, hp := Block17664.hp196039, r := 107780, t := 3176, hrt := by decide, hc1 := Block17664.hc1196039, hpExp := Block17664.hpExp196039, ht := by decide },
  { original := ⟨17691, by norm_num⟩, p := 196039, hp := Block17664.hp196039, r := 151132, t := 182904, hrt := by decide, hc1 := Block17664.hc1196039, hpExp := Block17664.hpExp196039, ht := by decide },
  { original := ⟨17692, by norm_num⟩, p := 196043, hp := Block17664.hp196043, r := 58333, t := 9689, hrt := by decide, hc1 := Block17664.hc1196043, hpExp := Block17664.hpExp196043, ht := by decide },
  { original := ⟨17693, by norm_num⟩, p := 196043, hp := Block17664.hp196043, r := 69766, t := 182299, hrt := by decide, hc1 := Block17664.hc1196043, hpExp := Block17664.hpExp196043, ht := by decide },
  { original := ⟨17694, by norm_num⟩, p := 196043, hp := Block17664.hp196043, r := 160421, t := 4055, hrt := by decide, hc1 := Block17664.hc1196043, hpExp := Block17664.hpExp196043, ht := by decide },
  { original := ⟨17695, by norm_num⟩, p := 196051, hp := Block17664.hp196051, r := 9606, t := 195649, hrt := by decide, hc1 := Block17664.hc1196051, hpExp := Block17664.hpExp196051, ht := by decide },
  { original := ⟨17696, by norm_num⟩, p := 196081, hp := Block17664.hp196081, r := 174307, t := 68968, hrt := by decide, hc1 := Block17664.hc1196081, hpExp := Block17664.hpExp196081, ht := by decide },
  { original := ⟨17697, by norm_num⟩, p := 196087, hp := Block17664.hp196087, r := 157176, t := 28811, hrt := by decide, hc1 := Block17664.hc1196087, hpExp := Block17664.hpExp196087, ht := by decide },
  { original := ⟨17698, by norm_num⟩, p := 196159, hp := Block17664.hp196159, r := 60823, t := 146904, hrt := by decide, hc1 := Block17664.hc1196159, hpExp := Block17664.hpExp196159, ht := by decide },
  { original := ⟨17699, by norm_num⟩, p := 196159, hp := Block17664.hp196159, r := 81372, t := 69471, hrt := by decide, hc1 := Block17664.hc1196159, hpExp := Block17664.hpExp196159, ht := by decide },
  { original := ⟨17700, by norm_num⟩, p := 196159, hp := Block17664.hp196159, r := 105444, t := 175943, hrt := by decide, hc1 := Block17664.hc1196159, hpExp := Block17664.hpExp196159, ht := by decide },
  { original := ⟨17701, by norm_num⟩, p := 196171, hp := Block17664.hp196171, r := 157074, t := 168216, hrt := by decide, hc1 := Block17664.hc1196171, hpExp := Block17664.hpExp196171, ht := by decide },
  { original := ⟨17702, by norm_num⟩, p := 196177, hp := Block17664.hp196177, r := 82648, t := 186563, hrt := by decide, hc1 := Block17664.hc1196177, hpExp := Block17664.hpExp196177, ht := by decide },
  { original := ⟨17703, by norm_num⟩, p := 196181, hp := Block17664.hp196181, r := 104203, t := 156778, hrt := by decide, hc1 := Block17664.hc1196181, hpExp := Block17664.hpExp196181, ht := by decide },
  { original := ⟨17704, by norm_num⟩, p := 196181, hp := Block17664.hp196181, r := 114136, t := 48499, hrt := by decide, hc1 := Block17664.hc1196181, hpExp := Block17664.hpExp196181, ht := by decide },
  { original := ⟨17705, by norm_num⟩, p := 196181, hp := Block17664.hp196181, r := 172915, t := 187085, hrt := by decide, hc1 := Block17664.hc1196181, hpExp := Block17664.hpExp196181, ht := by decide },
  { original := ⟨17706, by norm_num⟩, p := 196193, hp := Block17664.hp196193, r := 182665, t := 151628, hrt := by decide, hc1 := Block17664.hc1196193, hpExp := Block17664.hpExp196193, ht := by decide },
  { original := ⟨17707, by norm_num⟩, p := 196277, hp := Block17664.hp196277, r := 117808, t := 162633, hrt := by decide, hc1 := Block17664.hc1196277, hpExp := Block17664.hpExp196277, ht := by decide },
  { original := ⟨17708, by norm_num⟩, p := 196277, hp := Block17664.hp196277, r := 145499, t := 75332, hrt := by decide, hc1 := Block17664.hc1196277, hpExp := Block17664.hpExp196277, ht := by decide },
  { original := ⟨17709, by norm_num⟩, p := 196277, hp := Block17664.hp196277, r := 195769, t := 154589, hrt := by decide, hc1 := Block17664.hc1196277, hpExp := Block17664.hpExp196277, ht := by decide },
  { original := ⟨17710, by norm_num⟩, p := 196279, hp := Block17664.hp196279, r := 98853, t := 57069, hrt := by decide, hc1 := Block17664.hc1196279, hpExp := Block17664.hpExp196279, ht := by decide },
  { original := ⟨17711, by norm_num⟩, p := 196303, hp := Block17664.hp196303, r := 20193, t := 64924, hrt := by decide, hc1 := Block17664.hc1196303, hpExp := Block17664.hpExp196303, ht := by decide },
  { original := ⟨17712, by norm_num⟩, p := 196307, hp := Block17664.hp196307, r := 53770, t := 154520, hrt := by decide, hc1 := Block17664.hc1196307, hpExp := Block17664.hpExp196307, ht := by decide },
  { original := ⟨17713, by norm_num⟩, p := 196331, hp := Block17664.hp196331, r := 122217, t := 57373, hrt := by decide, hc1 := Block17664.hc1196331, hpExp := Block17664.hpExp196331, ht := by decide },
  { original := ⟨17714, by norm_num⟩, p := 196387, hp := Block17664.hp196387, r := 64255, t := 114269, hrt := by decide, hc1 := Block17664.hc1196387, hpExp := Block17664.hpExp196387, ht := by decide },
  { original := ⟨17715, by norm_num⟩, p := 196459, hp := Block17664.hp196459, r := 13031, t := 143256, hrt := by decide, hc1 := Block17664.hc1196459, hpExp := Block17664.hpExp196459, ht := by decide },
  { original := ⟨17716, by norm_num⟩, p := 196459, hp := Block17664.hp196459, r := 146576, t := 49872, hrt := by decide, hc1 := Block17664.hc1196459, hpExp := Block17664.hpExp196459, ht := by decide },
  { original := ⟨17717, by norm_num⟩, p := 196459, hp := Block17664.hp196459, r := 191592, t := 3331, hrt := by decide, hc1 := Block17664.hc1196459, hpExp := Block17664.hpExp196459, ht := by decide },
  { original := ⟨17718, by norm_num⟩, p := 196499, hp := Block17664.hp196499, r := 62260, t := 98834, hrt := by decide, hc1 := Block17664.hc1196499, hpExp := Block17664.hpExp196499, ht := by decide },
  { original := ⟨17719, by norm_num⟩, p := 196499, hp := Block17664.hp196499, r := 137741, t := 28809, hrt := by decide, hc1 := Block17664.hc1196499, hpExp := Block17664.hpExp196499, ht := by decide },
  { original := ⟨17720, by norm_num⟩, p := 196499, hp := Block17664.hp196499, r := 151308, t := 68856, hrt := by decide, hc1 := Block17664.hc1196499, hpExp := Block17664.hpExp196499, ht := by decide },
  { original := ⟨17721, by norm_num⟩, p := 196501, hp := Block17664.hp196501, r := 183585, t := 155501, hrt := by decide, hc1 := Block17664.hc1196501, hpExp := Block17664.hpExp196501, ht := by decide },
  { original := ⟨17722, by norm_num⟩, p := 196519, hp := Block17664.hp196519, r := 3818, t := 179831, hrt := by decide, hc1 := Block17664.hc1196519, hpExp := Block17664.hpExp196519, ht := by decide },
  { original := ⟨17723, by norm_num⟩, p := 196519, hp := Block17664.hp196519, r := 61945, t := 182335, hrt := by decide, hc1 := Block17664.hc1196519, hpExp := Block17664.hpExp196519, ht := by decide },
  { original := ⟨17724, by norm_num⟩, p := 196519, hp := Block17664.hp196519, r := 132171, t := 30872, hrt := by decide, hc1 := Block17664.hc1196519, hpExp := Block17664.hpExp196519, ht := by decide },
  { original := ⟨17725, by norm_num⟩, p := 196541, hp := Block17664.hp196541, r := 191162, t := 77511, hrt := by decide, hc1 := Block17664.hc1196541, hpExp := Block17664.hpExp196541, ht := by decide },
  { original := ⟨17726, by norm_num⟩, p := 196549, hp := Block17664.hp196549, r := 3830, t := 138787, hrt := by decide, hc1 := Block17664.hc1196549, hpExp := Block17664.hpExp196549, ht := by decide },
  { original := ⟨17727, by norm_num⟩, p := 196561, hp := Block17664.hp196561, r := 173972, t := 186109, hrt := by decide, hc1 := Block17664.hc1196561, hpExp := Block17664.hpExp196561, ht := by decide },
  { original := ⟨17728, by norm_num⟩, p := 196579, hp := Block17664.hp196579, r := 8830, t := 126857, hrt := by decide, hc1 := Block17664.hc1196579, hpExp := Block17664.hpExp196579, ht := by decide },
  { original := ⟨17729, by norm_num⟩, p := 196583, hp := Block17664.hp196583, r := 43980, t := 54635, hrt := by decide, hc1 := Block17664.hc1196583, hpExp := Block17664.hpExp196583, ht := by decide },
  { original := ⟨17730, by norm_num⟩, p := 196583, hp := Block17664.hp196583, r := 58463, t := 137371, hrt := by decide, hc1 := Block17664.hc1196583, hpExp := Block17664.hpExp196583, ht := by decide },
  { original := ⟨17731, by norm_num⟩, p := 196583, hp := Block17664.hp196583, r := 81336, t := 4577, hrt := by decide, hc1 := Block17664.hc1196583, hpExp := Block17664.hpExp196583, ht := by decide },
  { original := ⟨17732, by norm_num⟩, p := 196597, hp := Block17664.hp196597, r := 150067, t := 100393, hrt := by decide, hc1 := Block17664.hc1196597, hpExp := Block17664.hpExp196597, ht := by decide },
  { original := ⟨17733, by norm_num⟩, p := 196661, hp := Block17664.hp196661, r := 42445, t := 29416, hrt := by decide, hc1 := Block17664.hc1196661, hpExp := Block17664.hpExp196661, ht := by decide },
  { original := ⟨17734, by norm_num⟩, p := 196663, hp := Block17664.hp196663, r := 90877, t := 84154, hrt := by decide, hc1 := Block17664.hc1196663, hpExp := Block17664.hpExp196663, ht := by decide },
  { original := ⟨17735, by norm_num⟩, p := 196681, hp := Block17664.hp196681, r := 1159, t := 129439, hrt := by decide, hc1 := Block17664.hc1196681, hpExp := Block17664.hpExp196681, ht := by decide },
  { original := ⟨17736, by norm_num⟩, p := 196709, hp := Block17664.hp196709, r := 187519, t := 161653, hrt := by decide, hc1 := Block17664.hc1196709, hpExp := Block17664.hpExp196709, ht := by decide },
  { original := ⟨17737, by norm_num⟩, p := 196727, hp := Block17664.hp196727, r := 82694, t := 168985, hrt := by decide, hc1 := Block17664.hc1196727, hpExp := Block17664.hpExp196727, ht := by decide },
  { original := ⟨17738, by norm_num⟩, p := 196739, hp := Block17664.hp196739, r := 61789, t := 87144, hrt := by decide, hc1 := Block17664.hc1196739, hpExp := Block17664.hpExp196739, ht := by decide },
  { original := ⟨17739, by norm_num⟩, p := 196751, hp := Block17664.hp196751, r := 124379, t := 56554, hrt := by decide, hc1 := Block17664.hc1196751, hpExp := Block17664.hpExp196751, ht := by decide },
  { original := ⟨17740, by norm_num⟩, p := 196769, hp := Block17664.hp196769, r := 147078, t := 4008, hrt := by decide, hc1 := Block17664.hc1196769, hpExp := Block17664.hpExp196769, ht := by decide },
  { original := ⟨17741, by norm_num⟩, p := 196799, hp := Block17664.hp196799, r := 137875, t := 19424, hrt := by decide, hc1 := Block17664.hc1196799, hpExp := Block17664.hpExp196799, ht := by decide },
  { original := ⟨17742, by norm_num⟩, p := 196817, hp := Block17664.hp196817, r := 101199, t := 179113, hrt := by decide, hc1 := Block17664.hc1196817, hpExp := Block17664.hpExp196817, ht := by decide },
  { original := ⟨17743, by norm_num⟩, p := 196817, hp := Block17664.hp196817, r := 151624, t := 15069, hrt := by decide, hc1 := Block17664.hc1196817, hpExp := Block17664.hpExp196817, ht := by decide },
  { original := ⟨17744, by norm_num⟩, p := 196817, hp := Block17664.hp196817, r := 152425, t := 2635, hrt := by decide, hc1 := Block17664.hc1196817, hpExp := Block17664.hpExp196817, ht := by decide },
  { original := ⟨17745, by norm_num⟩, p := 196837, hp := Block17664.hp196837, r := 64205, t := 538, hrt := by decide, hc1 := Block17664.hc1196837, hpExp := Block17664.hpExp196837, ht := by decide },
  { original := ⟨17746, by norm_num⟩, p := 196871, hp := Block17664.hp196871, r := 81481, t := 164928, hrt := by decide, hc1 := Block17664.hc1196871, hpExp := Block17664.hpExp196871, ht := by decide },
  { original := ⟨17747, by norm_num⟩, p := 196871, hp := Block17664.hp196871, r := 128958, t := 23907, hrt := by decide, hc1 := Block17664.hc1196871, hpExp := Block17664.hpExp196871, ht := by decide },
  { original := ⟨17748, by norm_num⟩, p := 196871, hp := Block17664.hp196871, r := 151869, t := 8036, hrt := by decide, hc1 := Block17664.hc1196871, hpExp := Block17664.hpExp196871, ht := by decide },
  { original := ⟨17749, by norm_num⟩, p := 196873, hp := Block17664.hp196873, r := 41121, t := 136876, hrt := by decide, hc1 := Block17664.hc1196873, hpExp := Block17664.hpExp196873, ht := by decide },
  { original := ⟨17750, by norm_num⟩, p := 196873, hp := Block17664.hp196873, r := 88803, t := 157116, hrt := by decide, hc1 := Block17664.hc1196873, hpExp := Block17664.hpExp196873, ht := by decide },
  { original := ⟨17751, by norm_num⟩, p := 196873, hp := Block17664.hp196873, r := 149646, t := 99754, hrt := by decide, hc1 := Block17664.hc1196873, hpExp := Block17664.hpExp196873, ht := by decide },
  { original := ⟨17752, by norm_num⟩, p := 196901, hp := Block17664.hp196901, r := 97217, t := 88463, hrt := by decide, hc1 := Block17664.hc1196901, hpExp := Block17664.hpExp196901, ht := by decide },
  { original := ⟨17753, by norm_num⟩, p := 196901, hp := Block17664.hp196901, r := 163232, t := 167395, hrt := by decide, hc1 := Block17664.hc1196901, hpExp := Block17664.hpExp196901, ht := by decide },
  { original := ⟨17754, by norm_num⟩, p := 196901, hp := Block17664.hp196901, r := 163419, t := 137944, hrt := by decide, hc1 := Block17664.hc1196901, hpExp := Block17664.hpExp196901, ht := by decide },
  { original := ⟨17755, by norm_num⟩, p := 196907, hp := Block17664.hp196907, r := 168340, t := 151857, hrt := by decide, hc1 := Block17664.hc1196907, hpExp := Block17664.hpExp196907, ht := by decide },
  { original := ⟨17756, by norm_num⟩, p := 196919, hp := Block17664.hp196919, r := 67285, t := 104139, hrt := by decide, hc1 := Block17664.hc1196919, hpExp := Block17664.hpExp196919, ht := by decide },
  { original := ⟨17757, by norm_num⟩, p := 196919, hp := Block17664.hp196919, r := 114830, t := 186001, hrt := by decide, hc1 := Block17664.hc1196919, hpExp := Block17664.hpExp196919, ht := by decide },
  { original := ⟨17758, by norm_num⟩, p := 196919, hp := Block17664.hp196919, r := 168476, t := 103698, hrt := by decide, hc1 := Block17664.hc1196919, hpExp := Block17664.hpExp196919, ht := by decide },
  { original := ⟨17759, by norm_num⟩, p := 196991, hp := Block17664.hp196991, r := 71183, t := 195691, hrt := by decide, hc1 := Block17664.hc1196991, hpExp := Block17664.hpExp196991, ht := by decide },
  { original := ⟨17760, by norm_num⟩, p := 196991, hp := Block17664.hp196991, r := 180429, t := 70723, hrt := by decide, hc1 := Block17664.hc1196991, hpExp := Block17664.hpExp196991, ht := by decide },
  { original := ⟨17761, by norm_num⟩, p := 196991, hp := Block17664.hp196991, r := 187184, t := 127568, hrt := by decide, hc1 := Block17664.hc1196991, hpExp := Block17664.hpExp196991, ht := by decide },
  { original := ⟨17762, by norm_num⟩, p := 196993, hp := Block17664.hp196993, r := 73265, t := 53769, hrt := by decide, hc1 := Block17664.hc1196993, hpExp := Block17664.hpExp196993, ht := by decide },
  { original := ⟨17763, by norm_num⟩, p := 197003, hp := Block17664.hp197003, r := 5700, t := 180795, hrt := by decide, hc1 := Block17664.hc1197003, hpExp := Block17664.hpExp197003, ht := by decide },
  { original := ⟨17764, by norm_num⟩, p := 197009, hp := Block17664.hp197009, r := 173247, t := 20973, hrt := by decide, hc1 := Block17664.hc1197009, hpExp := Block17664.hpExp197009, ht := by decide },
  { original := ⟨17765, by norm_num⟩, p := 197023, hp := Block17664.hp197023, r := 92660, t := 165056, hrt := by decide, hc1 := Block17664.hc1197023, hpExp := Block17664.hpExp197023, ht := by decide },
  { original := ⟨17766, by norm_num⟩, p := 197023, hp := Block17664.hp197023, r := 154079, t := 89354, hrt := by decide, hc1 := Block17664.hc1197023, hpExp := Block17664.hpExp197023, ht := by decide },
  { original := ⟨17767, by norm_num⟩, p := 197023, hp := Block17664.hp197023, r := 175731, t := 139636, hrt := by decide, hc1 := Block17664.hc1197023, hpExp := Block17664.hpExp197023, ht := by decide },
  { original := ⟨17768, by norm_num⟩, p := 197033, hp := Block17664.hp197033, r := 38985, t := 112466, hrt := by decide, hc1 := Block17664.hc1197033, hpExp := Block17664.hpExp197033, ht := by decide },
  { original := ⟨17769, by norm_num⟩, p := 197033, hp := Block17664.hp197033, r := 166245, t := 168557, hrt := by decide, hc1 := Block17664.hc1197033, hpExp := Block17664.hpExp197033, ht := by decide },
  { original := ⟨17770, by norm_num⟩, p := 197033, hp := Block17664.hp197033, r := 166289, t := 113043, hrt := by decide, hc1 := Block17664.hc1197033, hpExp := Block17664.hpExp197033, ht := by decide },
  { original := ⟨17771, by norm_num⟩, p := 197059, hp := Block17664.hp197059, r := 2446, t := 96984, hrt := by decide, hc1 := Block17664.hc1197059, hpExp := Block17664.hpExp197059, ht := by decide },
  { original := ⟨17772, by norm_num⟩, p := 197063, hp := Block17664.hp197063, r := 145973, t := 35548, hrt := by decide, hc1 := Block17664.hc1197063, hpExp := Block17664.hpExp197063, ht := by decide },
  { original := ⟨17773, by norm_num⟩, p := 197089, hp := Block17664.hp197089, r := 117365, t := 28885, hrt := by decide, hc1 := Block17664.hc1197089, hpExp := Block17664.hpExp197089, ht := by decide },
  { original := ⟨17774, by norm_num⟩, p := 197123, hp := Block17664.hp197123, r := 21580, t := 21917, hrt := by decide, hc1 := Block17664.hc1197123, hpExp := Block17664.hpExp197123, ht := by decide },
  { original := ⟨17775, by norm_num⟩, p := 197137, hp := Block17664.hp197137, r := 58040, t := 158175, hrt := by decide, hc1 := Block17664.hc1197137, hpExp := Block17664.hpExp197137, ht := by decide },
  { original := ⟨17776, by norm_num⟩, p := 197147, hp := Block17664.hp197147, r := 167008, t := 16805, hrt := by decide, hc1 := Block17664.hc1197147, hpExp := Block17664.hpExp197147, ht := by decide },
  { original := ⟨17777, by norm_num⟩, p := 197159, hp := Block17664.hp197159, r := 17329, t := 2442, hrt := by decide, hc1 := Block17664.hc1197159, hpExp := Block17664.hpExp197159, ht := by decide },
  { original := ⟨17778, by norm_num⟩, p := 197161, hp := Block17664.hp197161, r := 156568, t := 58436, hrt := by decide, hc1 := Block17664.hc1197161, hpExp := Block17664.hpExp197161, ht := by decide },
  { original := ⟨17779, by norm_num⟩, p := 197207, hp := Block17664.hp197207, r := 26324, t := 11543, hrt := by decide, hc1 := Block17664.hc1197207, hpExp := Block17664.hpExp197207, ht := by decide },
  { original := ⟨17780, by norm_num⟩, p := 197221, hp := Block17664.hp197221, r := 385, t := 132688, hrt := by decide, hc1 := Block17664.hc1197221, hpExp := Block17664.hpExp197221, ht := by decide },
  { original := ⟨17781, by norm_num⟩, p := 197243, hp := Block17664.hp197243, r := 107, t := 4551, hrt := by decide, hc1 := Block17664.hc1197243, hpExp := Block17664.hpExp197243, ht := by decide },
  { original := ⟨17782, by norm_num⟩, p := 197243, hp := Block17664.hp197243, r := 65228, t := 20586, hrt := by decide, hc1 := Block17664.hc1197243, hpExp := Block17664.hpExp197243, ht := by decide },
  { original := ⟨17783, by norm_num⟩, p := 197243, hp := Block17664.hp197243, r := 84236, t := 172106, hrt := by decide, hc1 := Block17664.hc1197243, hpExp := Block17664.hpExp197243, ht := by decide },
  { original := ⟨17784, by norm_num⟩, p := 197257, hp := Block17664.hp197257, r := 9784, t := 4153, hrt := by decide, hc1 := Block17664.hc1197257, hpExp := Block17664.hpExp197257, ht := by decide },
  { original := ⟨17785, by norm_num⟩, p := 197261, hp := Block17664.hp197261, r := 99888, t := 164532, hrt := by decide, hc1 := Block17664.hc1197261, hpExp := Block17664.hpExp197261, ht := by decide },
  { original := ⟨17786, by norm_num⟩, p := 197261, hp := Block17664.hp197261, r := 115243, t := 179515, hrt := by decide, hc1 := Block17664.hc1197261, hpExp := Block17664.hpExp197261, ht := by decide },
  { original := ⟨17787, by norm_num⟩, p := 197261, hp := Block17664.hp197261, r := 126202, t := 50475, hrt := by decide, hc1 := Block17664.hc1197261, hpExp := Block17664.hpExp197261, ht := by decide },
  { original := ⟨17788, by norm_num⟩, p := 197279, hp := Block17664.hp197279, r := 147131, t := 16005, hrt := by decide, hc1 := Block17664.hc1197279, hpExp := Block17664.hpExp197279, ht := by decide },
  { original := ⟨17789, by norm_num⟩, p := 197279, hp := Block17664.hp197279, r := 147421, t := 26697, hrt := by decide, hc1 := Block17664.hc1197279, hpExp := Block17664.hpExp197279, ht := by decide },
  { original := ⟨17790, by norm_num⟩, p := 197279, hp := Block17664.hp197279, r := 149192, t := 154577, hrt := by decide, hc1 := Block17664.hc1197279, hpExp := Block17664.hpExp197279, ht := by decide },
  { original := ⟨17791, by norm_num⟩, p := 197293, hp := Block17664.hp197293, r := 99668, t := 170068, hrt := by decide, hc1 := Block17664.hc1197293, hpExp := Block17664.hpExp197293, ht := by decide },
  { original := ⟨17792, by norm_num⟩, p := 197299, hp := Block17664.hp197299, r := 45473, t := 58428, hrt := by decide, hc1 := Block17664.hc1197299, hpExp := Block17664.hpExp197299, ht := by decide },
  { original := ⟨17793, by norm_num⟩, p := 197339, hp := Block17664.hp197339, r := 85018, t := 49582, hrt := by decide, hc1 := Block17664.hc1197339, hpExp := Block17664.hpExp197339, ht := by decide },
  { original := ⟨17794, by norm_num⟩, p := 197341, hp := Block17664.hp197341, r := 56549, t := 72236, hrt := by decide, hc1 := Block17664.hc1197341, hpExp := Block17664.hpExp197341, ht := by decide },
  { original := ⟨17795, by norm_num⟩, p := 197347, hp := Block17664.hp197347, r := 17408, t := 20653, hrt := by decide, hc1 := Block17664.hc1197347, hpExp := Block17664.hpExp197347, ht := by decide },
  { original := ⟨17796, by norm_num⟩, p := 197359, hp := Block17664.hp197359, r := 20289, t := 86738, hrt := by decide, hc1 := Block17664.hc1197359, hpExp := Block17664.hpExp197359, ht := by decide },
  { original := ⟨17797, by norm_num⟩, p := 197381, hp := Block17664.hp197381, r := 75102, t := 28915, hrt := by decide, hc1 := Block17664.hc1197381, hpExp := Block17664.hpExp197381, ht := by decide },
  { original := ⟨17798, by norm_num⟩, p := 197389, hp := Block17664.hp197389, r := 69715, t := 117998, hrt := by decide, hc1 := Block17664.hc1197389, hpExp := Block17664.hpExp197389, ht := by decide },
  { original := ⟨17799, by norm_num⟩, p := 197419, hp := Block17664.hp197419, r := 195638, t := 153358, hrt := by decide, hc1 := Block17664.hc1197419, hpExp := Block17664.hpExp197419, ht := by decide },
  { original := ⟨17800, by norm_num⟩, p := 197423, hp := Block17664.hp197423, r := 77131, t := 97049, hrt := by decide, hc1 := Block17664.hc1197423, hpExp := Block17664.hpExp197423, ht := by decide },
  { original := ⟨17801, by norm_num⟩, p := 197441, hp := Block17664.hp197441, r := 121904, t := 190620, hrt := by decide, hc1 := Block17664.hc1197441, hpExp := Block17664.hpExp197441, ht := by decide },
  { original := ⟨17802, by norm_num⟩, p := 197479, hp := Block17664.hp197479, r := 38133, t := 88090, hrt := by decide, hc1 := Block17664.hc1197479, hpExp := Block17664.hpExp197479, ht := by decide },
  { original := ⟨17803, by norm_num⟩, p := 197539, hp := Block17664.hp197539, r := 121507, t := 132867, hrt := by decide, hc1 := Block17664.hc1197539, hpExp := Block17664.hpExp197539, ht := by decide },
  { original := ⟨17804, by norm_num⟩, p := 197551, hp := Block17664.hp197551, r := 46682, t := 87751, hrt := by decide, hc1 := Block17664.hc1197551, hpExp := Block17664.hpExp197551, ht := by decide },
  { original := ⟨17805, by norm_num⟩, p := 197567, hp := Block17664.hp197567, r := 5315, t := 130994, hrt := by decide, hc1 := Block17664.hc1197567, hpExp := Block17664.hpExp197567, ht := by decide },
  { original := ⟨17806, by norm_num⟩, p := 197567, hp := Block17664.hp197567, r := 138610, t := 139314, hrt := by decide, hc1 := Block17664.hc1197567, hpExp := Block17664.hpExp197567, ht := by decide },
  { original := ⟨17807, by norm_num⟩, p := 197567, hp := Block17664.hp197567, r := 171503, t := 124826, hrt := by decide, hc1 := Block17664.hc1197567, hpExp := Block17664.hpExp197567, ht := by decide },
  { original := ⟨17808, by norm_num⟩, p := 197569, hp := Block17664.hp197569, r := 9902, t := 1289, hrt := by decide, hc1 := Block17664.hc1197569, hpExp := Block17664.hpExp197569, ht := by decide },
  { original := ⟨17809, by norm_num⟩, p := 197573, hp := Block17664.hp197573, r := 88532, t := 82314, hrt := by decide, hc1 := Block17664.hc1197573, hpExp := Block17664.hpExp197573, ht := by decide },
  { original := ⟨17810, by norm_num⟩, p := 197599, hp := Block17664.hp197599, r := 49525, t := 86228, hrt := by decide, hc1 := Block17664.hc1197599, hpExp := Block17664.hpExp197599, ht := by decide },
  { original := ⟨17811, by norm_num⟩, p := 197609, hp := Block17664.hp197609, r := 54141, t := 180428, hrt := by decide, hc1 := Block17664.hc1197609, hpExp := Block17664.hpExp197609, ht := by decide },
  { original := ⟨17812, by norm_num⟩, p := 197609, hp := Block17664.hp197609, r := 102663, t := 179868, hrt := by decide, hc1 := Block17664.hc1197609, hpExp := Block17664.hpExp197609, ht := by decide },
  { original := ⟨17813, by norm_num⟩, p := 197609, hp := Block17664.hp197609, r := 160124, t := 34922, hrt := by decide, hc1 := Block17664.hc1197609, hpExp := Block17664.hpExp197609, ht := by decide },
  { original := ⟨17814, by norm_num⟩, p := 197641, hp := Block17664.hp197641, r := 132864, t := 121657, hrt := by decide, hc1 := Block17664.hc1197641, hpExp := Block17664.hpExp197641, ht := by decide },
  { original := ⟨17815, by norm_num⟩, p := 197677, hp := Block17664.hp197677, r := 59263, t := 107594, hrt := by decide, hc1 := Block17664.hc1197677, hpExp := Block17664.hpExp197677, ht := by decide },
  { original := ⟨17816, by norm_num⟩, p := 197689, hp := Block17664.hp197689, r := 69155, t := 25236, hrt := by decide, hc1 := Block17664.hc1197689, hpExp := Block17664.hpExp197689, ht := by decide },
  { original := ⟨17817, by norm_num⟩, p := 197699, hp := Block17664.hp197699, r := 110762, t := 68546, hrt := by decide, hc1 := Block17664.hc1197699, hpExp := Block17664.hpExp197699, ht := by decide },
  { original := ⟨17818, by norm_num⟩, p := 197699, hp := Block17664.hp197699, r := 123978, t := 112716, hrt := by decide, hc1 := Block17664.hc1197699, hpExp := Block17664.hpExp197699, ht := by decide },
  { original := ⟨17819, by norm_num⟩, p := 197699, hp := Block17664.hp197699, r := 176882, t := 16437, hrt := by decide, hc1 := Block17664.hc1197699, hpExp := Block17664.hpExp197699, ht := by decide },
  { original := ⟨17820, by norm_num⟩, p := 197711, hp := Block17664.hp197711, r := 23873, t := 161410, hrt := by decide, hc1 := Block17664.hc1197711, hpExp := Block17664.hpExp197711, ht := by decide },
  { original := ⟨17821, by norm_num⟩, p := 197711, hp := Block17664.hp197711, r := 108332, t := 127760, hrt := by decide, hc1 := Block17664.hc1197711, hpExp := Block17664.hpExp197711, ht := by decide },
  { original := ⟨17822, by norm_num⟩, p := 197711, hp := Block17664.hp197711, r := 171117, t := 106252, hrt := by decide, hc1 := Block17664.hc1197711, hpExp := Block17664.hpExp197711, ht := by decide },
  { original := ⟨17823, by norm_num⟩, p := 197713, hp := Block17664.hp197713, r := 65052, t := 40054, hrt := by decide, hc1 := Block17664.hc1197713, hpExp := Block17664.hpExp197713, ht := by decide },
  { original := ⟨17824, by norm_num⟩, p := 197741, hp := Block17664.hp197741, r := 155598, t := 149314, hrt := by decide, hc1 := Block17664.hc1197741, hpExp := Block17664.hpExp197741, ht := by decide },
  { original := ⟨17825, by norm_num⟩, p := 197753, hp := Block17664.hp197753, r := 194688, t := 76064, hrt := by decide, hc1 := Block17664.hc1197753, hpExp := Block17664.hpExp197753, ht := by decide },
  { original := ⟨17826, by norm_num⟩, p := 197759, hp := Block17664.hp197759, r := 22186, t := 91553, hrt := by decide, hc1 := Block17664.hc1197759, hpExp := Block17664.hpExp197759, ht := by decide },
  { original := ⟨17827, by norm_num⟩, p := 197759, hp := Block17664.hp197759, r := 40078, t := 94632, hrt := by decide, hc1 := Block17664.hc1197759, hpExp := Block17664.hpExp197759, ht := by decide },
  { original := ⟨17828, by norm_num⟩, p := 197759, hp := Block17664.hp197759, r := 142036, t := 11574, hrt := by decide, hc1 := Block17664.hc1197759, hpExp := Block17664.hpExp197759, ht := by decide },
  { original := ⟨17829, by norm_num⟩, p := 197767, hp := Block17664.hp197767, r := 10732, t := 189389, hrt := by decide, hc1 := Block17664.hc1197767, hpExp := Block17664.hpExp197767, ht := by decide },
  { original := ⟨17830, by norm_num⟩, p := 197779, hp := Block17664.hp197779, r := 156044, t := 24567, hrt := by decide, hc1 := Block17664.hc1197779, hpExp := Block17664.hpExp197779, ht := by decide },
  { original := ⟨17831, by norm_num⟩, p := 197803, hp := Block17664.hp197803, r := 51922, t := 93738, hrt := by decide, hc1 := Block17664.hc1197803, hpExp := Block17664.hpExp197803, ht := by decide },
  { original := ⟨17832, by norm_num⟩, p := 197807, hp := Block17664.hp197807, r := 172676, t := 138713, hrt := by decide, hc1 := Block17664.hc1197807, hpExp := Block17664.hpExp197807, ht := by decide },
  { original := ⟨17833, by norm_num⟩, p := 197837, hp := Block17664.hp197837, r := 67553, t := 58994, hrt := by decide, hc1 := Block17664.hc1197837, hpExp := Block17664.hpExp197837, ht := by decide },
  { original := ⟨17834, by norm_num⟩, p := 197887, hp := Block17664.hp197887, r := 44635, t := 133270, hrt := by decide, hc1 := Block17664.hc1197887, hpExp := Block17664.hpExp197887, ht := by decide },
  { original := ⟨17835, by norm_num⟩, p := 197891, hp := Block17664.hp197891, r := 94681, t := 167301, hrt := by decide, hc1 := Block17664.hc1197891, hpExp := Block17664.hpExp197891, ht := by decide },
  { original := ⟨17836, by norm_num⟩, p := 197909, hp := Block17664.hp197909, r := 41171, t := 103102, hrt := by decide, hc1 := Block17664.hc1197909, hpExp := Block17664.hpExp197909, ht := by decide },
  { original := ⟨17837, by norm_num⟩, p := 197927, hp := Block17664.hp197927, r := 68461, t := 45968, hrt := by decide, hc1 := Block17664.hc1197927, hpExp := Block17664.hpExp197927, ht := by decide },
  { original := ⟨17838, by norm_num⟩, p := 197933, hp := Block17664.hp197933, r := 19272, t := 40096, hrt := by decide, hc1 := Block17664.hc1197933, hpExp := Block17664.hpExp197933, ht := by decide },
  { original := ⟨17839, by norm_num⟩, p := 197959, hp := Block17664.hp197959, r := 24575, t := 125481, hrt := by decide, hc1 := Block17664.hc1197959, hpExp := Block17664.hpExp197959, ht := by decide },
  { original := ⟨17840, by norm_num⟩, p := 197959, hp := Block17664.hp197959, r := 25346, t := 7729, hrt := by decide, hc1 := Block17664.hc1197959, hpExp := Block17664.hpExp197959, ht := by decide },
  { original := ⟨17841, by norm_num⟩, p := 197959, hp := Block17664.hp197959, r := 154845, t := 64749, hrt := by decide, hc1 := Block17664.hc1197959, hpExp := Block17664.hpExp197959, ht := by decide },
  { original := ⟨17842, by norm_num⟩, p := 198013, hp := Block17664.hp198013, r := 3618, t := 619, hrt := by decide, hc1 := Block17664.hc1198013, hpExp := Block17664.hpExp198013, ht := by decide },
  { original := ⟨17843, by norm_num⟩, p := 198013, hp := Block17664.hp198013, r := 129910, t := 125565, hrt := by decide, hc1 := Block17664.hc1198013, hpExp := Block17664.hpExp198013, ht := by decide },
  { original := ⟨17844, by norm_num⟩, p := 198013, hp := Block17664.hp198013, r := 172020, t := 71829, hrt := by decide, hc1 := Block17664.hc1198013, hpExp := Block17664.hpExp198013, ht := by decide },
  { original := ⟨17845, by norm_num⟩, p := 198017, hp := Block17664.hp198017, r := 28806, t := 181460, hrt := by decide, hc1 := Block17664.hc1198017, hpExp := Block17664.hpExp198017, ht := by decide },
  { original := ⟨17846, by norm_num⟩, p := 198017, hp := Block17664.hp198017, r := 91182, t := 14877, hrt := by decide, hc1 := Block17664.hc1198017, hpExp := Block17664.hpExp198017, ht := by decide },
  { original := ⟨17847, by norm_num⟩, p := 198017, hp := Block17664.hp198017, r := 149697, t := 1680, hrt := by decide, hc1 := Block17664.hc1198017, hpExp := Block17664.hpExp198017, ht := by decide },
  { original := ⟨17848, by norm_num⟩, p := 198031, hp := Block17664.hp198031, r := 182766, t := 42443, hrt := by decide, hc1 := Block17664.hc1198031, hpExp := Block17664.hpExp198031, ht := by decide },
  { original := ⟨17849, by norm_num⟩, p := 198043, hp := Block17664.hp198043, r := 102762, t := 148322, hrt := by decide, hc1 := Block17664.hc1198043, hpExp := Block17664.hpExp198043, ht := by decide },
  { original := ⟨17850, by norm_num⟩, p := 198043, hp := Block17664.hp198043, r := 121394, t := 44636, hrt := by decide, hc1 := Block17664.hc1198043, hpExp := Block17664.hpExp198043, ht := by decide },
  { original := ⟨17851, by norm_num⟩, p := 198043, hp := Block17664.hp198043, r := 156548, t := 5085, hrt := by decide, hc1 := Block17664.hc1198043, hpExp := Block17664.hpExp198043, ht := by decide },
  { original := ⟨17852, by norm_num⟩, p := 198073, hp := Block17664.hp198073, r := 82380, t := 75013, hrt := by decide, hc1 := Block17664.hc1198073, hpExp := Block17664.hpExp198073, ht := by decide },
  { original := ⟨17853, by norm_num⟩, p := 198083, hp := Block17664.hp198083, r := 144206, t := 60705, hrt := by decide, hc1 := Block17664.hc1198083, hpExp := Block17664.hpExp198083, ht := by decide },
  { original := ⟨17854, by norm_num⟩, p := 198091, hp := Block17664.hp198091, r := 9298, t := 64916, hrt := by decide, hc1 := Block17664.hc1198091, hpExp := Block17664.hpExp198091, ht := by decide },
  { original := ⟨17855, by norm_num⟩, p := 198097, hp := Block17664.hp198097, r := 166347, t := 3683, hrt := by decide, hc1 := Block17664.hc1198097, hpExp := Block17664.hpExp198097, ht := by decide },
  { original := ⟨17856, by norm_num⟩, p := 198109, hp := Block17664.hp198109, r := 131951, t := 97055, hrt := by decide, hc1 := Block17664.hc1198109, hpExp := Block17664.hpExp198109, ht := by decide },
  { original := ⟨17857, by norm_num⟩, p := 198127, hp := Block17664.hp198127, r := 190687, t := 53097, hrt := by decide, hc1 := Block17664.hc1198127, hpExp := Block17664.hpExp198127, ht := by decide },
  { original := ⟨17858, by norm_num⟩, p := 198139, hp := Block17664.hp198139, r := 114788, t := 102456, hrt := by decide, hc1 := Block17664.hc1198139, hpExp := Block17664.hpExp198139, ht := by decide },
  { original := ⟨17859, by norm_num⟩, p := 198179, hp := Block17664.hp198179, r := 149600, t := 67687, hrt := by decide, hc1 := Block17664.hc1198179, hpExp := Block17664.hpExp198179, ht := by decide },
  { original := ⟨17860, by norm_num⟩, p := 198193, hp := Block17664.hp198193, r := 119041, t := 175520, hrt := by decide, hc1 := Block17664.hc1198193, hpExp := Block17664.hpExp198193, ht := by decide },
  { original := ⟨17861, by norm_num⟩, p := 198197, hp := Block17664.hp198197, r := 170096, t := 47491, hrt := by decide, hc1 := Block17664.hc1198197, hpExp := Block17664.hpExp198197, ht := by decide },
  { original := ⟨17862, by norm_num⟩, p := 198221, hp := Block17664.hp198221, r := 73820, t := 185119, hrt := by decide, hc1 := Block17664.hc1198221, hpExp := Block17664.hpExp198221, ht := by decide },
  { original := ⟨17863, by norm_num⟩, p := 198223, hp := Block17664.hp198223, r := 188240, t := 40918, hrt := by decide, hc1 := Block17664.hc1198223, hpExp := Block17664.hpExp198223, ht := by decide },
  { original := ⟨17864, by norm_num⟩, p := 198241, hp := Block17664.hp198241, r := 140279, t := 38717, hrt := by decide, hc1 := Block17664.hc1198241, hpExp := Block17664.hpExp198241, ht := by decide },
  { original := ⟨17865, by norm_num⟩, p := 198257, hp := Block17664.hp198257, r := 138008, t := 156055, hrt := by decide, hc1 := Block17664.hc1198257, hpExp := Block17664.hpExp198257, ht := by decide },
  { original := ⟨17866, by norm_num⟩, p := 198259, hp := Block17664.hp198259, r := 38904, t := 155954, hrt := by decide, hc1 := Block17664.hc1198259, hpExp := Block17664.hpExp198259, ht := by decide },
  { original := ⟨17867, by norm_num⟩, p := 198259, hp := Block17664.hp198259, r := 69918, t := 96811, hrt := by decide, hc1 := Block17664.hc1198259, hpExp := Block17664.hpExp198259, ht := by decide },
  { original := ⟨17868, by norm_num⟩, p := 198259, hp := Block17664.hp198259, r := 145335, t := 143753, hrt := by decide, hc1 := Block17664.hc1198259, hpExp := Block17664.hpExp198259, ht := by decide },
  { original := ⟨17869, by norm_num⟩, p := 198277, hp := Block17664.hp198277, r := 82446, t := 19582, hrt := by decide, hc1 := Block17664.hc1198277, hpExp := Block17664.hpExp198277, ht := by decide },
  { original := ⟨17870, by norm_num⟩, p := 198277, hp := Block17664.hp198277, r := 89298, t := 100848, hrt := by decide, hc1 := Block17664.hc1198277, hpExp := Block17664.hpExp198277, ht := by decide },
  { original := ⟨17871, by norm_num⟩, p := 198277, hp := Block17664.hp198277, r := 177843, t := 77847, hrt := by decide, hc1 := Block17664.hc1198277, hpExp := Block17664.hpExp198277, ht := by decide },
  { original := ⟨17872, by norm_num⟩, p := 198281, hp := Block17664.hp198281, r := 55248, t := 147095, hrt := by decide, hc1 := Block17664.hc1198281, hpExp := Block17664.hpExp198281, ht := by decide },
  { original := ⟨17873, by norm_num⟩, p := 198301, hp := Block17664.hp198301, r := 74166, t := 27040, hrt := by decide, hc1 := Block17664.hc1198301, hpExp := Block17664.hpExp198301, ht := by decide },
  { original := ⟨17874, by norm_num⟩, p := 198313, hp := Block17664.hp198313, r := 53848, t := 65990, hrt := by decide, hc1 := Block17664.hc1198313, hpExp := Block17664.hpExp198313, ht := by decide },
  { original := ⟨17875, by norm_num⟩, p := 198313, hp := Block17664.hp198313, r := 91013, t := 93943, hrt := by decide, hc1 := Block17664.hc1198313, hpExp := Block17664.hpExp198313, ht := by decide },
  { original := ⟨17876, by norm_num⟩, p := 198313, hp := Block17664.hp198313, r := 118995, t := 38380, hrt := by decide, hc1 := Block17664.hc1198313, hpExp := Block17664.hpExp198313, ht := by decide },
  { original := ⟨17877, by norm_num⟩, p := 198323, hp := Block17664.hp198323, r := 80232, t := 35662, hrt := by decide, hc1 := Block17664.hc1198323, hpExp := Block17664.hpExp198323, ht := by decide },
  { original := ⟨17878, by norm_num⟩, p := 198349, hp := Block17664.hp198349, r := 131647, t := 156562, hrt := by decide, hc1 := Block17664.hc1198349, hpExp := Block17664.hpExp198349, ht := by decide },
  { original := ⟨17879, by norm_num⟩, p := 198377, hp := Block17664.hp198377, r := 5641, t := 102279, hrt := by decide, hc1 := Block17664.hc1198377, hpExp := Block17664.hpExp198377, ht := by decide },
  { original := ⟨17880, by norm_num⟩, p := 198397, hp := Block17664.hp198397, r := 69582, t := 5993, hrt := by decide, hc1 := Block17664.hc1198397, hpExp := Block17664.hpExp198397, ht := by decide },
  { original := ⟨17881, by norm_num⟩, p := 198397, hp := Block17664.hp198397, r := 119675, t := 167362, hrt := by decide, hc1 := Block17664.hc1198397, hpExp := Block17664.hpExp198397, ht := by decide },
  { original := ⟨17882, by norm_num⟩, p := 198397, hp := Block17664.hp198397, r := 157643, t := 25042, hrt := by decide, hc1 := Block17664.hc1198397, hpExp := Block17664.hpExp198397, ht := by decide },
  { original := ⟨17883, by norm_num⟩, p := 198409, hp := Block17664.hp198409, r := 38947, t := 35203, hrt := by decide, hc1 := Block17664.hc1198409, hpExp := Block17664.hpExp198409, ht := by decide },
  { original := ⟨17884, by norm_num⟩, p := 198427, hp := Block17664.hp198427, r := 63662, t := 116711, hrt := by decide, hc1 := Block17664.hc1198427, hpExp := Block17664.hpExp198427, ht := by decide },
  { original := ⟨17885, by norm_num⟩, p := 198427, hp := Block17664.hp198427, r := 75960, t := 5302, hrt := by decide, hc1 := Block17664.hc1198427, hpExp := Block17664.hpExp198427, ht := by decide },
  { original := ⟨17886, by norm_num⟩, p := 198427, hp := Block17664.hp198427, r := 133007, t := 76414, hrt := by decide, hc1 := Block17664.hc1198427, hpExp := Block17664.hpExp198427, ht := by decide },
  { original := ⟨17887, by norm_num⟩, p := 198437, hp := Block17664.hp198437, r := 59163, t := 86754, hrt := by decide, hc1 := Block17664.hc1198437, hpExp := Block17664.hpExp198437, ht := by decide },
  { original := ⟨17888, by norm_num⟩, p := 198463, hp := Block17664.hp198463, r := 76876, t := 88881, hrt := by decide, hc1 := Block17664.hc1198463, hpExp := Block17664.hpExp198463, ht := by decide },
  { original := ⟨17889, by norm_num⟩, p := 198463, hp := Block17664.hp198463, r := 96346, t := 50745, hrt := by decide, hc1 := Block17664.hc1198463, hpExp := Block17664.hpExp198463, ht := by decide },
  { original := ⟨17890, by norm_num⟩, p := 198463, hp := Block17664.hp198463, r := 111449, t := 58837, hrt := by decide, hc1 := Block17664.hc1198463, hpExp := Block17664.hpExp198463, ht := by decide },
  { original := ⟨17891, by norm_num⟩, p := 198469, hp := Block17664.hp198469, r := 81803, t := 9819, hrt := by decide, hc1 := Block17664.hc1198469, hpExp := Block17664.hpExp198469, ht := by decide },
  { original := ⟨17892, by norm_num⟩, p := 198469, hp := Block17664.hp198469, r := 91515, t := 38296, hrt := by decide, hc1 := Block17664.hc1198469, hpExp := Block17664.hpExp198469, ht := by decide },
  { original := ⟨17893, by norm_num⟩, p := 198469, hp := Block17664.hp198469, r := 127237, t := 150354, hrt := by decide, hc1 := Block17664.hc1198469, hpExp := Block17664.hpExp198469, ht := by decide },
  { original := ⟨17894, by norm_num⟩, p := 198529, hp := Block17664.hp198529, r := 37455, t := 97162, hrt := by decide, hc1 := Block17664.hc1198529, hpExp := Block17664.hpExp198529, ht := by decide },
  { original := ⟨17895, by norm_num⟩, p := 198571, hp := Block17664.hp198571, r := 131349, t := 141322, hrt := by decide, hc1 := Block17664.hc1198571, hpExp := Block17664.hpExp198571, ht := by decide },
  { original := ⟨17896, by norm_num⟩, p := 198589, hp := Block17664.hp198589, r := 10899, t := 136280, hrt := by decide, hc1 := Block17664.hc1198589, hpExp := Block17664.hpExp198589, ht := by decide },
  { original := ⟨17897, by norm_num⟩, p := 198589, hp := Block17664.hp198589, r := 21132, t := 94418, hrt := by decide, hc1 := Block17664.hc1198589, hpExp := Block17664.hpExp198589, ht := by decide },
  { original := ⟨17898, by norm_num⟩, p := 198589, hp := Block17664.hp198589, r := 140881, t := 166480, hrt := by decide, hc1 := Block17664.hc1198589, hpExp := Block17664.hpExp198589, ht := by decide },
  { original := ⟨17899, by norm_num⟩, p := 198599, hp := Block17664.hp198599, r := 44802, t := 131698, hrt := by decide, hc1 := Block17664.hc1198599, hpExp := Block17664.hpExp198599, ht := by decide },
  { original := ⟨17900, by norm_num⟩, p := 198599, hp := Block17664.hp198599, r := 58743, t := 76642, hrt := by decide, hc1 := Block17664.hc1198599, hpExp := Block17664.hpExp198599, ht := by decide },
  { original := ⟨17901, by norm_num⟩, p := 198599, hp := Block17664.hp198599, r := 190229, t := 188858, hrt := by decide, hc1 := Block17664.hc1198599, hpExp := Block17664.hpExp198599, ht := by decide },
  { original := ⟨17902, by norm_num⟩, p := 198623, hp := Block17664.hp198623, r := 146660, t := 40972, hrt := by decide, hc1 := Block17664.hc1198623, hpExp := Block17664.hpExp198623, ht := by decide },
  { original := ⟨17903, by norm_num⟩, p := 198623, hp := Block17664.hp198623, r := 167508, t := 102182, hrt := by decide, hc1 := Block17664.hc1198623, hpExp := Block17664.hpExp198623, ht := by decide },
  { original := ⟨17904, by norm_num⟩, p := 198623, hp := Block17664.hp198623, r := 172229, t := 55469, hrt := by decide, hc1 := Block17664.hc1198623, hpExp := Block17664.hpExp198623, ht := by decide },
  { original := ⟨17905, by norm_num⟩, p := 198637, hp := Block17664.hp198637, r := 50131, t := 89674, hrt := by decide, hc1 := Block17664.hc1198637, hpExp := Block17664.hpExp198637, ht := by decide },
  { original := ⟨17906, by norm_num⟩, p := 198647, hp := Block17664.hp198647, r := 184077, t := 29259, hrt := by decide, hc1 := Block17664.hc1198647, hpExp := Block17664.hpExp198647, ht := by decide },
  { original := ⟨17907, by norm_num⟩, p := 198659, hp := Block17664.hp198659, r := 38145, t := 158862, hrt := by decide, hc1 := Block17664.hc1198659, hpExp := Block17664.hpExp198659, ht := by decide },
  { original := ⟨17908, by norm_num⟩, p := 198673, hp := Block17664.hp198673, r := 58323, t := 13068, hrt := by decide, hc1 := Block17664.hc1198673, hpExp := Block17664.hpExp198673, ht := by decide },
  { original := ⟨17909, by norm_num⟩, p := 198701, hp := Block17664.hp198701, r := 18388, t := 92633, hrt := by decide, hc1 := Block17664.hc1198701, hpExp := Block17664.hpExp198701, ht := by decide },
  { original := ⟨17910, by norm_num⟩, p := 198719, hp := Block17664.hp198719, r := 52095, t := 194467, hrt := by decide, hc1 := Block17664.hc1198719, hpExp := Block17664.hpExp198719, ht := by decide },
  { original := ⟨17911, by norm_num⟩, p := 198733, hp := Block17664.hp198733, r := 157270, t := 149384, hrt := by decide, hc1 := Block17664.hc1198733, hpExp := Block17664.hpExp198733, ht := by decide },
  { original := ⟨17912, by norm_num⟩, p := 198769, hp := Block17664.hp198769, r := 8994, t := 141999, hrt := by decide, hc1 := Block17664.hc1198769, hpExp := Block17664.hpExp198769, ht := by decide },
  { original := ⟨17913, by norm_num⟩, p := 198769, hp := Block17664.hp198769, r := 34160, t := 101603, hrt := by decide, hc1 := Block17664.hc1198769, hpExp := Block17664.hpExp198769, ht := by decide },
  { original := ⟨17914, by norm_num⟩, p := 198769, hp := Block17664.hp198769, r := 96730, t := 153936, hrt := by decide, hc1 := Block17664.hc1198769, hpExp := Block17664.hpExp198769, ht := by decide },
  { original := ⟨17915, by norm_num⟩, p := 198811, hp := Block17664.hp198811, r := 11415, t := 99529, hrt := by decide, hc1 := Block17664.hc1198811, hpExp := Block17664.hpExp198811, ht := by decide },
  { original := ⟨17916, by norm_num⟩, p := 198817, hp := Block17664.hp198817, r := 30099, t := 131552, hrt := by decide, hc1 := Block17664.hc1198817, hpExp := Block17664.hpExp198817, ht := by decide },
  { original := ⟨17917, by norm_num⟩, p := 198823, hp := Block17664.hp198823, r := 27087, t := 86582, hrt := by decide, hc1 := Block17664.hc1198823, hpExp := Block17664.hpExp198823, ht := by decide },
  { original := ⟨17918, by norm_num⟩, p := 198833, hp := Block17664.hp198833, r := 181221, t := 103648, hrt := by decide, hc1 := Block17664.hc1198833, hpExp := Block17664.hpExp198833, ht := by decide },
  { original := ⟨17919, by norm_num⟩, p := 198841, hp := Block17664.hp198841, r := 185739, t := 125431, hrt := by decide, hc1 := Block17664.hc1198841, hpExp := Block17664.hpExp198841, ht := by decide },
  { original := ⟨17920, by norm_num⟩, p := 198851, hp := Block17664.hp198851, r := 102567, t := 118369, hrt := by decide, hc1 := Block17664.hc1198851, hpExp := Block17664.hpExp198851, ht := by decide },
  { original := ⟨17921, by norm_num⟩, p := 198851, hp := Block17664.hp198851, r := 146451, t := 112007, hrt := by decide, hc1 := Block17664.hc1198851, hpExp := Block17664.hpExp198851, ht := by decide },
  { original := ⟨17922, by norm_num⟩, p := 198851, hp := Block17664.hp198851, r := 173449, t := 167326, hrt := by decide, hc1 := Block17664.hc1198851, hpExp := Block17664.hpExp198851, ht := by decide },
  { original := ⟨17923, by norm_num⟩, p := 198899, hp := Block17664.hp198899, r := 2220, t := 139599, hrt := by decide, hc1 := Block17664.hc1198899, hpExp := Block17664.hpExp198899, ht := by decide },
  { original := ⟨17924, by norm_num⟩, p := 198899, hp := Block17664.hp198899, r := 117055, t := 1485, hrt := by decide, hc1 := Block17664.hc1198899, hpExp := Block17664.hpExp198899, ht := by decide },
  { original := ⟨17925, by norm_num⟩, p := 198899, hp := Block17664.hp198899, r := 134356, t := 57815, hrt := by decide, hc1 := Block17664.hc1198899, hpExp := Block17664.hpExp198899, ht := by decide },
  { original := ⟨17926, by norm_num⟩, p := 198901, hp := Block17664.hp198901, r := 177635, t := 29856, hrt := by decide, hc1 := Block17664.hc1198901, hpExp := Block17664.hpExp198901, ht := by decide },
  { original := ⟨17927, by norm_num⟩, p := 198937, hp := Block17664.hp198937, r := 45180, t := 118036, hrt := by decide, hc1 := Block17664.hc1198937, hpExp := Block17664.hpExp198937, ht := by decide },
  { original := ⟨17928, by norm_num⟩, p := 198941, hp := Block17664.hp198941, r := 63394, t := 151678, hrt := by decide, hc1 := Block17664.hc1198941, hpExp := Block17664.hpExp198941, ht := by decide },
  { original := ⟨17929, by norm_num⟩, p := 198943, hp := Block17664.hp198943, r := 110356, t := 187224, hrt := by decide, hc1 := Block17664.hc1198943, hpExp := Block17664.hpExp198943, ht := by decide },
  { original := ⟨17930, by norm_num⟩, p := 198943, hp := Block17664.hp198943, r := 147532, t := 156293, hrt := by decide, hc1 := Block17664.hc1198943, hpExp := Block17664.hpExp198943, ht := by decide },
  { original := ⟨17931, by norm_num⟩, p := 198943, hp := Block17664.hp198943, r := 180452, t := 54369, hrt := by decide, hc1 := Block17664.hc1198943, hpExp := Block17664.hpExp198943, ht := by decide },
  { original := ⟨17932, by norm_num⟩, p := 198953, hp := Block17664.hp198953, r := 82867, t := 143322, hrt := by decide, hc1 := Block17664.hc1198953, hpExp := Block17664.hpExp198953, ht := by decide },
  { original := ⟨17933, by norm_num⟩, p := 198959, hp := Block17664.hp198959, r := 68187, t := 172307, hrt := by decide, hc1 := Block17664.hc1198959, hpExp := Block17664.hpExp198959, ht := by decide },
  { original := ⟨17934, by norm_num⟩, p := 198959, hp := Block17664.hp198959, r := 176268, t := 66566, hrt := by decide, hc1 := Block17664.hc1198959, hpExp := Block17664.hpExp198959, ht := by decide },
  { original := ⟨17935, by norm_num⟩, p := 198959, hp := Block17664.hp198959, r := 191628, t := 159045, hrt := by decide, hc1 := Block17664.hc1198959, hpExp := Block17664.hpExp198959, ht := by decide },
  { original := ⟨17936, by norm_num⟩, p := 198967, hp := Block17664.hp198967, r := 138055, t := 147138, hrt := by decide, hc1 := Block17664.hc1198967, hpExp := Block17664.hpExp198967, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime17664 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert17664 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert17664_original : CertSeq 17664 cert17664 := by intro i; fin_cases i <;> rfl

theorem cert17664_rawRoot (i : Fin 256) : rawEval (cert17664 i).p (cert17664 i).r = 0 := by
  exact cert_rawRoot (cert17664 i)

@[simp] theorem prime17664_absNorm (i : Fin 256) :
    (prime17664 i).asIdeal.absNorm = (cert17664 i).p := by
  simp [prime17664]

@[simp] theorem prime17664_inertiaDeg (i : Fin 256) :
    (prime17664 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime17664]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert17664_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert17664_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime17664_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime17664_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
