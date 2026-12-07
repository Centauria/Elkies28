import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block33792
theorem hp400559 : Nat.Prime 400559 := by norm_num
theorem hc1400559 : (K28Cubic.c1 : ZMod 400559) ≠ 0 := by decide
theorem hpExp400559 : ¬ 400559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400597 : Nat.Prime 400597 := by norm_num
theorem hc1400597 : (K28Cubic.c1 : ZMod 400597) ≠ 0 := by decide
theorem hpExp400597 : ¬ 400597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400607 : Nat.Prime 400607 := by norm_num
theorem hc1400607 : (K28Cubic.c1 : ZMod 400607) ≠ 0 := by decide
theorem hpExp400607 : ¬ 400607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400619 : Nat.Prime 400619 := by norm_num
theorem hc1400619 : (K28Cubic.c1 : ZMod 400619) ≠ 0 := by decide
theorem hpExp400619 : ¬ 400619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400651 : Nat.Prime 400651 := by norm_num
theorem hc1400651 : (K28Cubic.c1 : ZMod 400651) ≠ 0 := by decide
theorem hpExp400651 : ¬ 400651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400679 : Nat.Prime 400679 := by norm_num
theorem hc1400679 : (K28Cubic.c1 : ZMod 400679) ≠ 0 := by decide
theorem hpExp400679 : ¬ 400679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400681 : Nat.Prime 400681 := by norm_num
theorem hc1400681 : (K28Cubic.c1 : ZMod 400681) ≠ 0 := by decide
theorem hpExp400681 : ¬ 400681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400703 : Nat.Prime 400703 := by norm_num
theorem hc1400703 : (K28Cubic.c1 : ZMod 400703) ≠ 0 := by decide
theorem hpExp400703 : ¬ 400703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400711 : Nat.Prime 400711 := by norm_num
theorem hc1400711 : (K28Cubic.c1 : ZMod 400711) ≠ 0 := by decide
theorem hpExp400711 : ¬ 400711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400721 : Nat.Prime 400721 := by norm_num
theorem hc1400721 : (K28Cubic.c1 : ZMod 400721) ≠ 0 := by decide
theorem hpExp400721 : ¬ 400721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400723 : Nat.Prime 400723 := by norm_num
theorem hc1400723 : (K28Cubic.c1 : ZMod 400723) ≠ 0 := by decide
theorem hpExp400723 : ¬ 400723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400739 : Nat.Prime 400739 := by norm_num
theorem hc1400739 : (K28Cubic.c1 : ZMod 400739) ≠ 0 := by decide
theorem hpExp400739 : ¬ 400739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400753 : Nat.Prime 400753 := by norm_num
theorem hc1400753 : (K28Cubic.c1 : ZMod 400753) ≠ 0 := by decide
theorem hpExp400753 : ¬ 400753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400759 : Nat.Prime 400759 := by norm_num
theorem hc1400759 : (K28Cubic.c1 : ZMod 400759) ≠ 0 := by decide
theorem hpExp400759 : ¬ 400759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400849 : Nat.Prime 400849 := by norm_num
theorem hc1400849 : (K28Cubic.c1 : ZMod 400849) ≠ 0 := by decide
theorem hpExp400849 : ¬ 400849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400927 : Nat.Prime 400927 := by norm_num
theorem hc1400927 : (K28Cubic.c1 : ZMod 400927) ≠ 0 := by decide
theorem hpExp400927 : ¬ 400927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400949 : Nat.Prime 400949 := by norm_num
theorem hc1400949 : (K28Cubic.c1 : ZMod 400949) ≠ 0 := by decide
theorem hpExp400949 : ¬ 400949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400963 : Nat.Prime 400963 := by norm_num
theorem hc1400963 : (K28Cubic.c1 : ZMod 400963) ≠ 0 := by decide
theorem hpExp400963 : ¬ 400963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp400997 : Nat.Prime 400997 := by norm_num
theorem hc1400997 : (K28Cubic.c1 : ZMod 400997) ≠ 0 := by decide
theorem hpExp400997 : ¬ 400997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 400997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401017 : Nat.Prime 401017 := by norm_num
theorem hc1401017 : (K28Cubic.c1 : ZMod 401017) ≠ 0 := by decide
theorem hpExp401017 : ¬ 401017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401039 : Nat.Prime 401039 := by norm_num
theorem hc1401039 : (K28Cubic.c1 : ZMod 401039) ≠ 0 := by decide
theorem hpExp401039 : ¬ 401039 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401039 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401057 : Nat.Prime 401057 := by norm_num
theorem hc1401057 : (K28Cubic.c1 : ZMod 401057) ≠ 0 := by decide
theorem hpExp401057 : ¬ 401057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401077 : Nat.Prime 401077 := by norm_num
theorem hc1401077 : (K28Cubic.c1 : ZMod 401077) ≠ 0 := by decide
theorem hpExp401077 : ¬ 401077 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401077 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401101 : Nat.Prime 401101 := by norm_num
theorem hc1401101 : (K28Cubic.c1 : ZMod 401101) ≠ 0 := by decide
theorem hpExp401101 : ¬ 401101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401113 : Nat.Prime 401113 := by norm_num
theorem hc1401113 : (K28Cubic.c1 : ZMod 401113) ≠ 0 := by decide
theorem hpExp401113 : ¬ 401113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401161 : Nat.Prime 401161 := by norm_num
theorem hc1401161 : (K28Cubic.c1 : ZMod 401161) ≠ 0 := by decide
theorem hpExp401161 : ¬ 401161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401173 : Nat.Prime 401173 := by norm_num
theorem hc1401173 : (K28Cubic.c1 : ZMod 401173) ≠ 0 := by decide
theorem hpExp401173 : ¬ 401173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401179 : Nat.Prime 401179 := by norm_num
theorem hc1401179 : (K28Cubic.c1 : ZMod 401179) ≠ 0 := by decide
theorem hpExp401179 : ¬ 401179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401201 : Nat.Prime 401201 := by norm_num
theorem hc1401201 : (K28Cubic.c1 : ZMod 401201) ≠ 0 := by decide
theorem hpExp401201 : ¬ 401201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401209 : Nat.Prime 401209 := by norm_num
theorem hc1401209 : (K28Cubic.c1 : ZMod 401209) ≠ 0 := by decide
theorem hpExp401209 : ¬ 401209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401243 : Nat.Prime 401243 := by norm_num
theorem hc1401243 : (K28Cubic.c1 : ZMod 401243) ≠ 0 := by decide
theorem hpExp401243 : ¬ 401243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401279 : Nat.Prime 401279 := by norm_num
theorem hc1401279 : (K28Cubic.c1 : ZMod 401279) ≠ 0 := by decide
theorem hpExp401279 : ¬ 401279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401287 : Nat.Prime 401287 := by norm_num
theorem hc1401287 : (K28Cubic.c1 : ZMod 401287) ≠ 0 := by decide
theorem hpExp401287 : ¬ 401287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401329 : Nat.Prime 401329 := by norm_num
theorem hc1401329 : (K28Cubic.c1 : ZMod 401329) ≠ 0 := by decide
theorem hpExp401329 : ¬ 401329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401341 : Nat.Prime 401341 := by norm_num
theorem hc1401341 : (K28Cubic.c1 : ZMod 401341) ≠ 0 := by decide
theorem hpExp401341 : ¬ 401341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401347 : Nat.Prime 401347 := by norm_num
theorem hc1401347 : (K28Cubic.c1 : ZMod 401347) ≠ 0 := by decide
theorem hpExp401347 : ¬ 401347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401381 : Nat.Prime 401381 := by norm_num
theorem hc1401381 : (K28Cubic.c1 : ZMod 401381) ≠ 0 := by decide
theorem hpExp401381 : ¬ 401381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401393 : Nat.Prime 401393 := by norm_num
theorem hc1401393 : (K28Cubic.c1 : ZMod 401393) ≠ 0 := by decide
theorem hpExp401393 : ¬ 401393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401407 : Nat.Prime 401407 := by norm_num
theorem hc1401407 : (K28Cubic.c1 : ZMod 401407) ≠ 0 := by decide
theorem hpExp401407 : ¬ 401407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401411 : Nat.Prime 401411 := by norm_num
theorem hc1401411 : (K28Cubic.c1 : ZMod 401411) ≠ 0 := by decide
theorem hpExp401411 : ¬ 401411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401417 : Nat.Prime 401417 := by norm_num
theorem hc1401417 : (K28Cubic.c1 : ZMod 401417) ≠ 0 := by decide
theorem hpExp401417 : ¬ 401417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401519 : Nat.Prime 401519 := by norm_num
theorem hc1401519 : (K28Cubic.c1 : ZMod 401519) ≠ 0 := by decide
theorem hpExp401519 : ¬ 401519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401537 : Nat.Prime 401537 := by norm_num
theorem hc1401537 : (K28Cubic.c1 : ZMod 401537) ≠ 0 := by decide
theorem hpExp401537 : ¬ 401537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401551 : Nat.Prime 401551 := by norm_num
theorem hc1401551 : (K28Cubic.c1 : ZMod 401551) ≠ 0 := by decide
theorem hpExp401551 : ¬ 401551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401567 : Nat.Prime 401567 := by norm_num
theorem hc1401567 : (K28Cubic.c1 : ZMod 401567) ≠ 0 := by decide
theorem hpExp401567 : ¬ 401567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401587 : Nat.Prime 401587 := by norm_num
theorem hc1401587 : (K28Cubic.c1 : ZMod 401587) ≠ 0 := by decide
theorem hpExp401587 : ¬ 401587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401627 : Nat.Prime 401627 := by norm_num
theorem hc1401627 : (K28Cubic.c1 : ZMod 401627) ≠ 0 := by decide
theorem hpExp401627 : ¬ 401627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401629 : Nat.Prime 401629 := by norm_num
theorem hc1401629 : (K28Cubic.c1 : ZMod 401629) ≠ 0 := by decide
theorem hpExp401629 : ¬ 401629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401669 : Nat.Prime 401669 := by norm_num
theorem hc1401669 : (K28Cubic.c1 : ZMod 401669) ≠ 0 := by decide
theorem hpExp401669 : ¬ 401669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401671 : Nat.Prime 401671 := by norm_num
theorem hc1401671 : (K28Cubic.c1 : ZMod 401671) ≠ 0 := by decide
theorem hpExp401671 : ¬ 401671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401707 : Nat.Prime 401707 := by norm_num
theorem hc1401707 : (K28Cubic.c1 : ZMod 401707) ≠ 0 := by decide
theorem hpExp401707 : ¬ 401707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401711 : Nat.Prime 401711 := by norm_num
theorem hc1401711 : (K28Cubic.c1 : ZMod 401711) ≠ 0 := by decide
theorem hpExp401711 : ¬ 401711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401743 : Nat.Prime 401743 := by norm_num
theorem hc1401743 : (K28Cubic.c1 : ZMod 401743) ≠ 0 := by decide
theorem hpExp401743 : ¬ 401743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401887 : Nat.Prime 401887 := by norm_num
theorem hc1401887 : (K28Cubic.c1 : ZMod 401887) ≠ 0 := by decide
theorem hpExp401887 : ¬ 401887 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401887 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401903 : Nat.Prime 401903 := by norm_num
theorem hc1401903 : (K28Cubic.c1 : ZMod 401903) ≠ 0 := by decide
theorem hpExp401903 : ¬ 401903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401939 : Nat.Prime 401939 := by norm_num
theorem hc1401939 : (K28Cubic.c1 : ZMod 401939) ≠ 0 := by decide
theorem hpExp401939 : ¬ 401939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401957 : Nat.Prime 401957 := by norm_num
theorem hc1401957 : (K28Cubic.c1 : ZMod 401957) ≠ 0 := by decide
theorem hpExp401957 : ¬ 401957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401959 : Nat.Prime 401959 := by norm_num
theorem hc1401959 : (K28Cubic.c1 : ZMod 401959) ≠ 0 := by decide
theorem hpExp401959 : ¬ 401959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401981 : Nat.Prime 401981 := by norm_num
theorem hc1401981 : (K28Cubic.c1 : ZMod 401981) ≠ 0 := by decide
theorem hpExp401981 : ¬ 401981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp401987 : Nat.Prime 401987 := by norm_num
theorem hc1401987 : (K28Cubic.c1 : ZMod 401987) ≠ 0 := by decide
theorem hpExp401987 : ¬ 401987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 401987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402037 : Nat.Prime 402037 := by norm_num
theorem hc1402037 : (K28Cubic.c1 : ZMod 402037) ≠ 0 := by decide
theorem hpExp402037 : ¬ 402037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402043 : Nat.Prime 402043 := by norm_num
theorem hc1402043 : (K28Cubic.c1 : ZMod 402043) ≠ 0 := by decide
theorem hpExp402043 : ¬ 402043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402049 : Nat.Prime 402049 := by norm_num
theorem hc1402049 : (K28Cubic.c1 : ZMod 402049) ≠ 0 := by decide
theorem hpExp402049 : ¬ 402049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402053 : Nat.Prime 402053 := by norm_num
theorem hc1402053 : (K28Cubic.c1 : ZMod 402053) ≠ 0 := by decide
theorem hpExp402053 : ¬ 402053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402071 : Nat.Prime 402071 := by norm_num
theorem hc1402071 : (K28Cubic.c1 : ZMod 402071) ≠ 0 := by decide
theorem hpExp402071 : ¬ 402071 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402071 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402089 : Nat.Prime 402089 := by norm_num
theorem hc1402089 : (K28Cubic.c1 : ZMod 402089) ≠ 0 := by decide
theorem hpExp402089 : ¬ 402089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402091 : Nat.Prime 402091 := by norm_num
theorem hc1402091 : (K28Cubic.c1 : ZMod 402091) ≠ 0 := by decide
theorem hpExp402091 : ¬ 402091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402131 : Nat.Prime 402131 := by norm_num
theorem hc1402131 : (K28Cubic.c1 : ZMod 402131) ≠ 0 := by decide
theorem hpExp402131 : ¬ 402131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402137 : Nat.Prime 402137 := by norm_num
theorem hc1402137 : (K28Cubic.c1 : ZMod 402137) ≠ 0 := by decide
theorem hpExp402137 : ¬ 402137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402139 : Nat.Prime 402139 := by norm_num
theorem hc1402139 : (K28Cubic.c1 : ZMod 402139) ≠ 0 := by decide
theorem hpExp402139 : ¬ 402139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402221 : Nat.Prime 402221 := by norm_num
theorem hc1402221 : (K28Cubic.c1 : ZMod 402221) ≠ 0 := by decide
theorem hpExp402221 : ¬ 402221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402223 : Nat.Prime 402223 := by norm_num
theorem hc1402223 : (K28Cubic.c1 : ZMod 402223) ≠ 0 := by decide
theorem hpExp402223 : ¬ 402223 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402223 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402239 : Nat.Prime 402239 := by norm_num
theorem hc1402239 : (K28Cubic.c1 : ZMod 402239) ≠ 0 := by decide
theorem hpExp402239 : ¬ 402239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402263 : Nat.Prime 402263 := by norm_num
theorem hc1402263 : (K28Cubic.c1 : ZMod 402263) ≠ 0 := by decide
theorem hpExp402263 : ¬ 402263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402299 : Nat.Prime 402299 := by norm_num
theorem hc1402299 : (K28Cubic.c1 : ZMod 402299) ≠ 0 := by decide
theorem hpExp402299 : ¬ 402299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402313 : Nat.Prime 402313 := by norm_num
theorem hc1402313 : (K28Cubic.c1 : ZMod 402313) ≠ 0 := by decide
theorem hpExp402313 : ¬ 402313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402331 : Nat.Prime 402331 := by norm_num
theorem hc1402331 : (K28Cubic.c1 : ZMod 402331) ≠ 0 := by decide
theorem hpExp402331 : ¬ 402331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402361 : Nat.Prime 402361 := by norm_num
theorem hc1402361 : (K28Cubic.c1 : ZMod 402361) ≠ 0 := by decide
theorem hpExp402361 : ¬ 402361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402371 : Nat.Prime 402371 := by norm_num
theorem hc1402371 : (K28Cubic.c1 : ZMod 402371) ≠ 0 := by decide
theorem hpExp402371 : ¬ 402371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402383 : Nat.Prime 402383 := by norm_num
theorem hc1402383 : (K28Cubic.c1 : ZMod 402383) ≠ 0 := by decide
theorem hpExp402383 : ¬ 402383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402419 : Nat.Prime 402419 := by norm_num
theorem hc1402419 : (K28Cubic.c1 : ZMod 402419) ≠ 0 := by decide
theorem hpExp402419 : ¬ 402419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402443 : Nat.Prime 402443 := by norm_num
theorem hc1402443 : (K28Cubic.c1 : ZMod 402443) ≠ 0 := by decide
theorem hpExp402443 : ¬ 402443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402487 : Nat.Prime 402487 := by norm_num
theorem hc1402487 : (K28Cubic.c1 : ZMod 402487) ≠ 0 := by decide
theorem hpExp402487 : ¬ 402487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402503 : Nat.Prime 402503 := by norm_num
theorem hc1402503 : (K28Cubic.c1 : ZMod 402503) ≠ 0 := by decide
theorem hpExp402503 : ¬ 402503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402517 : Nat.Prime 402517 := by norm_num
theorem hc1402517 : (K28Cubic.c1 : ZMod 402517) ≠ 0 := by decide
theorem hpExp402517 : ¬ 402517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402527 : Nat.Prime 402527 := by norm_num
theorem hc1402527 : (K28Cubic.c1 : ZMod 402527) ≠ 0 := by decide
theorem hpExp402527 : ¬ 402527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402529 : Nat.Prime 402529 := by norm_num
theorem hc1402529 : (K28Cubic.c1 : ZMod 402529) ≠ 0 := by decide
theorem hpExp402529 : ¬ 402529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402541 : Nat.Prime 402541 := by norm_num
theorem hc1402541 : (K28Cubic.c1 : ZMod 402541) ≠ 0 := by decide
theorem hpExp402541 : ¬ 402541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402551 : Nat.Prime 402551 := by norm_num
theorem hc1402551 : (K28Cubic.c1 : ZMod 402551) ≠ 0 := by decide
theorem hpExp402551 : ¬ 402551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402581 : Nat.Prime 402581 := by norm_num
theorem hc1402581 : (K28Cubic.c1 : ZMod 402581) ≠ 0 := by decide
theorem hpExp402581 : ¬ 402581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402631 : Nat.Prime 402631 := by norm_num
theorem hc1402631 : (K28Cubic.c1 : ZMod 402631) ≠ 0 := by decide
theorem hpExp402631 : ¬ 402631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402697 : Nat.Prime 402697 := by norm_num
theorem hc1402697 : (K28Cubic.c1 : ZMod 402697) ≠ 0 := by decide
theorem hpExp402697 : ¬ 402697 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402697 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402757 : Nat.Prime 402757 := by norm_num
theorem hc1402757 : (K28Cubic.c1 : ZMod 402757) ≠ 0 := by decide
theorem hpExp402757 : ¬ 402757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402761 : Nat.Prime 402761 := by norm_num
theorem hc1402761 : (K28Cubic.c1 : ZMod 402761) ≠ 0 := by decide
theorem hpExp402761 : ¬ 402761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402763 : Nat.Prime 402763 := by norm_num
theorem hc1402763 : (K28Cubic.c1 : ZMod 402763) ≠ 0 := by decide
theorem hpExp402763 : ¬ 402763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402797 : Nat.Prime 402797 := by norm_num
theorem hc1402797 : (K28Cubic.c1 : ZMod 402797) ≠ 0 := by decide
theorem hpExp402797 : ¬ 402797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402817 : Nat.Prime 402817 := by norm_num
theorem hc1402817 : (K28Cubic.c1 : ZMod 402817) ≠ 0 := by decide
theorem hpExp402817 : ¬ 402817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402823 : Nat.Prime 402823 := by norm_num
theorem hc1402823 : (K28Cubic.c1 : ZMod 402823) ≠ 0 := by decide
theorem hpExp402823 : ¬ 402823 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402823 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402859 : Nat.Prime 402859 := by norm_num
theorem hc1402859 : (K28Cubic.c1 : ZMod 402859) ≠ 0 := by decide
theorem hpExp402859 : ¬ 402859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402869 : Nat.Prime 402869 := by norm_num
theorem hc1402869 : (K28Cubic.c1 : ZMod 402869) ≠ 0 := by decide
theorem hpExp402869 : ¬ 402869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402881 : Nat.Prime 402881 := by norm_num
theorem hc1402881 : (K28Cubic.c1 : ZMod 402881) ≠ 0 := by decide
theorem hpExp402881 : ¬ 402881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402923 : Nat.Prime 402923 := by norm_num
theorem hc1402923 : (K28Cubic.c1 : ZMod 402923) ≠ 0 := by decide
theorem hpExp402923 : ¬ 402923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402943 : Nat.Prime 402943 := by norm_num
theorem hc1402943 : (K28Cubic.c1 : ZMod 402943) ≠ 0 := by decide
theorem hpExp402943 : ¬ 402943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402947 : Nat.Prime 402947 := by norm_num
theorem hc1402947 : (K28Cubic.c1 : ZMod 402947) ≠ 0 := by decide
theorem hpExp402947 : ¬ 402947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402949 : Nat.Prime 402949 := by norm_num
theorem hc1402949 : (K28Cubic.c1 : ZMod 402949) ≠ 0 := by decide
theorem hpExp402949 : ¬ 402949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp402991 : Nat.Prime 402991 := by norm_num
theorem hc1402991 : (K28Cubic.c1 : ZMod 402991) ≠ 0 := by decide
theorem hpExp402991 : ¬ 402991 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 402991 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403049 : Nat.Prime 403049 := by norm_num
theorem hc1403049 : (K28Cubic.c1 : ZMod 403049) ≠ 0 := by decide
theorem hpExp403049 : ¬ 403049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403057 : Nat.Prime 403057 := by norm_num
theorem hc1403057 : (K28Cubic.c1 : ZMod 403057) ≠ 0 := by decide
theorem hpExp403057 : ¬ 403057 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403057 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403063 : Nat.Prime 403063 := by norm_num
theorem hc1403063 : (K28Cubic.c1 : ZMod 403063) ≠ 0 := by decide
theorem hpExp403063 : ¬ 403063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403079 : Nat.Prime 403079 := by norm_num
theorem hc1403079 : (K28Cubic.c1 : ZMod 403079) ≠ 0 := by decide
theorem hpExp403079 : ¬ 403079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403103 : Nat.Prime 403103 := by norm_num
theorem hc1403103 : (K28Cubic.c1 : ZMod 403103) ≠ 0 := by decide
theorem hpExp403103 : ¬ 403103 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403103 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403133 : Nat.Prime 403133 := by norm_num
theorem hc1403133 : (K28Cubic.c1 : ZMod 403133) ≠ 0 := by decide
theorem hpExp403133 : ¬ 403133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403163 : Nat.Prime 403163 := by norm_num
theorem hc1403163 : (K28Cubic.c1 : ZMod 403163) ≠ 0 := by decide
theorem hpExp403163 : ¬ 403163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403219 : Nat.Prime 403219 := by norm_num
theorem hc1403219 : (K28Cubic.c1 : ZMod 403219) ≠ 0 := by decide
theorem hpExp403219 : ¬ 403219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403241 : Nat.Prime 403241 := by norm_num
theorem hc1403241 : (K28Cubic.c1 : ZMod 403241) ≠ 0 := by decide
theorem hpExp403241 : ¬ 403241 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403241 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403243 : Nat.Prime 403243 := by norm_num
theorem hc1403243 : (K28Cubic.c1 : ZMod 403243) ≠ 0 := by decide
theorem hpExp403243 : ¬ 403243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403253 : Nat.Prime 403253 := by norm_num
theorem hc1403253 : (K28Cubic.c1 : ZMod 403253) ≠ 0 := by decide
theorem hpExp403253 : ¬ 403253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403267 : Nat.Prime 403267 := by norm_num
theorem hc1403267 : (K28Cubic.c1 : ZMod 403267) ≠ 0 := by decide
theorem hpExp403267 : ¬ 403267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403289 : Nat.Prime 403289 := by norm_num
theorem hc1403289 : (K28Cubic.c1 : ZMod 403289) ≠ 0 := by decide
theorem hpExp403289 : ¬ 403289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403309 : Nat.Prime 403309 := by norm_num
theorem hc1403309 : (K28Cubic.c1 : ZMod 403309) ≠ 0 := by decide
theorem hpExp403309 : ¬ 403309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403339 : Nat.Prime 403339 := by norm_num
theorem hc1403339 : (K28Cubic.c1 : ZMod 403339) ≠ 0 := by decide
theorem hpExp403339 : ¬ 403339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403363 : Nat.Prime 403363 := by norm_num
theorem hc1403363 : (K28Cubic.c1 : ZMod 403363) ≠ 0 := by decide
theorem hpExp403363 : ¬ 403363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403369 : Nat.Prime 403369 := by norm_num
theorem hc1403369 : (K28Cubic.c1 : ZMod 403369) ≠ 0 := by decide
theorem hpExp403369 : ¬ 403369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403387 : Nat.Prime 403387 := by norm_num
theorem hc1403387 : (K28Cubic.c1 : ZMod 403387) ≠ 0 := by decide
theorem hpExp403387 : ¬ 403387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403391 : Nat.Prime 403391 := by norm_num
theorem hc1403391 : (K28Cubic.c1 : ZMod 403391) ≠ 0 := by decide
theorem hpExp403391 : ¬ 403391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403439 : Nat.Prime 403439 := by norm_num
theorem hc1403439 : (K28Cubic.c1 : ZMod 403439) ≠ 0 := by decide
theorem hpExp403439 : ¬ 403439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403483 : Nat.Prime 403483 := by norm_num
theorem hc1403483 : (K28Cubic.c1 : ZMod 403483) ≠ 0 := by decide
theorem hpExp403483 : ¬ 403483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403549 : Nat.Prime 403549 := by norm_num
theorem hc1403549 : (K28Cubic.c1 : ZMod 403549) ≠ 0 := by decide
theorem hpExp403549 : ¬ 403549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403553 : Nat.Prime 403553 := by norm_num
theorem hc1403553 : (K28Cubic.c1 : ZMod 403553) ≠ 0 := by decide
theorem hpExp403553 : ¬ 403553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403591 : Nat.Prime 403591 := by norm_num
theorem hc1403591 : (K28Cubic.c1 : ZMod 403591) ≠ 0 := by decide
theorem hpExp403591 : ¬ 403591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403607 : Nat.Prime 403607 := by norm_num
theorem hc1403607 : (K28Cubic.c1 : ZMod 403607) ≠ 0 := by decide
theorem hpExp403607 : ¬ 403607 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403607 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403661 : Nat.Prime 403661 := by norm_num
theorem hc1403661 : (K28Cubic.c1 : ZMod 403661) ≠ 0 := by decide
theorem hpExp403661 : ¬ 403661 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403661 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403679 : Nat.Prime 403679 := by norm_num
theorem hc1403679 : (K28Cubic.c1 : ZMod 403679) ≠ 0 := by decide
theorem hpExp403679 : ¬ 403679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403681 : Nat.Prime 403681 := by norm_num
theorem hc1403681 : (K28Cubic.c1 : ZMod 403681) ≠ 0 := by decide
theorem hpExp403681 : ¬ 403681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403687 : Nat.Prime 403687 := by norm_num
theorem hc1403687 : (K28Cubic.c1 : ZMod 403687) ≠ 0 := by decide
theorem hpExp403687 : ¬ 403687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403703 : Nat.Prime 403703 := by norm_num
theorem hc1403703 : (K28Cubic.c1 : ZMod 403703) ≠ 0 := by decide
theorem hpExp403703 : ¬ 403703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403729 : Nat.Prime 403729 := by norm_num
theorem hc1403729 : (K28Cubic.c1 : ZMod 403729) ≠ 0 := by decide
theorem hpExp403729 : ¬ 403729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403757 : Nat.Prime 403757 := by norm_num
theorem hc1403757 : (K28Cubic.c1 : ZMod 403757) ≠ 0 := by decide
theorem hpExp403757 : ¬ 403757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403817 : Nat.Prime 403817 := by norm_num
theorem hc1403817 : (K28Cubic.c1 : ZMod 403817) ≠ 0 := by decide
theorem hpExp403817 : ¬ 403817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403829 : Nat.Prime 403829 := by norm_num
theorem hc1403829 : (K28Cubic.c1 : ZMod 403829) ≠ 0 := by decide
theorem hpExp403829 : ¬ 403829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403831 : Nat.Prime 403831 := by norm_num
theorem hc1403831 : (K28Cubic.c1 : ZMod 403831) ≠ 0 := by decide
theorem hpExp403831 : ¬ 403831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403861 : Nat.Prime 403861 := by norm_num
theorem hc1403861 : (K28Cubic.c1 : ZMod 403861) ≠ 0 := by decide
theorem hpExp403861 : ¬ 403861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403867 : Nat.Prime 403867 := by norm_num
theorem hc1403867 : (K28Cubic.c1 : ZMod 403867) ≠ 0 := by decide
theorem hpExp403867 : ¬ 403867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403877 : Nat.Prime 403877 := by norm_num
theorem hc1403877 : (K28Cubic.c1 : ZMod 403877) ≠ 0 := by decide
theorem hpExp403877 : ¬ 403877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403889 : Nat.Prime 403889 := by norm_num
theorem hc1403889 : (K28Cubic.c1 : ZMod 403889) ≠ 0 := by decide
theorem hpExp403889 : ¬ 403889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403933 : Nat.Prime 403933 := by norm_num
theorem hc1403933 : (K28Cubic.c1 : ZMod 403933) ≠ 0 := by decide
theorem hpExp403933 : ¬ 403933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403951 : Nat.Prime 403951 := by norm_num
theorem hc1403951 : (K28Cubic.c1 : ZMod 403951) ≠ 0 := by decide
theorem hpExp403951 : ¬ 403951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403979 : Nat.Prime 403979 := by norm_num
theorem hc1403979 : (K28Cubic.c1 : ZMod 403979) ≠ 0 := by decide
theorem hpExp403979 : ¬ 403979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp403981 : Nat.Prime 403981 := by norm_num
theorem hc1403981 : (K28Cubic.c1 : ZMod 403981) ≠ 0 := by decide
theorem hpExp403981 : ¬ 403981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 403981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404009 : Nat.Prime 404009 := by norm_num
theorem hc1404009 : (K28Cubic.c1 : ZMod 404009) ≠ 0 := by decide
theorem hpExp404009 : ¬ 404009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404011 : Nat.Prime 404011 := by norm_num
theorem hc1404011 : (K28Cubic.c1 : ZMod 404011) ≠ 0 := by decide
theorem hpExp404011 : ¬ 404011 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404011 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404021 : Nat.Prime 404021 := by norm_num
theorem hc1404021 : (K28Cubic.c1 : ZMod 404021) ≠ 0 := by decide
theorem hpExp404021 : ¬ 404021 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404021 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404029 : Nat.Prime 404029 := by norm_num
theorem hc1404029 : (K28Cubic.c1 : ZMod 404029) ≠ 0 := by decide
theorem hpExp404029 : ¬ 404029 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404029 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404081 : Nat.Prime 404081 := by norm_num
theorem hc1404081 : (K28Cubic.c1 : ZMod 404081) ≠ 0 := by decide
theorem hpExp404081 : ¬ 404081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404099 : Nat.Prime 404099 := by norm_num
theorem hc1404099 : (K28Cubic.c1 : ZMod 404099) ≠ 0 := by decide
theorem hpExp404099 : ¬ 404099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404113 : Nat.Prime 404113 := by norm_num
theorem hc1404113 : (K28Cubic.c1 : ZMod 404113) ≠ 0 := by decide
theorem hpExp404113 : ¬ 404113 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404113 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404123 : Nat.Prime 404123 := by norm_num
theorem hc1404123 : (K28Cubic.c1 : ZMod 404123) ≠ 0 := by decide
theorem hpExp404123 : ¬ 404123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404177 : Nat.Prime 404177 := by norm_num
theorem hc1404177 : (K28Cubic.c1 : ZMod 404177) ≠ 0 := by decide
theorem hpExp404177 : ¬ 404177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404189 : Nat.Prime 404189 := by norm_num
theorem hc1404189 : (K28Cubic.c1 : ZMod 404189) ≠ 0 := by decide
theorem hpExp404189 : ¬ 404189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404213 : Nat.Prime 404213 := by norm_num
theorem hc1404213 : (K28Cubic.c1 : ZMod 404213) ≠ 0 := by decide
theorem hpExp404213 : ¬ 404213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404221 : Nat.Prime 404221 := by norm_num
theorem hc1404221 : (K28Cubic.c1 : ZMod 404221) ≠ 0 := by decide
theorem hpExp404221 : ¬ 404221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404249 : Nat.Prime 404249 := by norm_num
theorem hc1404249 : (K28Cubic.c1 : ZMod 404249) ≠ 0 := by decide
theorem hpExp404249 : ¬ 404249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404267 : Nat.Prime 404267 := by norm_num
theorem hc1404267 : (K28Cubic.c1 : ZMod 404267) ≠ 0 := by decide
theorem hpExp404267 : ¬ 404267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404273 : Nat.Prime 404273 := by norm_num
theorem hc1404273 : (K28Cubic.c1 : ZMod 404273) ≠ 0 := by decide
theorem hpExp404273 : ¬ 404273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404291 : Nat.Prime 404291 := by norm_num
theorem hc1404291 : (K28Cubic.c1 : ZMod 404291) ≠ 0 := by decide
theorem hpExp404291 : ¬ 404291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404309 : Nat.Prime 404309 := by norm_num
theorem hc1404309 : (K28Cubic.c1 : ZMod 404309) ≠ 0 := by decide
theorem hpExp404309 : ¬ 404309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404323 : Nat.Prime 404323 := by norm_num
theorem hc1404323 : (K28Cubic.c1 : ZMod 404323) ≠ 0 := by decide
theorem hpExp404323 : ¬ 404323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404357 : Nat.Prime 404357 := by norm_num
theorem hc1404357 : (K28Cubic.c1 : ZMod 404357) ≠ 0 := by decide
theorem hpExp404357 : ¬ 404357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404381 : Nat.Prime 404381 := by norm_num
theorem hc1404381 : (K28Cubic.c1 : ZMod 404381) ≠ 0 := by decide
theorem hpExp404381 : ¬ 404381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404389 : Nat.Prime 404389 := by norm_num
theorem hc1404389 : (K28Cubic.c1 : ZMod 404389) ≠ 0 := by decide
theorem hpExp404389 : ¬ 404389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404449 : Nat.Prime 404449 := by norm_num
theorem hc1404449 : (K28Cubic.c1 : ZMod 404449) ≠ 0 := by decide
theorem hpExp404449 : ¬ 404449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404461 : Nat.Prime 404461 := by norm_num
theorem hc1404461 : (K28Cubic.c1 : ZMod 404461) ≠ 0 := by decide
theorem hpExp404461 : ¬ 404461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp404489 : Nat.Prime 404489 := by norm_num
theorem hc1404489 : (K28Cubic.c1 : ZMod 404489) ≠ 0 := by decide
theorem hpExp404489 : ¬ 404489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 404489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block33792

/-- Raw-root certificates 33792 through 34047; original columns are stored explicitly. -/
def cert33792 : Fin 256 → RootCert := ![
  { original := ⟨33809, by norm_num⟩, p := 400559, hp := Block33792.hp400559, r := 83541, t := 120035, hrt := by decide, hc1 := Block33792.hc1400559, hpExp := Block33792.hpExp400559, ht := by decide },
  { original := ⟨33810, by norm_num⟩, p := 400559, hp := Block33792.hp400559, r := 348724, t := 302416, hrt := by decide, hc1 := Block33792.hc1400559, hpExp := Block33792.hpExp400559, ht := by decide },
  { original := ⟨33811, by norm_num⟩, p := 400597, hp := Block33792.hp400597, r := 271845, t := 78768, hrt := by decide, hc1 := Block33792.hc1400597, hpExp := Block33792.hpExp400597, ht := by decide },
  { original := ⟨33812, by norm_num⟩, p := 400607, hp := Block33792.hp400607, r := 335285, t := 250649, hrt := by decide, hc1 := Block33792.hc1400607, hpExp := Block33792.hpExp400607, ht := by decide },
  { original := ⟨33813, by norm_num⟩, p := 400619, hp := Block33792.hp400619, r := 63901, t := 372005, hrt := by decide, hc1 := Block33792.hc1400619, hpExp := Block33792.hpExp400619, ht := by decide },
  { original := ⟨33814, by norm_num⟩, p := 400651, hp := Block33792.hp400651, r := 333791, t := 30352, hrt := by decide, hc1 := Block33792.hc1400651, hpExp := Block33792.hpExp400651, ht := by decide },
  { original := ⟨33815, by norm_num⟩, p := 400679, hp := Block33792.hp400679, r := 20105, t := 229655, hrt := by decide, hc1 := Block33792.hc1400679, hpExp := Block33792.hpExp400679, ht := by decide },
  { original := ⟨33816, by norm_num⟩, p := 400681, hp := Block33792.hp400681, r := 3577, t := 232936, hrt := by decide, hc1 := Block33792.hc1400681, hpExp := Block33792.hpExp400681, ht := by decide },
  { original := ⟨33817, by norm_num⟩, p := 400681, hp := Block33792.hp400681, r := 96472, t := 280653, hrt := by decide, hc1 := Block33792.hc1400681, hpExp := Block33792.hpExp400681, ht := by decide },
  { original := ⟨33818, by norm_num⟩, p := 400681, hp := Block33792.hp400681, r := 292725, t := 287773, hrt := by decide, hc1 := Block33792.hc1400681, hpExp := Block33792.hpExp400681, ht := by decide },
  { original := ⟨33819, by norm_num⟩, p := 400703, hp := Block33792.hp400703, r := 177794, t := 340356, hrt := by decide, hc1 := Block33792.hc1400703, hpExp := Block33792.hpExp400703, ht := by decide },
  { original := ⟨33820, by norm_num⟩, p := 400703, hp := Block33792.hp400703, r := 206729, t := 303335, hrt := by decide, hc1 := Block33792.hc1400703, hpExp := Block33792.hpExp400703, ht := by decide },
  { original := ⟨33821, by norm_num⟩, p := 400703, hp := Block33792.hp400703, r := 278937, t := 157715, hrt := by decide, hc1 := Block33792.hc1400703, hpExp := Block33792.hpExp400703, ht := by decide },
  { original := ⟨33822, by norm_num⟩, p := 400711, hp := Block33792.hp400711, r := 280290, t := 18719, hrt := by decide, hc1 := Block33792.hc1400711, hpExp := Block33792.hpExp400711, ht := by decide },
  { original := ⟨33823, by norm_num⟩, p := 400721, hp := Block33792.hp400721, r := 269553, t := 364386, hrt := by decide, hc1 := Block33792.hc1400721, hpExp := Block33792.hpExp400721, ht := by decide },
  { original := ⟨33824, by norm_num⟩, p := 400723, hp := Block33792.hp400723, r := 357706, t := 251436, hrt := by decide, hc1 := Block33792.hc1400723, hpExp := Block33792.hpExp400723, ht := by decide },
  { original := ⟨33825, by norm_num⟩, p := 400739, hp := Block33792.hp400739, r := 152143, t := 22405, hrt := by decide, hc1 := Block33792.hc1400739, hpExp := Block33792.hpExp400739, ht := by decide },
  { original := ⟨33826, by norm_num⟩, p := 400753, hp := Block33792.hp400753, r := 388862, t := 371198, hrt := by decide, hc1 := Block33792.hc1400753, hpExp := Block33792.hpExp400753, ht := by decide },
  { original := ⟨33827, by norm_num⟩, p := 400759, hp := Block33792.hp400759, r := 325635, t := 20857, hrt := by decide, hc1 := Block33792.hc1400759, hpExp := Block33792.hpExp400759, ht := by decide },
  { original := ⟨33828, by norm_num⟩, p := 400849, hp := Block33792.hp400849, r := 390215, t := 75378, hrt := by decide, hc1 := Block33792.hc1400849, hpExp := Block33792.hpExp400849, ht := by decide },
  { original := ⟨33829, by norm_num⟩, p := 400927, hp := Block33792.hp400927, r := 142287, t := 377651, hrt := by decide, hc1 := Block33792.hc1400927, hpExp := Block33792.hpExp400927, ht := by decide },
  { original := ⟨33830, by norm_num⟩, p := 400927, hp := Block33792.hp400927, r := 170427, t := 381461, hrt := by decide, hc1 := Block33792.hc1400927, hpExp := Block33792.hpExp400927, ht := by decide },
  { original := ⟨33831, by norm_num⟩, p := 400927, hp := Block33792.hp400927, r := 279468, t := 42742, hrt := by decide, hc1 := Block33792.hc1400927, hpExp := Block33792.hpExp400927, ht := by decide },
  { original := ⟨33832, by norm_num⟩, p := 400949, hp := Block33792.hp400949, r := 375366, t := 368896, hrt := by decide, hc1 := Block33792.hc1400949, hpExp := Block33792.hpExp400949, ht := by decide },
  { original := ⟨33833, by norm_num⟩, p := 400963, hp := Block33792.hp400963, r := 35032, t := 34334, hrt := by decide, hc1 := Block33792.hc1400963, hpExp := Block33792.hpExp400963, ht := by decide },
  { original := ⟨33834, by norm_num⟩, p := 400997, hp := Block33792.hp400997, r := 208870, t := 373222, hrt := by decide, hc1 := Block33792.hc1400997, hpExp := Block33792.hpExp400997, ht := by decide },
  { original := ⟨33835, by norm_num⟩, p := 401017, hp := Block33792.hp401017, r := 272799, t := 136645, hrt := by decide, hc1 := Block33792.hc1401017, hpExp := Block33792.hpExp401017, ht := by decide },
  { original := ⟨33836, by norm_num⟩, p := 401039, hp := Block33792.hp401039, r := 133826, t := 107039, hrt := by decide, hc1 := Block33792.hc1401039, hpExp := Block33792.hpExp401039, ht := by decide },
  { original := ⟨33837, by norm_num⟩, p := 401057, hp := Block33792.hp401057, r := 200838, t := 36355, hrt := by decide, hc1 := Block33792.hc1401057, hpExp := Block33792.hpExp401057, ht := by decide },
  { original := ⟨33838, by norm_num⟩, p := 401077, hp := Block33792.hp401077, r := 55173, t := 189784, hrt := by decide, hc1 := Block33792.hc1401077, hpExp := Block33792.hpExp401077, ht := by decide },
  { original := ⟨33839, by norm_num⟩, p := 401101, hp := Block33792.hp401101, r := 105978, t := 218395, hrt := by decide, hc1 := Block33792.hc1401101, hpExp := Block33792.hpExp401101, ht := by decide },
  { original := ⟨33840, by norm_num⟩, p := 401113, hp := Block33792.hp401113, r := 365314, t := 263371, hrt := by decide, hc1 := Block33792.hc1401113, hpExp := Block33792.hpExp401113, ht := by decide },
  { original := ⟨33841, by norm_num⟩, p := 401161, hp := Block33792.hp401161, r := 233293, t := 223188, hrt := by decide, hc1 := Block33792.hc1401161, hpExp := Block33792.hpExp401161, ht := by decide },
  { original := ⟨33842, by norm_num⟩, p := 401173, hp := Block33792.hp401173, r := 9936, t := 392436, hrt := by decide, hc1 := Block33792.hc1401173, hpExp := Block33792.hpExp401173, ht := by decide },
  { original := ⟨33843, by norm_num⟩, p := 401179, hp := Block33792.hp401179, r := 314990, t := 332839, hrt := by decide, hc1 := Block33792.hc1401179, hpExp := Block33792.hpExp401179, ht := by decide },
  { original := ⟨33844, by norm_num⟩, p := 401201, hp := Block33792.hp401201, r := 220972, t := 260679, hrt := by decide, hc1 := Block33792.hc1401201, hpExp := Block33792.hpExp401201, ht := by decide },
  { original := ⟨33845, by norm_num⟩, p := 401209, hp := Block33792.hp401209, r := 5380, t := 226073, hrt := by decide, hc1 := Block33792.hc1401209, hpExp := Block33792.hpExp401209, ht := by decide },
  { original := ⟨33846, by norm_num⟩, p := 401209, hp := Block33792.hp401209, r := 168413, t := 369194, hrt := by decide, hc1 := Block33792.hc1401209, hpExp := Block33792.hpExp401209, ht := by decide },
  { original := ⟨33847, by norm_num⟩, p := 401209, hp := Block33792.hp401209, r := 207009, t := 207151, hrt := by decide, hc1 := Block33792.hc1401209, hpExp := Block33792.hpExp401209, ht := by decide },
  { original := ⟨33848, by norm_num⟩, p := 401243, hp := Block33792.hp401243, r := 26093, t := 257507, hrt := by decide, hc1 := Block33792.hc1401243, hpExp := Block33792.hpExp401243, ht := by decide },
  { original := ⟨33849, by norm_num⟩, p := 401243, hp := Block33792.hp401243, r := 30212, t := 59234, hrt := by decide, hc1 := Block33792.hc1401243, hpExp := Block33792.hpExp401243, ht := by decide },
  { original := ⟨33850, by norm_num⟩, p := 401243, hp := Block33792.hp401243, r := 232139, t := 84502, hrt := by decide, hc1 := Block33792.hc1401243, hpExp := Block33792.hpExp401243, ht := by decide },
  { original := ⟨33851, by norm_num⟩, p := 401279, hp := Block33792.hp401279, r := 201709, t := 326390, hrt := by decide, hc1 := Block33792.hc1401279, hpExp := Block33792.hpExp401279, ht := by decide },
  { original := ⟨33852, by norm_num⟩, p := 401287, hp := Block33792.hp401287, r := 362143, t := 126962, hrt := by decide, hc1 := Block33792.hc1401287, hpExp := Block33792.hpExp401287, ht := by decide },
  { original := ⟨33853, by norm_num⟩, p := 401329, hp := Block33792.hp401329, r := 258525, t := 397111, hrt := by decide, hc1 := Block33792.hc1401329, hpExp := Block33792.hpExp401329, ht := by decide },
  { original := ⟨33854, by norm_num⟩, p := 401341, hp := Block33792.hp401341, r := 250598, t := 217163, hrt := by decide, hc1 := Block33792.hc1401341, hpExp := Block33792.hpExp401341, ht := by decide },
  { original := ⟨33855, by norm_num⟩, p := 401347, hp := Block33792.hp401347, r := 77160, t := 216947, hrt := by decide, hc1 := Block33792.hc1401347, hpExp := Block33792.hpExp401347, ht := by decide },
  { original := ⟨33856, by norm_num⟩, p := 401347, hp := Block33792.hp401347, r := 109735, t := 229822, hrt := by decide, hc1 := Block33792.hc1401347, hpExp := Block33792.hpExp401347, ht := by decide },
  { original := ⟨33857, by norm_num⟩, p := 401347, hp := Block33792.hp401347, r := 255780, t := 355925, hrt := by decide, hc1 := Block33792.hc1401347, hpExp := Block33792.hpExp401347, ht := by decide },
  { original := ⟨33858, by norm_num⟩, p := 401381, hp := Block33792.hp401381, r := 5655, t := 6895, hrt := by decide, hc1 := Block33792.hc1401381, hpExp := Block33792.hpExp401381, ht := by decide },
  { original := ⟨33859, by norm_num⟩, p := 401393, hp := Block33792.hp401393, r := 164709, t := 246105, hrt := by decide, hc1 := Block33792.hc1401393, hpExp := Block33792.hpExp401393, ht := by decide },
  { original := ⟨33860, by norm_num⟩, p := 401407, hp := Block33792.hp401407, r := 381332, t := 54838, hrt := by decide, hc1 := Block33792.hc1401407, hpExp := Block33792.hpExp401407, ht := by decide },
  { original := ⟨33861, by norm_num⟩, p := 401411, hp := Block33792.hp401411, r := 21891, t := 389463, hrt := by decide, hc1 := Block33792.hc1401411, hpExp := Block33792.hpExp401411, ht := by decide },
  { original := ⟨33862, by norm_num⟩, p := 401417, hp := Block33792.hp401417, r := 135910, t := 205232, hrt := by decide, hc1 := Block33792.hc1401417, hpExp := Block33792.hpExp401417, ht := by decide },
  { original := ⟨33863, by norm_num⟩, p := 401519, hp := Block33792.hp401519, r := 12023, t := 305384, hrt := by decide, hc1 := Block33792.hc1401519, hpExp := Block33792.hpExp401519, ht := by decide },
  { original := ⟨33864, by norm_num⟩, p := 401519, hp := Block33792.hp401519, r := 35236, t := 227071, hrt := by decide, hc1 := Block33792.hc1401519, hpExp := Block33792.hpExp401519, ht := by decide },
  { original := ⟨33865, by norm_num⟩, p := 401519, hp := Block33792.hp401519, r := 132602, t := 270583, hrt := by decide, hc1 := Block33792.hc1401519, hpExp := Block33792.hpExp401519, ht := by decide },
  { original := ⟨33866, by norm_num⟩, p := 401537, hp := Block33792.hp401537, r := 92195, t := 343435, hrt := by decide, hc1 := Block33792.hc1401537, hpExp := Block33792.hpExp401537, ht := by decide },
  { original := ⟨33867, by norm_num⟩, p := 401537, hp := Block33792.hp401537, r := 306611, t := 91891, hrt := by decide, hc1 := Block33792.hc1401537, hpExp := Block33792.hpExp401537, ht := by decide },
  { original := ⟨33868, by norm_num⟩, p := 401537, hp := Block33792.hp401537, r := 347999, t := 367748, hrt := by decide, hc1 := Block33792.hc1401537, hpExp := Block33792.hpExp401537, ht := by decide },
  { original := ⟨33869, by norm_num⟩, p := 401551, hp := Block33792.hp401551, r := 63138, t := 263202, hrt := by decide, hc1 := Block33792.hc1401551, hpExp := Block33792.hpExp401551, ht := by decide },
  { original := ⟨33870, by norm_num⟩, p := 401567, hp := Block33792.hp401567, r := 324648, t := 73048, hrt := by decide, hc1 := Block33792.hc1401567, hpExp := Block33792.hpExp401567, ht := by decide },
  { original := ⟨33871, by norm_num⟩, p := 401587, hp := Block33792.hp401587, r := 110718, t := 60565, hrt := by decide, hc1 := Block33792.hc1401587, hpExp := Block33792.hpExp401587, ht := by decide },
  { original := ⟨33872, by norm_num⟩, p := 401587, hp := Block33792.hp401587, r := 142182, t := 148580, hrt := by decide, hc1 := Block33792.hc1401587, hpExp := Block33792.hpExp401587, ht := by decide },
  { original := ⟨33873, by norm_num⟩, p := 401587, hp := Block33792.hp401587, r := 187912, t := 192442, hrt := by decide, hc1 := Block33792.hc1401587, hpExp := Block33792.hpExp401587, ht := by decide },
  { original := ⟨33874, by norm_num⟩, p := 401627, hp := Block33792.hp401627, r := 104211, t := 14920, hrt := by decide, hc1 := Block33792.hc1401627, hpExp := Block33792.hpExp401627, ht := by decide },
  { original := ⟨33875, by norm_num⟩, p := 401629, hp := Block33792.hp401629, r := 342465, t := 95736, hrt := by decide, hc1 := Block33792.hc1401629, hpExp := Block33792.hpExp401629, ht := by decide },
  { original := ⟨33876, by norm_num⟩, p := 401669, hp := Block33792.hp401669, r := 122314, t := 306491, hrt := by decide, hc1 := Block33792.hc1401669, hpExp := Block33792.hpExp401669, ht := by decide },
  { original := ⟨33877, by norm_num⟩, p := 401671, hp := Block33792.hp401671, r := 151167, t := 351470, hrt := by decide, hc1 := Block33792.hc1401671, hpExp := Block33792.hpExp401671, ht := by decide },
  { original := ⟨33878, by norm_num⟩, p := 401707, hp := Block33792.hp401707, r := 227300, t := 296547, hrt := by decide, hc1 := Block33792.hc1401707, hpExp := Block33792.hpExp401707, ht := by decide },
  { original := ⟨33879, by norm_num⟩, p := 401711, hp := Block33792.hp401711, r := 22943, t := 105711, hrt := by decide, hc1 := Block33792.hc1401711, hpExp := Block33792.hpExp401711, ht := by decide },
  { original := ⟨33880, by norm_num⟩, p := 401743, hp := Block33792.hp401743, r := 248254, t := 217987, hrt := by decide, hc1 := Block33792.hc1401743, hpExp := Block33792.hpExp401743, ht := by decide },
  { original := ⟨33881, by norm_num⟩, p := 401887, hp := Block33792.hp401887, r := 334271, t := 278111, hrt := by decide, hc1 := Block33792.hc1401887, hpExp := Block33792.hpExp401887, ht := by decide },
  { original := ⟨33882, by norm_num⟩, p := 401903, hp := Block33792.hp401903, r := 62691, t := 77018, hrt := by decide, hc1 := Block33792.hc1401903, hpExp := Block33792.hpExp401903, ht := by decide },
  { original := ⟨33883, by norm_num⟩, p := 401903, hp := Block33792.hp401903, r := 286972, t := 320892, hrt := by decide, hc1 := Block33792.hc1401903, hpExp := Block33792.hpExp401903, ht := by decide },
  { original := ⟨33884, by norm_num⟩, p := 401903, hp := Block33792.hp401903, r := 349059, t := 3993, hrt := by decide, hc1 := Block33792.hc1401903, hpExp := Block33792.hpExp401903, ht := by decide },
  { original := ⟨33885, by norm_num⟩, p := 401939, hp := Block33792.hp401939, r := 96738, t := 39596, hrt := by decide, hc1 := Block33792.hc1401939, hpExp := Block33792.hpExp401939, ht := by decide },
  { original := ⟨33886, by norm_num⟩, p := 401939, hp := Block33792.hp401939, r := 159636, t := 64283, hrt := by decide, hc1 := Block33792.hc1401939, hpExp := Block33792.hpExp401939, ht := by decide },
  { original := ⟨33887, by norm_num⟩, p := 401939, hp := Block33792.hp401939, r := 323035, t := 298060, hrt := by decide, hc1 := Block33792.hc1401939, hpExp := Block33792.hpExp401939, ht := by decide },
  { original := ⟨33888, by norm_num⟩, p := 401957, hp := Block33792.hp401957, r := 18447, t := 38889, hrt := by decide, hc1 := Block33792.hc1401957, hpExp := Block33792.hpExp401957, ht := by decide },
  { original := ⟨33889, by norm_num⟩, p := 401959, hp := Block33792.hp401959, r := 258899, t := 317455, hrt := by decide, hc1 := Block33792.hc1401959, hpExp := Block33792.hpExp401959, ht := by decide },
  { original := ⟨33890, by norm_num⟩, p := 401959, hp := Block33792.hp401959, r := 307714, t := 357309, hrt := by decide, hc1 := Block33792.hc1401959, hpExp := Block33792.hpExp401959, ht := by decide },
  { original := ⟨33891, by norm_num⟩, p := 401959, hp := Block33792.hp401959, r := 400435, t := 129154, hrt := by decide, hc1 := Block33792.hc1401959, hpExp := Block33792.hpExp401959, ht := by decide },
  { original := ⟨33892, by norm_num⟩, p := 401981, hp := Block33792.hp401981, r := 16306, t := 107717, hrt := by decide, hc1 := Block33792.hc1401981, hpExp := Block33792.hpExp401981, ht := by decide },
  { original := ⟨33893, by norm_num⟩, p := 401987, hp := Block33792.hp401987, r := 352387, t := 195520, hrt := by decide, hc1 := Block33792.hc1401987, hpExp := Block33792.hpExp401987, ht := by decide },
  { original := ⟨33894, by norm_num⟩, p := 402037, hp := Block33792.hp402037, r := 91701, t := 234961, hrt := by decide, hc1 := Block33792.hc1402037, hpExp := Block33792.hpExp402037, ht := by decide },
  { original := ⟨33895, by norm_num⟩, p := 402043, hp := Block33792.hp402043, r := 111435, t := 107408, hrt := by decide, hc1 := Block33792.hc1402043, hpExp := Block33792.hpExp402043, ht := by decide },
  { original := ⟨33896, by norm_num⟩, p := 402043, hp := Block33792.hp402043, r := 234861, t := 341688, hrt := by decide, hc1 := Block33792.hc1402043, hpExp := Block33792.hpExp402043, ht := by decide },
  { original := ⟨33897, by norm_num⟩, p := 402043, hp := Block33792.hp402043, r := 392877, t := 354990, hrt := by decide, hc1 := Block33792.hc1402043, hpExp := Block33792.hpExp402043, ht := by decide },
  { original := ⟨33898, by norm_num⟩, p := 402049, hp := Block33792.hp402049, r := 229198, t := 301109, hrt := by decide, hc1 := Block33792.hc1402049, hpExp := Block33792.hpExp402049, ht := by decide },
  { original := ⟨33899, by norm_num⟩, p := 402053, hp := Block33792.hp402053, r := 346048, t := 109047, hrt := by decide, hc1 := Block33792.hc1402053, hpExp := Block33792.hpExp402053, ht := by decide },
  { original := ⟨33900, by norm_num⟩, p := 402071, hp := Block33792.hp402071, r := 155787, t := 186373, hrt := by decide, hc1 := Block33792.hc1402071, hpExp := Block33792.hpExp402071, ht := by decide },
  { original := ⟨33901, by norm_num⟩, p := 402089, hp := Block33792.hp402089, r := 175158, t := 205900, hrt := by decide, hc1 := Block33792.hc1402089, hpExp := Block33792.hpExp402089, ht := by decide },
  { original := ⟨33902, by norm_num⟩, p := 402089, hp := Block33792.hp402089, r := 248273, t := 272984, hrt := by decide, hc1 := Block33792.hc1402089, hpExp := Block33792.hpExp402089, ht := by decide },
  { original := ⟨33903, by norm_num⟩, p := 402089, hp := Block33792.hp402089, r := 385495, t := 325294, hrt := by decide, hc1 := Block33792.hc1402089, hpExp := Block33792.hpExp402089, ht := by decide },
  { original := ⟨33904, by norm_num⟩, p := 402091, hp := Block33792.hp402091, r := 96443, t := 241460, hrt := by decide, hc1 := Block33792.hc1402091, hpExp := Block33792.hpExp402091, ht := by decide },
  { original := ⟨33905, by norm_num⟩, p := 402091, hp := Block33792.hp402091, r := 151553, t := 231726, hrt := by decide, hc1 := Block33792.hc1402091, hpExp := Block33792.hpExp402091, ht := by decide },
  { original := ⟨33906, by norm_num⟩, p := 402091, hp := Block33792.hp402091, r := 385777, t := 330996, hrt := by decide, hc1 := Block33792.hc1402091, hpExp := Block33792.hpExp402091, ht := by decide },
  { original := ⟨33907, by norm_num⟩, p := 402131, hp := Block33792.hp402131, r := 136012, t := 206989, hrt := by decide, hc1 := Block33792.hc1402131, hpExp := Block33792.hpExp402131, ht := by decide },
  { original := ⟨33908, by norm_num⟩, p := 402137, hp := Block33792.hp402137, r := 66357, t := 143254, hrt := by decide, hc1 := Block33792.hc1402137, hpExp := Block33792.hpExp402137, ht := by decide },
  { original := ⟨33909, by norm_num⟩, p := 402137, hp := Block33792.hp402137, r := 204796, t := 35495, hrt := by decide, hc1 := Block33792.hc1402137, hpExp := Block33792.hpExp402137, ht := by decide },
  { original := ⟨33910, by norm_num⟩, p := 402137, hp := Block33792.hp402137, r := 218657, t := 223388, hrt := by decide, hc1 := Block33792.hc1402137, hpExp := Block33792.hpExp402137, ht := by decide },
  { original := ⟨33911, by norm_num⟩, p := 402139, hp := Block33792.hp402139, r := 350778, t := 69432, hrt := by decide, hc1 := Block33792.hc1402139, hpExp := Block33792.hpExp402139, ht := by decide },
  { original := ⟨33912, by norm_num⟩, p := 402221, hp := Block33792.hp402221, r := 80985, t := 247611, hrt := by decide, hc1 := Block33792.hc1402221, hpExp := Block33792.hpExp402221, ht := by decide },
  { original := ⟨33913, by norm_num⟩, p := 402221, hp := Block33792.hp402221, r := 273485, t := 351679, hrt := by decide, hc1 := Block33792.hc1402221, hpExp := Block33792.hpExp402221, ht := by decide },
  { original := ⟨33914, by norm_num⟩, p := 402221, hp := Block33792.hp402221, r := 399411, t := 205152, hrt := by decide, hc1 := Block33792.hc1402221, hpExp := Block33792.hpExp402221, ht := by decide },
  { original := ⟨33915, by norm_num⟩, p := 402223, hp := Block33792.hp402223, r := 51894, t := 367167, hrt := by decide, hc1 := Block33792.hc1402223, hpExp := Block33792.hpExp402223, ht := by decide },
  { original := ⟨33916, by norm_num⟩, p := 402223, hp := Block33792.hp402223, r := 70860, t := 116546, hrt := by decide, hc1 := Block33792.hc1402223, hpExp := Block33792.hpExp402223, ht := by decide },
  { original := ⟨33917, by norm_num⟩, p := 402223, hp := Block33792.hp402223, r := 121843, t := 320733, hrt := by decide, hc1 := Block33792.hc1402223, hpExp := Block33792.hpExp402223, ht := by decide },
  { original := ⟨33918, by norm_num⟩, p := 402239, hp := Block33792.hp402239, r := 77095, t := 63024, hrt := by decide, hc1 := Block33792.hc1402239, hpExp := Block33792.hpExp402239, ht := by decide },
  { original := ⟨33919, by norm_num⟩, p := 402263, hp := Block33792.hp402263, r := 350234, t := 155152, hrt := by decide, hc1 := Block33792.hc1402263, hpExp := Block33792.hpExp402263, ht := by decide },
  { original := ⟨33920, by norm_num⟩, p := 402299, hp := Block33792.hp402299, r := 378181, t := 256011, hrt := by decide, hc1 := Block33792.hc1402299, hpExp := Block33792.hpExp402299, ht := by decide },
  { original := ⟨33921, by norm_num⟩, p := 402313, hp := Block33792.hp402313, r := 213340, t := 248361, hrt := by decide, hc1 := Block33792.hc1402313, hpExp := Block33792.hpExp402313, ht := by decide },
  { original := ⟨33922, by norm_num⟩, p := 402331, hp := Block33792.hp402331, r := 74052, t := 226036, hrt := by decide, hc1 := Block33792.hc1402331, hpExp := Block33792.hpExp402331, ht := by decide },
  { original := ⟨33923, by norm_num⟩, p := 402331, hp := Block33792.hp402331, r := 93652, t := 360520, hrt := by decide, hc1 := Block33792.hc1402331, hpExp := Block33792.hpExp402331, ht := by decide },
  { original := ⟨33924, by norm_num⟩, p := 402331, hp := Block33792.hp402331, r := 248136, t := 218106, hrt := by decide, hc1 := Block33792.hc1402331, hpExp := Block33792.hpExp402331, ht := by decide },
  { original := ⟨33925, by norm_num⟩, p := 402361, hp := Block33792.hp402361, r := 392790, t := 236322, hrt := by decide, hc1 := Block33792.hc1402361, hpExp := Block33792.hpExp402361, ht := by decide },
  { original := ⟨33926, by norm_num⟩, p := 402371, hp := Block33792.hp402371, r := 377592, t := 287152, hrt := by decide, hc1 := Block33792.hc1402371, hpExp := Block33792.hpExp402371, ht := by decide },
  { original := ⟨33927, by norm_num⟩, p := 402383, hp := Block33792.hp402383, r := 230127, t := 124877, hrt := by decide, hc1 := Block33792.hc1402383, hpExp := Block33792.hpExp402383, ht := by decide },
  { original := ⟨33928, by norm_num⟩, p := 402383, hp := Block33792.hp402383, r := 245763, t := 282792, hrt := by decide, hc1 := Block33792.hc1402383, hpExp := Block33792.hpExp402383, ht := by decide },
  { original := ⟨33929, by norm_num⟩, p := 402383, hp := Block33792.hp402383, r := 343780, t := 397097, hrt := by decide, hc1 := Block33792.hc1402383, hpExp := Block33792.hpExp402383, ht := by decide },
  { original := ⟨33930, by norm_num⟩, p := 402419, hp := Block33792.hp402419, r := 331062, t := 33358, hrt := by decide, hc1 := Block33792.hc1402419, hpExp := Block33792.hpExp402419, ht := by decide },
  { original := ⟨33931, by norm_num⟩, p := 402443, hp := Block33792.hp402443, r := 220087, t := 354998, hrt := by decide, hc1 := Block33792.hc1402443, hpExp := Block33792.hpExp402443, ht := by decide },
  { original := ⟨33932, by norm_num⟩, p := 402487, hp := Block33792.hp402487, r := 291229, t := 82186, hrt := by decide, hc1 := Block33792.hc1402487, hpExp := Block33792.hpExp402487, ht := by decide },
  { original := ⟨33933, by norm_num⟩, p := 402503, hp := Block33792.hp402503, r := 24457, t := 96851, hrt := by decide, hc1 := Block33792.hc1402503, hpExp := Block33792.hpExp402503, ht := by decide },
  { original := ⟨33934, by norm_num⟩, p := 402517, hp := Block33792.hp402517, r := 227833, t := 91442, hrt := by decide, hc1 := Block33792.hc1402517, hpExp := Block33792.hpExp402517, ht := by decide },
  { original := ⟨33935, by norm_num⟩, p := 402527, hp := Block33792.hp402527, r := 116770, t := 204045, hrt := by decide, hc1 := Block33792.hc1402527, hpExp := Block33792.hpExp402527, ht := by decide },
  { original := ⟨33936, by norm_num⟩, p := 402529, hp := Block33792.hp402529, r := 125615, t := 196510, hrt := by decide, hc1 := Block33792.hc1402529, hpExp := Block33792.hpExp402529, ht := by decide },
  { original := ⟨33937, by norm_num⟩, p := 402541, hp := Block33792.hp402541, r := 91330, t := 112943, hrt := by decide, hc1 := Block33792.hc1402541, hpExp := Block33792.hpExp402541, ht := by decide },
  { original := ⟨33938, by norm_num⟩, p := 402541, hp := Block33792.hp402541, r := 139512, t := 108669, hrt := by decide, hc1 := Block33792.hc1402541, hpExp := Block33792.hpExp402541, ht := by decide },
  { original := ⟨33939, by norm_num⟩, p := 402541, hp := Block33792.hp402541, r := 336249, t := 180929, hrt := by decide, hc1 := Block33792.hc1402541, hpExp := Block33792.hpExp402541, ht := by decide },
  { original := ⟨33940, by norm_num⟩, p := 402551, hp := Block33792.hp402551, r := 85757, t := 312245, hrt := by decide, hc1 := Block33792.hc1402551, hpExp := Block33792.hpExp402551, ht := by decide },
  { original := ⟨33941, by norm_num⟩, p := 402581, hp := Block33792.hp402581, r := 29749, t := 73595, hrt := by decide, hc1 := Block33792.hc1402581, hpExp := Block33792.hpExp402581, ht := by decide },
  { original := ⟨33942, by norm_num⟩, p := 402631, hp := Block33792.hp402631, r := 44188, t := 3073, hrt := by decide, hc1 := Block33792.hc1402631, hpExp := Block33792.hpExp402631, ht := by decide },
  { original := ⟨33943, by norm_num⟩, p := 402631, hp := Block33792.hp402631, r := 242457, t := 104954, hrt := by decide, hc1 := Block33792.hc1402631, hpExp := Block33792.hpExp402631, ht := by decide },
  { original := ⟨33944, by norm_num⟩, p := 402631, hp := Block33792.hp402631, r := 335447, t := 294604, hrt := by decide, hc1 := Block33792.hc1402631, hpExp := Block33792.hpExp402631, ht := by decide },
  { original := ⟨33945, by norm_num⟩, p := 402697, hp := Block33792.hp402697, r := 308487, t := 237731, hrt := by decide, hc1 := Block33792.hc1402697, hpExp := Block33792.hpExp402697, ht := by decide },
  { original := ⟨33946, by norm_num⟩, p := 402757, hp := Block33792.hp402757, r := 19053, t := 133360, hrt := by decide, hc1 := Block33792.hc1402757, hpExp := Block33792.hpExp402757, ht := by decide },
  { original := ⟨33947, by norm_num⟩, p := 402761, hp := Block33792.hp402761, r := 31560, t := 356984, hrt := by decide, hc1 := Block33792.hc1402761, hpExp := Block33792.hpExp402761, ht := by decide },
  { original := ⟨33948, by norm_num⟩, p := 402763, hp := Block33792.hp402763, r := 137860, t := 323959, hrt := by decide, hc1 := Block33792.hc1402763, hpExp := Block33792.hpExp402763, ht := by decide },
  { original := ⟨33949, by norm_num⟩, p := 402763, hp := Block33792.hp402763, r := 155734, t := 359287, hrt := by decide, hc1 := Block33792.hc1402763, hpExp := Block33792.hpExp402763, ht := by decide },
  { original := ⟨33950, by norm_num⟩, p := 402763, hp := Block33792.hp402763, r := 268327, t := 122280, hrt := by decide, hc1 := Block33792.hc1402763, hpExp := Block33792.hpExp402763, ht := by decide },
  { original := ⟨33951, by norm_num⟩, p := 402797, hp := Block33792.hp402797, r := 324461, t := 389764, hrt := by decide, hc1 := Block33792.hc1402797, hpExp := Block33792.hpExp402797, ht := by decide },
  { original := ⟨33952, by norm_num⟩, p := 402817, hp := Block33792.hp402817, r := 310556, t := 306833, hrt := by decide, hc1 := Block33792.hc1402817, hpExp := Block33792.hpExp402817, ht := by decide },
  { original := ⟨33953, by norm_num⟩, p := 402823, hp := Block33792.hp402823, r := 286329, t := 99331, hrt := by decide, hc1 := Block33792.hc1402823, hpExp := Block33792.hpExp402823, ht := by decide },
  { original := ⟨33954, by norm_num⟩, p := 402859, hp := Block33792.hp402859, r := 235874, t := 243961, hrt := by decide, hc1 := Block33792.hc1402859, hpExp := Block33792.hpExp402859, ht := by decide },
  { original := ⟨33955, by norm_num⟩, p := 402869, hp := Block33792.hp402869, r := 154545, t := 384466, hrt := by decide, hc1 := Block33792.hc1402869, hpExp := Block33792.hpExp402869, ht := by decide },
  { original := ⟨33956, by norm_num⟩, p := 402869, hp := Block33792.hp402869, r := 175251, t := 137629, hrt := by decide, hc1 := Block33792.hc1402869, hpExp := Block33792.hpExp402869, ht := by decide },
  { original := ⟨33957, by norm_num⟩, p := 402869, hp := Block33792.hp402869, r := 313243, t := 283643, hrt := by decide, hc1 := Block33792.hc1402869, hpExp := Block33792.hpExp402869, ht := by decide },
  { original := ⟨33958, by norm_num⟩, p := 402881, hp := Block33792.hp402881, r := 197046, t := 205918, hrt := by decide, hc1 := Block33792.hc1402881, hpExp := Block33792.hpExp402881, ht := by decide },
  { original := ⟨33959, by norm_num⟩, p := 402923, hp := Block33792.hp402923, r := 402503, t := 148443, hrt := by decide, hc1 := Block33792.hc1402923, hpExp := Block33792.hpExp402923, ht := by decide },
  { original := ⟨33960, by norm_num⟩, p := 402943, hp := Block33792.hp402943, r := 371850, t := 86185, hrt := by decide, hc1 := Block33792.hc1402943, hpExp := Block33792.hpExp402943, ht := by decide },
  { original := ⟨33961, by norm_num⟩, p := 402947, hp := Block33792.hp402947, r := 67444, t := 5684, hrt := by decide, hc1 := Block33792.hc1402947, hpExp := Block33792.hpExp402947, ht := by decide },
  { original := ⟨33962, by norm_num⟩, p := 402947, hp := Block33792.hp402947, r := 129844, t := 261304, hrt := by decide, hc1 := Block33792.hc1402947, hpExp := Block33792.hpExp402947, ht := by decide },
  { original := ⟨33963, by norm_num⟩, p := 402947, hp := Block33792.hp402947, r := 217346, t := 135959, hrt := by decide, hc1 := Block33792.hc1402947, hpExp := Block33792.hpExp402947, ht := by decide },
  { original := ⟨33964, by norm_num⟩, p := 402949, hp := Block33792.hp402949, r := 102431, t := 113661, hrt := by decide, hc1 := Block33792.hc1402949, hpExp := Block33792.hpExp402949, ht := by decide },
  { original := ⟨33965, by norm_num⟩, p := 402991, hp := Block33792.hp402991, r := 329906, t := 180495, hrt := by decide, hc1 := Block33792.hc1402991, hpExp := Block33792.hpExp402991, ht := by decide },
  { original := ⟨33966, by norm_num⟩, p := 403049, hp := Block33792.hp403049, r := 299364, t := 353399, hrt := by decide, hc1 := Block33792.hc1403049, hpExp := Block33792.hpExp403049, ht := by decide },
  { original := ⟨33967, by norm_num⟩, p := 403057, hp := Block33792.hp403057, r := 40654, t := 271290, hrt := by decide, hc1 := Block33792.hc1403057, hpExp := Block33792.hpExp403057, ht := by decide },
  { original := ⟨33968, by norm_num⟩, p := 403063, hp := Block33792.hp403063, r := 346901, t := 109134, hrt := by decide, hc1 := Block33792.hc1403063, hpExp := Block33792.hpExp403063, ht := by decide },
  { original := ⟨33969, by norm_num⟩, p := 403079, hp := Block33792.hp403079, r := 216608, t := 305556, hrt := by decide, hc1 := Block33792.hc1403079, hpExp := Block33792.hpExp403079, ht := by decide },
  { original := ⟨33970, by norm_num⟩, p := 403103, hp := Block33792.hp403103, r := 316616, t := 130166, hrt := by decide, hc1 := Block33792.hc1403103, hpExp := Block33792.hpExp403103, ht := by decide },
  { original := ⟨33971, by norm_num⟩, p := 403133, hp := Block33792.hp403133, r := 79930, t := 165450, hrt := by decide, hc1 := Block33792.hc1403133, hpExp := Block33792.hpExp403133, ht := by decide },
  { original := ⟨33972, by norm_num⟩, p := 403163, hp := Block33792.hp403163, r := 258045, t := 350953, hrt := by decide, hc1 := Block33792.hc1403163, hpExp := Block33792.hpExp403163, ht := by decide },
  { original := ⟨33973, by norm_num⟩, p := 403219, hp := Block33792.hp403219, r := 72948, t := 202123, hrt := by decide, hc1 := Block33792.hc1403219, hpExp := Block33792.hpExp403219, ht := by decide },
  { original := ⟨33974, by norm_num⟩, p := 403241, hp := Block33792.hp403241, r := 322379, t := 97993, hrt := by decide, hc1 := Block33792.hc1403241, hpExp := Block33792.hpExp403241, ht := by decide },
  { original := ⟨33975, by norm_num⟩, p := 403243, hp := Block33792.hp403243, r := 172546, t := 215554, hrt := by decide, hc1 := Block33792.hc1403243, hpExp := Block33792.hpExp403243, ht := by decide },
  { original := ⟨33976, by norm_num⟩, p := 403253, hp := Block33792.hp403253, r := 391301, t := 161042, hrt := by decide, hc1 := Block33792.hc1403253, hpExp := Block33792.hpExp403253, ht := by decide },
  { original := ⟨33977, by norm_num⟩, p := 403267, hp := Block33792.hp403267, r := 189434, t := 19562, hrt := by decide, hc1 := Block33792.hc1403267, hpExp := Block33792.hpExp403267, ht := by decide },
  { original := ⟨33978, by norm_num⟩, p := 403267, hp := Block33792.hp403267, r := 220009, t := 243150, hrt := by decide, hc1 := Block33792.hc1403267, hpExp := Block33792.hpExp403267, ht := by decide },
  { original := ⟨33979, by norm_num⟩, p := 403267, hp := Block33792.hp403267, r := 349394, t := 140555, hrt := by decide, hc1 := Block33792.hc1403267, hpExp := Block33792.hpExp403267, ht := by decide },
  { original := ⟨33980, by norm_num⟩, p := 403289, hp := Block33792.hp403289, r := 79583, t := 295160, hrt := by decide, hc1 := Block33792.hc1403289, hpExp := Block33792.hpExp403289, ht := by decide },
  { original := ⟨33981, by norm_num⟩, p := 403309, hp := Block33792.hp403309, r := 83771, t := 50868, hrt := by decide, hc1 := Block33792.hc1403309, hpExp := Block33792.hpExp403309, ht := by decide },
  { original := ⟨33982, by norm_num⟩, p := 403309, hp := Block33792.hp403309, r := 330119, t := 384370, hrt := by decide, hc1 := Block33792.hc1403309, hpExp := Block33792.hpExp403309, ht := by decide },
  { original := ⟨33983, by norm_num⟩, p := 403309, hp := Block33792.hp403309, r := 340429, t := 371380, hrt := by decide, hc1 := Block33792.hc1403309, hpExp := Block33792.hpExp403309, ht := by decide },
  { original := ⟨33984, by norm_num⟩, p := 403339, hp := Block33792.hp403339, r := 311336, t := 15370, hrt := by decide, hc1 := Block33792.hc1403339, hpExp := Block33792.hpExp403339, ht := by decide },
  { original := ⟨33985, by norm_num⟩, p := 403363, hp := Block33792.hp403363, r := 37539, t := 361451, hrt := by decide, hc1 := Block33792.hc1403363, hpExp := Block33792.hpExp403363, ht := by decide },
  { original := ⟨33986, by norm_num⟩, p := 403369, hp := Block33792.hp403369, r := 352397, t := 204396, hrt := by decide, hc1 := Block33792.hc1403369, hpExp := Block33792.hpExp403369, ht := by decide },
  { original := ⟨33987, by norm_num⟩, p := 403387, hp := Block33792.hp403387, r := 299414, t := 8501, hrt := by decide, hc1 := Block33792.hc1403387, hpExp := Block33792.hpExp403387, ht := by decide },
  { original := ⟨33988, by norm_num⟩, p := 403391, hp := Block33792.hp403391, r := 52682, t := 101778, hrt := by decide, hc1 := Block33792.hc1403391, hpExp := Block33792.hpExp403391, ht := by decide },
  { original := ⟨33989, by norm_num⟩, p := 403439, hp := Block33792.hp403439, r := 344280, t := 173190, hrt := by decide, hc1 := Block33792.hc1403439, hpExp := Block33792.hpExp403439, ht := by decide },
  { original := ⟨33990, by norm_num⟩, p := 403483, hp := Block33792.hp403483, r := 23283, t := 148419, hrt := by decide, hc1 := Block33792.hc1403483, hpExp := Block33792.hpExp403483, ht := by decide },
  { original := ⟨33991, by norm_num⟩, p := 403549, hp := Block33792.hp403549, r := 92831, t := 226534, hrt := by decide, hc1 := Block33792.hc1403549, hpExp := Block33792.hpExp403549, ht := by decide },
  { original := ⟨33992, by norm_num⟩, p := 403549, hp := Block33792.hp403549, r := 283522, t := 248593, hrt := by decide, hc1 := Block33792.hc1403549, hpExp := Block33792.hpExp403549, ht := by decide },
  { original := ⟨33993, by norm_num⟩, p := 403549, hp := Block33792.hp403549, r := 397220, t := 331971, hrt := by decide, hc1 := Block33792.hc1403549, hpExp := Block33792.hpExp403549, ht := by decide },
  { original := ⟨33994, by norm_num⟩, p := 403553, hp := Block33792.hp403553, r := 30020, t := 268539, hrt := by decide, hc1 := Block33792.hc1403553, hpExp := Block33792.hpExp403553, ht := by decide },
  { original := ⟨33995, by norm_num⟩, p := 403553, hp := Block33792.hp403553, r := 149685, t := 363297, hrt := by decide, hc1 := Block33792.hc1403553, hpExp := Block33792.hpExp403553, ht := by decide },
  { original := ⟨33996, by norm_num⟩, p := 403553, hp := Block33792.hp403553, r := 377119, t := 175270, hrt := by decide, hc1 := Block33792.hc1403553, hpExp := Block33792.hpExp403553, ht := by decide },
  { original := ⟨33997, by norm_num⟩, p := 403591, hp := Block33792.hp403591, r := 7094, t := 261670, hrt := by decide, hc1 := Block33792.hc1403591, hpExp := Block33792.hpExp403591, ht := by decide },
  { original := ⟨33998, by norm_num⟩, p := 403591, hp := Block33792.hp403591, r := 71683, t := 151377, hrt := by decide, hc1 := Block33792.hc1403591, hpExp := Block33792.hpExp403591, ht := by decide },
  { original := ⟨33999, by norm_num⟩, p := 403591, hp := Block33792.hp403591, r := 343881, t := 394135, hrt := by decide, hc1 := Block33792.hc1403591, hpExp := Block33792.hpExp403591, ht := by decide },
  { original := ⟨34000, by norm_num⟩, p := 403607, hp := Block33792.hp403607, r := 290469, t := 221226, hrt := by decide, hc1 := Block33792.hc1403607, hpExp := Block33792.hpExp403607, ht := by decide },
  { original := ⟨34001, by norm_num⟩, p := 403607, hp := Block33792.hp403607, r := 336963, t := 104705, hrt := by decide, hc1 := Block33792.hc1403607, hpExp := Block33792.hpExp403607, ht := by decide },
  { original := ⟨34002, by norm_num⟩, p := 403607, hp := Block33792.hp403607, r := 348472, t := 77676, hrt := by decide, hc1 := Block33792.hc1403607, hpExp := Block33792.hpExp403607, ht := by decide },
  { original := ⟨34003, by norm_num⟩, p := 403661, hp := Block33792.hp403661, r := 243697, t := 339478, hrt := by decide, hc1 := Block33792.hc1403661, hpExp := Block33792.hpExp403661, ht := by decide },
  { original := ⟨34004, by norm_num⟩, p := 403679, hp := Block33792.hp403679, r := 243376, t := 65395, hrt := by decide, hc1 := Block33792.hc1403679, hpExp := Block33792.hpExp403679, ht := by decide },
  { original := ⟨34005, by norm_num⟩, p := 403681, hp := Block33792.hp403681, r := 372862, t := 134796, hrt := by decide, hc1 := Block33792.hc1403681, hpExp := Block33792.hpExp403681, ht := by decide },
  { original := ⟨34006, by norm_num⟩, p := 403687, hp := Block33792.hp403687, r := 237260, t := 211088, hrt := by decide, hc1 := Block33792.hc1403687, hpExp := Block33792.hpExp403687, ht := by decide },
  { original := ⟨34007, by norm_num⟩, p := 403703, hp := Block33792.hp403703, r := 253163, t := 111527, hrt := by decide, hc1 := Block33792.hc1403703, hpExp := Block33792.hpExp403703, ht := by decide },
  { original := ⟨34008, by norm_num⟩, p := 403729, hp := Block33792.hp403729, r := 195694, t := 203795, hrt := by decide, hc1 := Block33792.hc1403729, hpExp := Block33792.hpExp403729, ht := by decide },
  { original := ⟨34009, by norm_num⟩, p := 403757, hp := Block33792.hp403757, r := 39775, t := 198937, hrt := by decide, hc1 := Block33792.hc1403757, hpExp := Block33792.hpExp403757, ht := by decide },
  { original := ⟨34010, by norm_num⟩, p := 403757, hp := Block33792.hp403757, r := 173607, t := 67835, hrt := by decide, hc1 := Block33792.hc1403757, hpExp := Block33792.hpExp403757, ht := by decide },
  { original := ⟨34011, by norm_num⟩, p := 403757, hp := Block33792.hp403757, r := 326586, t := 136985, hrt := by decide, hc1 := Block33792.hc1403757, hpExp := Block33792.hpExp403757, ht := by decide },
  { original := ⟨34012, by norm_num⟩, p := 403817, hp := Block33792.hp403817, r := 107145, t := 14101, hrt := by decide, hc1 := Block33792.hc1403817, hpExp := Block33792.hpExp403817, ht := by decide },
  { original := ⟨34013, by norm_num⟩, p := 403829, hp := Block33792.hp403829, r := 187209, t := 170053, hrt := by decide, hc1 := Block33792.hc1403829, hpExp := Block33792.hpExp403829, ht := by decide },
  { original := ⟨34014, by norm_num⟩, p := 403831, hp := Block33792.hp403831, r := 48418, t := 32138, hrt := by decide, hc1 := Block33792.hc1403831, hpExp := Block33792.hpExp403831, ht := by decide },
  { original := ⟨34015, by norm_num⟩, p := 403861, hp := Block33792.hp403861, r := 194848, t := 85408, hrt := by decide, hc1 := Block33792.hc1403861, hpExp := Block33792.hpExp403861, ht := by decide },
  { original := ⟨34016, by norm_num⟩, p := 403867, hp := Block33792.hp403867, r := 388944, t := 27390, hrt := by decide, hc1 := Block33792.hc1403867, hpExp := Block33792.hpExp403867, ht := by decide },
  { original := ⟨34017, by norm_num⟩, p := 403877, hp := Block33792.hp403877, r := 364199, t := 112105, hrt := by decide, hc1 := Block33792.hc1403877, hpExp := Block33792.hpExp403877, ht := by decide },
  { original := ⟨34018, by norm_num⟩, p := 403889, hp := Block33792.hp403889, r := 38497, t := 306807, hrt := by decide, hc1 := Block33792.hc1403889, hpExp := Block33792.hpExp403889, ht := by decide },
  { original := ⟨34019, by norm_num⟩, p := 403889, hp := Block33792.hp403889, r := 323953, t := 27814, hrt := by decide, hc1 := Block33792.hc1403889, hpExp := Block33792.hpExp403889, ht := by decide },
  { original := ⟨34020, by norm_num⟩, p := 403889, hp := Block33792.hp403889, r := 329290, t := 69268, hrt := by decide, hc1 := Block33792.hc1403889, hpExp := Block33792.hpExp403889, ht := by decide },
  { original := ⟨34021, by norm_num⟩, p := 403933, hp := Block33792.hp403933, r := 33402, t := 316957, hrt := by decide, hc1 := Block33792.hc1403933, hpExp := Block33792.hpExp403933, ht := by decide },
  { original := ⟨34022, by norm_num⟩, p := 403933, hp := Block33792.hp403933, r := 51841, t := 2846, hrt := by decide, hc1 := Block33792.hc1403933, hpExp := Block33792.hpExp403933, ht := by decide },
  { original := ⟨34023, by norm_num⟩, p := 403933, hp := Block33792.hp403933, r := 129705, t := 84130, hrt := by decide, hc1 := Block33792.hc1403933, hpExp := Block33792.hpExp403933, ht := by decide },
  { original := ⟨34024, by norm_num⟩, p := 403951, hp := Block33792.hp403951, r := 270876, t := 131188, hrt := by decide, hc1 := Block33792.hc1403951, hpExp := Block33792.hpExp403951, ht := by decide },
  { original := ⟨34025, by norm_num⟩, p := 403979, hp := Block33792.hp403979, r := 343501, t := 289807, hrt := by decide, hc1 := Block33792.hc1403979, hpExp := Block33792.hpExp403979, ht := by decide },
  { original := ⟨34026, by norm_num⟩, p := 403981, hp := Block33792.hp403981, r := 322602, t := 51645, hrt := by decide, hc1 := Block33792.hc1403981, hpExp := Block33792.hpExp403981, ht := by decide },
  { original := ⟨34027, by norm_num⟩, p := 404009, hp := Block33792.hp404009, r := 365263, t := 30017, hrt := by decide, hc1 := Block33792.hc1404009, hpExp := Block33792.hpExp404009, ht := by decide },
  { original := ⟨34028, by norm_num⟩, p := 404011, hp := Block33792.hp404011, r := 388760, t := 246299, hrt := by decide, hc1 := Block33792.hc1404011, hpExp := Block33792.hpExp404011, ht := by decide },
  { original := ⟨34029, by norm_num⟩, p := 404021, hp := Block33792.hp404021, r := 336726, t := 352079, hrt := by decide, hc1 := Block33792.hc1404021, hpExp := Block33792.hpExp404021, ht := by decide },
  { original := ⟨34030, by norm_num⟩, p := 404029, hp := Block33792.hp404029, r := 21032, t := 187219, hrt := by decide, hc1 := Block33792.hc1404029, hpExp := Block33792.hpExp404029, ht := by decide },
  { original := ⟨34031, by norm_num⟩, p := 404029, hp := Block33792.hp404029, r := 183102, t := 310960, hrt := by decide, hc1 := Block33792.hc1404029, hpExp := Block33792.hpExp404029, ht := by decide },
  { original := ⟨34032, by norm_num⟩, p := 404029, hp := Block33792.hp404029, r := 250061, t := 309879, hrt := by decide, hc1 := Block33792.hc1404029, hpExp := Block33792.hpExp404029, ht := by decide },
  { original := ⟨34033, by norm_num⟩, p := 404081, hp := Block33792.hp404081, r := 173218, t := 385842, hrt := by decide, hc1 := Block33792.hc1404081, hpExp := Block33792.hpExp404081, ht := by decide },
  { original := ⟨34034, by norm_num⟩, p := 404099, hp := Block33792.hp404099, r := 166043, t := 63736, hrt := by decide, hc1 := Block33792.hc1404099, hpExp := Block33792.hpExp404099, ht := by decide },
  { original := ⟨34035, by norm_num⟩, p := 404113, hp := Block33792.hp404113, r := 112062, t := 188803, hrt := by decide, hc1 := Block33792.hc1404113, hpExp := Block33792.hpExp404113, ht := by decide },
  { original := ⟨34036, by norm_num⟩, p := 404123, hp := Block33792.hp404123, r := 305824, t := 68563, hrt := by decide, hc1 := Block33792.hc1404123, hpExp := Block33792.hpExp404123, ht := by decide },
  { original := ⟨34037, by norm_num⟩, p := 404177, hp := Block33792.hp404177, r := 15809, t := 12754, hrt := by decide, hc1 := Block33792.hc1404177, hpExp := Block33792.hpExp404177, ht := by decide },
  { original := ⟨34038, by norm_num⟩, p := 404177, hp := Block33792.hp404177, r := 17538, t := 371334, hrt := by decide, hc1 := Block33792.hc1404177, hpExp := Block33792.hpExp404177, ht := by decide },
  { original := ⟨34039, by norm_num⟩, p := 404177, hp := Block33792.hp404177, r := 189365, t := 20089, hrt := by decide, hc1 := Block33792.hc1404177, hpExp := Block33792.hpExp404177, ht := by decide },
  { original := ⟨34040, by norm_num⟩, p := 404189, hp := Block33792.hp404189, r := 2088, t := 89861, hrt := by decide, hc1 := Block33792.hc1404189, hpExp := Block33792.hpExp404189, ht := by decide },
  { original := ⟨34041, by norm_num⟩, p := 404189, hp := Block33792.hp404189, r := 194539, t := 75100, hrt := by decide, hc1 := Block33792.hc1404189, hpExp := Block33792.hpExp404189, ht := by decide },
  { original := ⟨34042, by norm_num⟩, p := 404189, hp := Block33792.hp404189, r := 298014, t := 239228, hrt := by decide, hc1 := Block33792.hc1404189, hpExp := Block33792.hpExp404189, ht := by decide },
  { original := ⟨34043, by norm_num⟩, p := 404213, hp := Block33792.hp404213, r := 260297, t := 195136, hrt := by decide, hc1 := Block33792.hc1404213, hpExp := Block33792.hpExp404213, ht := by decide },
  { original := ⟨34044, by norm_num⟩, p := 404221, hp := Block33792.hp404221, r := 229804, t := 242289, hrt := by decide, hc1 := Block33792.hc1404221, hpExp := Block33792.hpExp404221, ht := by decide },
  { original := ⟨34045, by norm_num⟩, p := 404249, hp := Block33792.hp404249, r := 29053, t := 111413, hrt := by decide, hc1 := Block33792.hc1404249, hpExp := Block33792.hpExp404249, ht := by decide },
  { original := ⟨34046, by norm_num⟩, p := 404249, hp := Block33792.hp404249, r := 173897, t := 76980, hrt := by decide, hc1 := Block33792.hc1404249, hpExp := Block33792.hpExp404249, ht := by decide },
  { original := ⟨34047, by norm_num⟩, p := 404249, hp := Block33792.hp404249, r := 330736, t := 215856, hrt := by decide, hc1 := Block33792.hc1404249, hpExp := Block33792.hpExp404249, ht := by decide },
  { original := ⟨34048, by norm_num⟩, p := 404267, hp := Block33792.hp404267, r := 172279, t := 185420, hrt := by decide, hc1 := Block33792.hc1404267, hpExp := Block33792.hpExp404267, ht := by decide },
  { original := ⟨34049, by norm_num⟩, p := 404273, hp := Block33792.hp404273, r := 29373, t := 326345, hrt := by decide, hc1 := Block33792.hc1404273, hpExp := Block33792.hpExp404273, ht := by decide },
  { original := ⟨34050, by norm_num⟩, p := 404291, hp := Block33792.hp404291, r := 216155, t := 194620, hrt := by decide, hc1 := Block33792.hc1404291, hpExp := Block33792.hpExp404291, ht := by decide },
  { original := ⟨34051, by norm_num⟩, p := 404309, hp := Block33792.hp404309, r := 161969, t := 352512, hrt := by decide, hc1 := Block33792.hc1404309, hpExp := Block33792.hpExp404309, ht := by decide },
  { original := ⟨34052, by norm_num⟩, p := 404309, hp := Block33792.hp404309, r := 379984, t := 129135, hrt := by decide, hc1 := Block33792.hc1404309, hpExp := Block33792.hpExp404309, ht := by decide },
  { original := ⟨34053, by norm_num⟩, p := 404309, hp := Block33792.hp404309, r := 380911, t := 326971, hrt := by decide, hc1 := Block33792.hc1404309, hpExp := Block33792.hpExp404309, ht := by decide },
  { original := ⟨34054, by norm_num⟩, p := 404323, hp := Block33792.hp404323, r := 313543, t := 156268, hrt := by decide, hc1 := Block33792.hc1404323, hpExp := Block33792.hpExp404323, ht := by decide },
  { original := ⟨34055, by norm_num⟩, p := 404357, hp := Block33792.hp404357, r := 91515, t := 355659, hrt := by decide, hc1 := Block33792.hc1404357, hpExp := Block33792.hpExp404357, ht := by decide },
  { original := ⟨34056, by norm_num⟩, p := 404357, hp := Block33792.hp404357, r := 140681, t := 63911, hrt := by decide, hc1 := Block33792.hc1404357, hpExp := Block33792.hpExp404357, ht := by decide },
  { original := ⟨34057, by norm_num⟩, p := 404357, hp := Block33792.hp404357, r := 232129, t := 389144, hrt := by decide, hc1 := Block33792.hc1404357, hpExp := Block33792.hpExp404357, ht := by decide },
  { original := ⟨34058, by norm_num⟩, p := 404381, hp := Block33792.hp404381, r := 42853, t := 8801, hrt := by decide, hc1 := Block33792.hc1404381, hpExp := Block33792.hpExp404381, ht := by decide },
  { original := ⟨34059, by norm_num⟩, p := 404389, hp := Block33792.hp404389, r := 84762, t := 133908, hrt := by decide, hc1 := Block33792.hc1404389, hpExp := Block33792.hpExp404389, ht := by decide },
  { original := ⟨34060, by norm_num⟩, p := 404449, hp := Block33792.hp404449, r := 134208, t := 8991, hrt := by decide, hc1 := Block33792.hc1404449, hpExp := Block33792.hpExp404449, ht := by decide },
  { original := ⟨34061, by norm_num⟩, p := 404461, hp := Block33792.hp404461, r := 133098, t := 543, hrt := by decide, hc1 := Block33792.hc1404461, hpExp := Block33792.hpExp404461, ht := by decide },
  { original := ⟨34062, by norm_num⟩, p := 404489, hp := Block33792.hp404489, r := 22264, t := 210233, hrt := by decide, hc1 := Block33792.hc1404489, hpExp := Block33792.hpExp404489, ht := by decide },
  { original := ⟨34063, by norm_num⟩, p := 404489, hp := Block33792.hp404489, r := 57377, t := 145052, hrt := by decide, hc1 := Block33792.hc1404489, hpExp := Block33792.hpExp404489, ht := by decide },
  { original := ⟨34064, by norm_num⟩, p := 404489, hp := Block33792.hp404489, r := 178141, t := 49204, hrt := by decide, hc1 := Block33792.hc1404489, hpExp := Block33792.hpExp404489, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime33792 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert33792 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert33792_original : CertSeq 33792 cert33792 := by intro i; fin_cases i <;> rfl

theorem cert33792_rawRoot (i : Fin 256) : rawEval (cert33792 i).p (cert33792 i).r = 0 := by
  exact cert_rawRoot (cert33792 i)

@[simp] theorem prime33792_absNorm (i : Fin 256) :
    (prime33792 i).asIdeal.absNorm = (cert33792 i).p := by
  simp [prime33792]

@[simp] theorem prime33792_inertiaDeg (i : Fin 256) :
    (prime33792 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime33792]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert33792_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert33792_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime33792_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime33792_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
