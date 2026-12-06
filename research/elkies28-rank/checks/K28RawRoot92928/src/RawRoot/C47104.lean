import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block47104
theorem hp574477 : Nat.Prime 574477 := by norm_num
theorem hc1574477 : (K28Cubic.c1 : ZMod 574477) ≠ 0 := by decide
theorem hpExp574477 : ¬ 574477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574507 : Nat.Prime 574507 := by norm_num
theorem hc1574507 : (K28Cubic.c1 : ZMod 574507) ≠ 0 := by decide
theorem hpExp574507 : ¬ 574507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574529 : Nat.Prime 574529 := by norm_num
theorem hc1574529 : (K28Cubic.c1 : ZMod 574529) ≠ 0 := by decide
theorem hpExp574529 : ¬ 574529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574543 : Nat.Prime 574543 := by norm_num
theorem hc1574543 : (K28Cubic.c1 : ZMod 574543) ≠ 0 := by decide
theorem hpExp574543 : ¬ 574543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574547 : Nat.Prime 574547 := by norm_num
theorem hc1574547 : (K28Cubic.c1 : ZMod 574547) ≠ 0 := by decide
theorem hpExp574547 : ¬ 574547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574597 : Nat.Prime 574597 := by norm_num
theorem hc1574597 : (K28Cubic.c1 : ZMod 574597) ≠ 0 := by decide
theorem hpExp574597 : ¬ 574597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574619 : Nat.Prime 574619 := by norm_num
theorem hc1574619 : (K28Cubic.c1 : ZMod 574619) ≠ 0 := by decide
theorem hpExp574619 : ¬ 574619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574621 : Nat.Prime 574621 := by norm_num
theorem hc1574621 : (K28Cubic.c1 : ZMod 574621) ≠ 0 := by decide
theorem hpExp574621 : ¬ 574621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574657 : Nat.Prime 574657 := by norm_num
theorem hc1574657 : (K28Cubic.c1 : ZMod 574657) ≠ 0 := by decide
theorem hpExp574657 : ¬ 574657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574667 : Nat.Prime 574667 := by norm_num
theorem hc1574667 : (K28Cubic.c1 : ZMod 574667) ≠ 0 := by decide
theorem hpExp574667 : ¬ 574667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574687 : Nat.Prime 574687 := by norm_num
theorem hc1574687 : (K28Cubic.c1 : ZMod 574687) ≠ 0 := by decide
theorem hpExp574687 : ¬ 574687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574699 : Nat.Prime 574699 := by norm_num
theorem hc1574699 : (K28Cubic.c1 : ZMod 574699) ≠ 0 := by decide
theorem hpExp574699 : ¬ 574699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574711 : Nat.Prime 574711 := by norm_num
theorem hc1574711 : (K28Cubic.c1 : ZMod 574711) ≠ 0 := by decide
theorem hpExp574711 : ¬ 574711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574723 : Nat.Prime 574723 := by norm_num
theorem hc1574723 : (K28Cubic.c1 : ZMod 574723) ≠ 0 := by decide
theorem hpExp574723 : ¬ 574723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574727 : Nat.Prime 574727 := by norm_num
theorem hc1574727 : (K28Cubic.c1 : ZMod 574727) ≠ 0 := by decide
theorem hpExp574727 : ¬ 574727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574741 : Nat.Prime 574741 := by norm_num
theorem hc1574741 : (K28Cubic.c1 : ZMod 574741) ≠ 0 := by decide
theorem hpExp574741 : ¬ 574741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574789 : Nat.Prime 574789 := by norm_num
theorem hc1574789 : (K28Cubic.c1 : ZMod 574789) ≠ 0 := by decide
theorem hpExp574789 : ¬ 574789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574799 : Nat.Prime 574799 := by norm_num
theorem hc1574799 : (K28Cubic.c1 : ZMod 574799) ≠ 0 := by decide
theorem hpExp574799 : ¬ 574799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574817 : Nat.Prime 574817 := by norm_num
theorem hc1574817 : (K28Cubic.c1 : ZMod 574817) ≠ 0 := by decide
theorem hpExp574817 : ¬ 574817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574907 : Nat.Prime 574907 := by norm_num
theorem hc1574907 : (K28Cubic.c1 : ZMod 574907) ≠ 0 := by decide
theorem hpExp574907 : ¬ 574907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574913 : Nat.Prime 574913 := by norm_num
theorem hc1574913 : (K28Cubic.c1 : ZMod 574913) ≠ 0 := by decide
theorem hpExp574913 : ¬ 574913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574933 : Nat.Prime 574933 := by norm_num
theorem hc1574933 : (K28Cubic.c1 : ZMod 574933) ≠ 0 := by decide
theorem hpExp574933 : ¬ 574933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574939 : Nat.Prime 574939 := by norm_num
theorem hc1574939 : (K28Cubic.c1 : ZMod 574939) ≠ 0 := by decide
theorem hpExp574939 : ¬ 574939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574949 : Nat.Prime 574949 := by norm_num
theorem hc1574949 : (K28Cubic.c1 : ZMod 574949) ≠ 0 := by decide
theorem hpExp574949 : ¬ 574949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574963 : Nat.Prime 574963 := by norm_num
theorem hc1574963 : (K28Cubic.c1 : ZMod 574963) ≠ 0 := by decide
theorem hpExp574963 : ¬ 574963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574967 : Nat.Prime 574967 := by norm_num
theorem hc1574967 : (K28Cubic.c1 : ZMod 574967) ≠ 0 := by decide
theorem hpExp574967 : ¬ 574967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574969 : Nat.Prime 574969 := by norm_num
theorem hc1574969 : (K28Cubic.c1 : ZMod 574969) ≠ 0 := by decide
theorem hpExp574969 : ¬ 574969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575009 : Nat.Prime 575009 := by norm_num
theorem hc1575009 : (K28Cubic.c1 : ZMod 575009) ≠ 0 := by decide
theorem hpExp575009 : ¬ 575009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575033 : Nat.Prime 575033 := by norm_num
theorem hc1575033 : (K28Cubic.c1 : ZMod 575033) ≠ 0 := by decide
theorem hpExp575033 : ¬ 575033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575053 : Nat.Prime 575053 := by norm_num
theorem hc1575053 : (K28Cubic.c1 : ZMod 575053) ≠ 0 := by decide
theorem hpExp575053 : ¬ 575053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575063 : Nat.Prime 575063 := by norm_num
theorem hc1575063 : (K28Cubic.c1 : ZMod 575063) ≠ 0 := by decide
theorem hpExp575063 : ¬ 575063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575119 : Nat.Prime 575119 := by norm_num
theorem hc1575119 : (K28Cubic.c1 : ZMod 575119) ≠ 0 := by decide
theorem hpExp575119 : ¬ 575119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575123 : Nat.Prime 575123 := by norm_num
theorem hc1575123 : (K28Cubic.c1 : ZMod 575123) ≠ 0 := by decide
theorem hpExp575123 : ¬ 575123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575129 : Nat.Prime 575129 := by norm_num
theorem hc1575129 : (K28Cubic.c1 : ZMod 575129) ≠ 0 := by decide
theorem hpExp575129 : ¬ 575129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575137 : Nat.Prime 575137 := by norm_num
theorem hc1575137 : (K28Cubic.c1 : ZMod 575137) ≠ 0 := by decide
theorem hpExp575137 : ¬ 575137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575153 : Nat.Prime 575153 := by norm_num
theorem hc1575153 : (K28Cubic.c1 : ZMod 575153) ≠ 0 := by decide
theorem hpExp575153 : ¬ 575153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575173 : Nat.Prime 575173 := by norm_num
theorem hc1575173 : (K28Cubic.c1 : ZMod 575173) ≠ 0 := by decide
theorem hpExp575173 : ¬ 575173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575177 : Nat.Prime 575177 := by norm_num
theorem hc1575177 : (K28Cubic.c1 : ZMod 575177) ≠ 0 := by decide
theorem hpExp575177 : ¬ 575177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575219 : Nat.Prime 575219 := by norm_num
theorem hc1575219 : (K28Cubic.c1 : ZMod 575219) ≠ 0 := by decide
theorem hpExp575219 : ¬ 575219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575231 : Nat.Prime 575231 := by norm_num
theorem hc1575231 : (K28Cubic.c1 : ZMod 575231) ≠ 0 := by decide
theorem hpExp575231 : ¬ 575231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575243 : Nat.Prime 575243 := by norm_num
theorem hc1575243 : (K28Cubic.c1 : ZMod 575243) ≠ 0 := by decide
theorem hpExp575243 : ¬ 575243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575251 : Nat.Prime 575251 := by norm_num
theorem hc1575251 : (K28Cubic.c1 : ZMod 575251) ≠ 0 := by decide
theorem hpExp575251 : ¬ 575251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575257 : Nat.Prime 575257 := by norm_num
theorem hc1575257 : (K28Cubic.c1 : ZMod 575257) ≠ 0 := by decide
theorem hpExp575257 : ¬ 575257 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575257 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575303 : Nat.Prime 575303 := by norm_num
theorem hc1575303 : (K28Cubic.c1 : ZMod 575303) ≠ 0 := by decide
theorem hpExp575303 : ¬ 575303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575317 : Nat.Prime 575317 := by norm_num
theorem hc1575317 : (K28Cubic.c1 : ZMod 575317) ≠ 0 := by decide
theorem hpExp575317 : ¬ 575317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575359 : Nat.Prime 575359 := by norm_num
theorem hc1575359 : (K28Cubic.c1 : ZMod 575359) ≠ 0 := by decide
theorem hpExp575359 : ¬ 575359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575371 : Nat.Prime 575371 := by norm_num
theorem hc1575371 : (K28Cubic.c1 : ZMod 575371) ≠ 0 := by decide
theorem hpExp575371 : ¬ 575371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575401 : Nat.Prime 575401 := by norm_num
theorem hc1575401 : (K28Cubic.c1 : ZMod 575401) ≠ 0 := by decide
theorem hpExp575401 : ¬ 575401 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575401 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575429 : Nat.Prime 575429 := by norm_num
theorem hc1575429 : (K28Cubic.c1 : ZMod 575429) ≠ 0 := by decide
theorem hpExp575429 : ¬ 575429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575431 : Nat.Prime 575431 := by norm_num
theorem hc1575431 : (K28Cubic.c1 : ZMod 575431) ≠ 0 := by decide
theorem hpExp575431 : ¬ 575431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575513 : Nat.Prime 575513 := by norm_num
theorem hc1575513 : (K28Cubic.c1 : ZMod 575513) ≠ 0 := by decide
theorem hpExp575513 : ¬ 575513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575573 : Nat.Prime 575573 := by norm_num
theorem hc1575573 : (K28Cubic.c1 : ZMod 575573) ≠ 0 := by decide
theorem hpExp575573 : ¬ 575573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575581 : Nat.Prime 575581 := by norm_num
theorem hc1575581 : (K28Cubic.c1 : ZMod 575581) ≠ 0 := by decide
theorem hpExp575581 : ¬ 575581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575591 : Nat.Prime 575591 := by norm_num
theorem hc1575591 : (K28Cubic.c1 : ZMod 575591) ≠ 0 := by decide
theorem hpExp575591 : ¬ 575591 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575591 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575593 : Nat.Prime 575593 := by norm_num
theorem hc1575593 : (K28Cubic.c1 : ZMod 575593) ≠ 0 := by decide
theorem hpExp575593 : ¬ 575593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575611 : Nat.Prime 575611 := by norm_num
theorem hc1575611 : (K28Cubic.c1 : ZMod 575611) ≠ 0 := by decide
theorem hpExp575611 : ¬ 575611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575623 : Nat.Prime 575623 := by norm_num
theorem hc1575623 : (K28Cubic.c1 : ZMod 575623) ≠ 0 := by decide
theorem hpExp575623 : ¬ 575623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575647 : Nat.Prime 575647 := by norm_num
theorem hc1575647 : (K28Cubic.c1 : ZMod 575647) ≠ 0 := by decide
theorem hpExp575647 : ¬ 575647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575651 : Nat.Prime 575651 := by norm_num
theorem hc1575651 : (K28Cubic.c1 : ZMod 575651) ≠ 0 := by decide
theorem hpExp575651 : ¬ 575651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575669 : Nat.Prime 575669 := by norm_num
theorem hc1575669 : (K28Cubic.c1 : ZMod 575669) ≠ 0 := by decide
theorem hpExp575669 : ¬ 575669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575677 : Nat.Prime 575677 := by norm_num
theorem hc1575677 : (K28Cubic.c1 : ZMod 575677) ≠ 0 := by decide
theorem hpExp575677 : ¬ 575677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575689 : Nat.Prime 575689 := by norm_num
theorem hc1575689 : (K28Cubic.c1 : ZMod 575689) ≠ 0 := by decide
theorem hpExp575689 : ¬ 575689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575699 : Nat.Prime 575699 := by norm_num
theorem hc1575699 : (K28Cubic.c1 : ZMod 575699) ≠ 0 := by decide
theorem hpExp575699 : ¬ 575699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575711 : Nat.Prime 575711 := by norm_num
theorem hc1575711 : (K28Cubic.c1 : ZMod 575711) ≠ 0 := by decide
theorem hpExp575711 : ¬ 575711 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575711 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575747 : Nat.Prime 575747 := by norm_num
theorem hc1575747 : (K28Cubic.c1 : ZMod 575747) ≠ 0 := by decide
theorem hpExp575747 : ¬ 575747 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575747 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575753 : Nat.Prime 575753 := by norm_num
theorem hc1575753 : (K28Cubic.c1 : ZMod 575753) ≠ 0 := by decide
theorem hpExp575753 : ¬ 575753 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575753 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575777 : Nat.Prime 575777 := by norm_num
theorem hc1575777 : (K28Cubic.c1 : ZMod 575777) ≠ 0 := by decide
theorem hpExp575777 : ¬ 575777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575791 : Nat.Prime 575791 := by norm_num
theorem hc1575791 : (K28Cubic.c1 : ZMod 575791) ≠ 0 := by decide
theorem hpExp575791 : ¬ 575791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575821 : Nat.Prime 575821 := by norm_num
theorem hc1575821 : (K28Cubic.c1 : ZMod 575821) ≠ 0 := by decide
theorem hpExp575821 : ¬ 575821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575837 : Nat.Prime 575837 := by norm_num
theorem hc1575837 : (K28Cubic.c1 : ZMod 575837) ≠ 0 := by decide
theorem hpExp575837 : ¬ 575837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575849 : Nat.Prime 575849 := by norm_num
theorem hc1575849 : (K28Cubic.c1 : ZMod 575849) ≠ 0 := by decide
theorem hpExp575849 : ¬ 575849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575857 : Nat.Prime 575857 := by norm_num
theorem hc1575857 : (K28Cubic.c1 : ZMod 575857) ≠ 0 := by decide
theorem hpExp575857 : ¬ 575857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575867 : Nat.Prime 575867 := by norm_num
theorem hc1575867 : (K28Cubic.c1 : ZMod 575867) ≠ 0 := by decide
theorem hpExp575867 : ¬ 575867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575893 : Nat.Prime 575893 := by norm_num
theorem hc1575893 : (K28Cubic.c1 : ZMod 575893) ≠ 0 := by decide
theorem hpExp575893 : ¬ 575893 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575893 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575903 : Nat.Prime 575903 := by norm_num
theorem hc1575903 : (K28Cubic.c1 : ZMod 575903) ≠ 0 := by decide
theorem hpExp575903 : ¬ 575903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575923 : Nat.Prime 575923 := by norm_num
theorem hc1575923 : (K28Cubic.c1 : ZMod 575923) ≠ 0 := by decide
theorem hpExp575923 : ¬ 575923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575941 : Nat.Prime 575941 := by norm_num
theorem hc1575941 : (K28Cubic.c1 : ZMod 575941) ≠ 0 := by decide
theorem hpExp575941 : ¬ 575941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575957 : Nat.Prime 575957 := by norm_num
theorem hc1575957 : (K28Cubic.c1 : ZMod 575957) ≠ 0 := by decide
theorem hpExp575957 : ¬ 575957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575959 : Nat.Prime 575959 := by norm_num
theorem hc1575959 : (K28Cubic.c1 : ZMod 575959) ≠ 0 := by decide
theorem hpExp575959 : ¬ 575959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp575987 : Nat.Prime 575987 := by norm_num
theorem hc1575987 : (K28Cubic.c1 : ZMod 575987) ≠ 0 := by decide
theorem hpExp575987 : ¬ 575987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 575987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576001 : Nat.Prime 576001 := by norm_num
theorem hc1576001 : (K28Cubic.c1 : ZMod 576001) ≠ 0 := by decide
theorem hpExp576001 : ¬ 576001 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576001 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576019 : Nat.Prime 576019 := by norm_num
theorem hc1576019 : (K28Cubic.c1 : ZMod 576019) ≠ 0 := by decide
theorem hpExp576019 : ¬ 576019 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576019 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576049 : Nat.Prime 576049 := by norm_num
theorem hc1576049 : (K28Cubic.c1 : ZMod 576049) ≠ 0 := by decide
theorem hpExp576049 : ¬ 576049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576089 : Nat.Prime 576089 := by norm_num
theorem hc1576089 : (K28Cubic.c1 : ZMod 576089) ≠ 0 := by decide
theorem hpExp576089 : ¬ 576089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576101 : Nat.Prime 576101 := by norm_num
theorem hc1576101 : (K28Cubic.c1 : ZMod 576101) ≠ 0 := by decide
theorem hpExp576101 : ¬ 576101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576119 : Nat.Prime 576119 := by norm_num
theorem hc1576119 : (K28Cubic.c1 : ZMod 576119) ≠ 0 := by decide
theorem hpExp576119 : ¬ 576119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576131 : Nat.Prime 576131 := by norm_num
theorem hc1576131 : (K28Cubic.c1 : ZMod 576131) ≠ 0 := by decide
theorem hpExp576131 : ¬ 576131 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576131 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576161 : Nat.Prime 576161 := by norm_num
theorem hc1576161 : (K28Cubic.c1 : ZMod 576161) ≠ 0 := by decide
theorem hpExp576161 : ¬ 576161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576167 : Nat.Prime 576167 := by norm_num
theorem hc1576167 : (K28Cubic.c1 : ZMod 576167) ≠ 0 := by decide
theorem hpExp576167 : ¬ 576167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576193 : Nat.Prime 576193 := by norm_num
theorem hc1576193 : (K28Cubic.c1 : ZMod 576193) ≠ 0 := by decide
theorem hpExp576193 : ¬ 576193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576203 : Nat.Prime 576203 := by norm_num
theorem hc1576203 : (K28Cubic.c1 : ZMod 576203) ≠ 0 := by decide
theorem hpExp576203 : ¬ 576203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576299 : Nat.Prime 576299 := by norm_num
theorem hc1576299 : (K28Cubic.c1 : ZMod 576299) ≠ 0 := by decide
theorem hpExp576299 : ¬ 576299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576319 : Nat.Prime 576319 := by norm_num
theorem hc1576319 : (K28Cubic.c1 : ZMod 576319) ≠ 0 := by decide
theorem hpExp576319 : ¬ 576319 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576319 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576341 : Nat.Prime 576341 := by norm_num
theorem hc1576341 : (K28Cubic.c1 : ZMod 576341) ≠ 0 := by decide
theorem hpExp576341 : ¬ 576341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576377 : Nat.Prime 576377 := by norm_num
theorem hc1576377 : (K28Cubic.c1 : ZMod 576377) ≠ 0 := by decide
theorem hpExp576377 : ¬ 576377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576379 : Nat.Prime 576379 := by norm_num
theorem hc1576379 : (K28Cubic.c1 : ZMod 576379) ≠ 0 := by decide
theorem hpExp576379 : ¬ 576379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576391 : Nat.Prime 576391 := by norm_num
theorem hc1576391 : (K28Cubic.c1 : ZMod 576391) ≠ 0 := by decide
theorem hpExp576391 : ¬ 576391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576427 : Nat.Prime 576427 := by norm_num
theorem hc1576427 : (K28Cubic.c1 : ZMod 576427) ≠ 0 := by decide
theorem hpExp576427 : ¬ 576427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576431 : Nat.Prime 576431 := by norm_num
theorem hc1576431 : (K28Cubic.c1 : ZMod 576431) ≠ 0 := by decide
theorem hpExp576431 : ¬ 576431 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576431 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576461 : Nat.Prime 576461 := by norm_num
theorem hc1576461 : (K28Cubic.c1 : ZMod 576461) ≠ 0 := by decide
theorem hpExp576461 : ¬ 576461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576469 : Nat.Prime 576469 := by norm_num
theorem hc1576469 : (K28Cubic.c1 : ZMod 576469) ≠ 0 := by decide
theorem hpExp576469 : ¬ 576469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576473 : Nat.Prime 576473 := by norm_num
theorem hc1576473 : (K28Cubic.c1 : ZMod 576473) ≠ 0 := by decide
theorem hpExp576473 : ¬ 576473 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576473 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576509 : Nat.Prime 576509 := by norm_num
theorem hc1576509 : (K28Cubic.c1 : ZMod 576509) ≠ 0 := by decide
theorem hpExp576509 : ¬ 576509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576533 : Nat.Prime 576533 := by norm_num
theorem hc1576533 : (K28Cubic.c1 : ZMod 576533) ≠ 0 := by decide
theorem hpExp576533 : ¬ 576533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576539 : Nat.Prime 576539 := by norm_num
theorem hc1576539 : (K28Cubic.c1 : ZMod 576539) ≠ 0 := by decide
theorem hpExp576539 : ¬ 576539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576553 : Nat.Prime 576553 := by norm_num
theorem hc1576553 : (K28Cubic.c1 : ZMod 576553) ≠ 0 := by decide
theorem hpExp576553 : ¬ 576553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576577 : Nat.Prime 576577 := by norm_num
theorem hc1576577 : (K28Cubic.c1 : ZMod 576577) ≠ 0 := by decide
theorem hpExp576577 : ¬ 576577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576637 : Nat.Prime 576637 := by norm_num
theorem hc1576637 : (K28Cubic.c1 : ZMod 576637) ≠ 0 := by decide
theorem hpExp576637 : ¬ 576637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576659 : Nat.Prime 576659 := by norm_num
theorem hc1576659 : (K28Cubic.c1 : ZMod 576659) ≠ 0 := by decide
theorem hpExp576659 : ¬ 576659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576671 : Nat.Prime 576671 := by norm_num
theorem hc1576671 : (K28Cubic.c1 : ZMod 576671) ≠ 0 := by decide
theorem hpExp576671 : ¬ 576671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576677 : Nat.Prime 576677 := by norm_num
theorem hc1576677 : (K28Cubic.c1 : ZMod 576677) ≠ 0 := by decide
theorem hpExp576677 : ¬ 576677 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576677 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576683 : Nat.Prime 576683 := by norm_num
theorem hc1576683 : (K28Cubic.c1 : ZMod 576683) ≠ 0 := by decide
theorem hpExp576683 : ¬ 576683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576689 : Nat.Prime 576689 := by norm_num
theorem hc1576689 : (K28Cubic.c1 : ZMod 576689) ≠ 0 := by decide
theorem hpExp576689 : ¬ 576689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576701 : Nat.Prime 576701 := by norm_num
theorem hc1576701 : (K28Cubic.c1 : ZMod 576701) ≠ 0 := by decide
theorem hpExp576701 : ¬ 576701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576727 : Nat.Prime 576727 := by norm_num
theorem hc1576727 : (K28Cubic.c1 : ZMod 576727) ≠ 0 := by decide
theorem hpExp576727 : ¬ 576727 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576727 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576739 : Nat.Prime 576739 := by norm_num
theorem hc1576739 : (K28Cubic.c1 : ZMod 576739) ≠ 0 := by decide
theorem hpExp576739 : ¬ 576739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576757 : Nat.Prime 576757 := by norm_num
theorem hc1576757 : (K28Cubic.c1 : ZMod 576757) ≠ 0 := by decide
theorem hpExp576757 : ¬ 576757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576769 : Nat.Prime 576769 := by norm_num
theorem hc1576769 : (K28Cubic.c1 : ZMod 576769) ≠ 0 := by decide
theorem hpExp576769 : ¬ 576769 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576769 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576787 : Nat.Prime 576787 := by norm_num
theorem hc1576787 : (K28Cubic.c1 : ZMod 576787) ≠ 0 := by decide
theorem hpExp576787 : ¬ 576787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576791 : Nat.Prime 576791 := by norm_num
theorem hc1576791 : (K28Cubic.c1 : ZMod 576791) ≠ 0 := by decide
theorem hpExp576791 : ¬ 576791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576881 : Nat.Prime 576881 := by norm_num
theorem hc1576881 : (K28Cubic.c1 : ZMod 576881) ≠ 0 := by decide
theorem hpExp576881 : ¬ 576881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576889 : Nat.Prime 576889 := by norm_num
theorem hc1576889 : (K28Cubic.c1 : ZMod 576889) ≠ 0 := by decide
theorem hpExp576889 : ¬ 576889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576899 : Nat.Prime 576899 := by norm_num
theorem hc1576899 : (K28Cubic.c1 : ZMod 576899) ≠ 0 := by decide
theorem hpExp576899 : ¬ 576899 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576899 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576943 : Nat.Prime 576943 := by norm_num
theorem hc1576943 : (K28Cubic.c1 : ZMod 576943) ≠ 0 := by decide
theorem hpExp576943 : ¬ 576943 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576943 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp576949 : Nat.Prime 576949 := by norm_num
theorem hc1576949 : (K28Cubic.c1 : ZMod 576949) ≠ 0 := by decide
theorem hpExp576949 : ¬ 576949 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 576949 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577007 : Nat.Prime 577007 := by norm_num
theorem hc1577007 : (K28Cubic.c1 : ZMod 577007) ≠ 0 := by decide
theorem hpExp577007 : ¬ 577007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577033 : Nat.Prime 577033 := by norm_num
theorem hc1577033 : (K28Cubic.c1 : ZMod 577033) ≠ 0 := by decide
theorem hpExp577033 : ¬ 577033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577043 : Nat.Prime 577043 := by norm_num
theorem hc1577043 : (K28Cubic.c1 : ZMod 577043) ≠ 0 := by decide
theorem hpExp577043 : ¬ 577043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577063 : Nat.Prime 577063 := by norm_num
theorem hc1577063 : (K28Cubic.c1 : ZMod 577063) ≠ 0 := by decide
theorem hpExp577063 : ¬ 577063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577067 : Nat.Prime 577067 := by norm_num
theorem hc1577067 : (K28Cubic.c1 : ZMod 577067) ≠ 0 := by decide
theorem hpExp577067 : ¬ 577067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577069 : Nat.Prime 577069 := by norm_num
theorem hc1577069 : (K28Cubic.c1 : ZMod 577069) ≠ 0 := by decide
theorem hpExp577069 : ¬ 577069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577081 : Nat.Prime 577081 := by norm_num
theorem hc1577081 : (K28Cubic.c1 : ZMod 577081) ≠ 0 := by decide
theorem hpExp577081 : ¬ 577081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577097 : Nat.Prime 577097 := by norm_num
theorem hc1577097 : (K28Cubic.c1 : ZMod 577097) ≠ 0 := by decide
theorem hpExp577097 : ¬ 577097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577111 : Nat.Prime 577111 := by norm_num
theorem hc1577111 : (K28Cubic.c1 : ZMod 577111) ≠ 0 := by decide
theorem hpExp577111 : ¬ 577111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577123 : Nat.Prime 577123 := by norm_num
theorem hc1577123 : (K28Cubic.c1 : ZMod 577123) ≠ 0 := by decide
theorem hpExp577123 : ¬ 577123 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577123 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577147 : Nat.Prime 577147 := by norm_num
theorem hc1577147 : (K28Cubic.c1 : ZMod 577147) ≠ 0 := by decide
theorem hpExp577147 : ¬ 577147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577151 : Nat.Prime 577151 := by norm_num
theorem hc1577151 : (K28Cubic.c1 : ZMod 577151) ≠ 0 := by decide
theorem hpExp577151 : ¬ 577151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577193 : Nat.Prime 577193 := by norm_num
theorem hc1577193 : (K28Cubic.c1 : ZMod 577193) ≠ 0 := by decide
theorem hpExp577193 : ¬ 577193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577219 : Nat.Prime 577219 := by norm_num
theorem hc1577219 : (K28Cubic.c1 : ZMod 577219) ≠ 0 := by decide
theorem hpExp577219 : ¬ 577219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577259 : Nat.Prime 577259 := by norm_num
theorem hc1577259 : (K28Cubic.c1 : ZMod 577259) ≠ 0 := by decide
theorem hpExp577259 : ¬ 577259 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577259 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577271 : Nat.Prime 577271 := by norm_num
theorem hc1577271 : (K28Cubic.c1 : ZMod 577271) ≠ 0 := by decide
theorem hpExp577271 : ¬ 577271 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577271 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577279 : Nat.Prime 577279 := by norm_num
theorem hc1577279 : (K28Cubic.c1 : ZMod 577279) ≠ 0 := by decide
theorem hpExp577279 : ¬ 577279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577307 : Nat.Prime 577307 := by norm_num
theorem hc1577307 : (K28Cubic.c1 : ZMod 577307) ≠ 0 := by decide
theorem hpExp577307 : ¬ 577307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577327 : Nat.Prime 577327 := by norm_num
theorem hc1577327 : (K28Cubic.c1 : ZMod 577327) ≠ 0 := by decide
theorem hpExp577327 : ¬ 577327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577331 : Nat.Prime 577331 := by norm_num
theorem hc1577331 : (K28Cubic.c1 : ZMod 577331) ≠ 0 := by decide
theorem hpExp577331 : ¬ 577331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577349 : Nat.Prime 577349 := by norm_num
theorem hc1577349 : (K28Cubic.c1 : ZMod 577349) ≠ 0 := by decide
theorem hpExp577349 : ¬ 577349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577363 : Nat.Prime 577363 := by norm_num
theorem hc1577363 : (K28Cubic.c1 : ZMod 577363) ≠ 0 := by decide
theorem hpExp577363 : ¬ 577363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577387 : Nat.Prime 577387 := by norm_num
theorem hc1577387 : (K28Cubic.c1 : ZMod 577387) ≠ 0 := by decide
theorem hpExp577387 : ¬ 577387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577427 : Nat.Prime 577427 := by norm_num
theorem hc1577427 : (K28Cubic.c1 : ZMod 577427) ≠ 0 := by decide
theorem hpExp577427 : ¬ 577427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577457 : Nat.Prime 577457 := by norm_num
theorem hc1577457 : (K28Cubic.c1 : ZMod 577457) ≠ 0 := by decide
theorem hpExp577457 : ¬ 577457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577463 : Nat.Prime 577463 := by norm_num
theorem hc1577463 : (K28Cubic.c1 : ZMod 577463) ≠ 0 := by decide
theorem hpExp577463 : ¬ 577463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577471 : Nat.Prime 577471 := by norm_num
theorem hc1577471 : (K28Cubic.c1 : ZMod 577471) ≠ 0 := by decide
theorem hpExp577471 : ¬ 577471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577483 : Nat.Prime 577483 := by norm_num
theorem hc1577483 : (K28Cubic.c1 : ZMod 577483) ≠ 0 := by decide
theorem hpExp577483 : ¬ 577483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577517 : Nat.Prime 577517 := by norm_num
theorem hc1577517 : (K28Cubic.c1 : ZMod 577517) ≠ 0 := by decide
theorem hpExp577517 : ¬ 577517 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577517 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577523 : Nat.Prime 577523 := by norm_num
theorem hc1577523 : (K28Cubic.c1 : ZMod 577523) ≠ 0 := by decide
theorem hpExp577523 : ¬ 577523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577529 : Nat.Prime 577529 := by norm_num
theorem hc1577529 : (K28Cubic.c1 : ZMod 577529) ≠ 0 := by decide
theorem hpExp577529 : ¬ 577529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577537 : Nat.Prime 577537 := by norm_num
theorem hc1577537 : (K28Cubic.c1 : ZMod 577537) ≠ 0 := by decide
theorem hpExp577537 : ¬ 577537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577573 : Nat.Prime 577573 := by norm_num
theorem hc1577573 : (K28Cubic.c1 : ZMod 577573) ≠ 0 := by decide
theorem hpExp577573 : ¬ 577573 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577573 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577601 : Nat.Prime 577601 := by norm_num
theorem hc1577601 : (K28Cubic.c1 : ZMod 577601) ≠ 0 := by decide
theorem hpExp577601 : ¬ 577601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577627 : Nat.Prime 577627 := by norm_num
theorem hc1577627 : (K28Cubic.c1 : ZMod 577627) ≠ 0 := by decide
theorem hpExp577627 : ¬ 577627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577637 : Nat.Prime 577637 := by norm_num
theorem hc1577637 : (K28Cubic.c1 : ZMod 577637) ≠ 0 := by decide
theorem hpExp577637 : ¬ 577637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577639 : Nat.Prime 577639 := by norm_num
theorem hc1577639 : (K28Cubic.c1 : ZMod 577639) ≠ 0 := by decide
theorem hpExp577639 : ¬ 577639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577667 : Nat.Prime 577667 := by norm_num
theorem hc1577667 : (K28Cubic.c1 : ZMod 577667) ≠ 0 := by decide
theorem hpExp577667 : ¬ 577667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577721 : Nat.Prime 577721 := by norm_num
theorem hc1577721 : (K28Cubic.c1 : ZMod 577721) ≠ 0 := by decide
theorem hpExp577721 : ¬ 577721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577739 : Nat.Prime 577739 := by norm_num
theorem hc1577739 : (K28Cubic.c1 : ZMod 577739) ≠ 0 := by decide
theorem hpExp577739 : ¬ 577739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577751 : Nat.Prime 577751 := by norm_num
theorem hc1577751 : (K28Cubic.c1 : ZMod 577751) ≠ 0 := by decide
theorem hpExp577751 : ¬ 577751 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577751 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577781 : Nat.Prime 577781 := by norm_num
theorem hc1577781 : (K28Cubic.c1 : ZMod 577781) ≠ 0 := by decide
theorem hpExp577781 : ¬ 577781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577831 : Nat.Prime 577831 := by norm_num
theorem hc1577831 : (K28Cubic.c1 : ZMod 577831) ≠ 0 := by decide
theorem hpExp577831 : ¬ 577831 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577831 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577873 : Nat.Prime 577873 := by norm_num
theorem hc1577873 : (K28Cubic.c1 : ZMod 577873) ≠ 0 := by decide
theorem hpExp577873 : ¬ 577873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp577879 : Nat.Prime 577879 := by norm_num
theorem hc1577879 : (K28Cubic.c1 : ZMod 577879) ≠ 0 := by decide
theorem hpExp577879 : ¬ 577879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 577879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block47104

/-- Raw-root certificates 47104 through 47359; original columns are stored explicitly. -/
def cert47104 : Fin 256 → RootCert := ![
  { original := ⟨47121, by norm_num⟩, p := 574477, hp := Block47104.hp574477, r := 394145, t := 135728, hrt := by decide, hc1 := Block47104.hc1574477, hpExp := Block47104.hpExp574477, ht := by decide },
  { original := ⟨47122, by norm_num⟩, p := 574507, hp := Block47104.hp574507, r := 45918, t := 566638, hrt := by decide, hc1 := Block47104.hc1574507, hpExp := Block47104.hpExp574507, ht := by decide },
  { original := ⟨47123, by norm_num⟩, p := 574507, hp := Block47104.hp574507, r := 165693, t := 466636, hrt := by decide, hc1 := Block47104.hc1574507, hpExp := Block47104.hpExp574507, ht := by decide },
  { original := ⟨47124, by norm_num⟩, p := 574507, hp := Block47104.hp574507, r := 285084, t := 115740, hrt := by decide, hc1 := Block47104.hc1574507, hpExp := Block47104.hpExp574507, ht := by decide },
  { original := ⟨47125, by norm_num⟩, p := 574529, hp := Block47104.hp574529, r := 552444, t := 86955, hrt := by decide, hc1 := Block47104.hc1574529, hpExp := Block47104.hpExp574529, ht := by decide },
  { original := ⟨47126, by norm_num⟩, p := 574543, hp := Block47104.hp574543, r := 459049, t := 223359, hrt := by decide, hc1 := Block47104.hc1574543, hpExp := Block47104.hpExp574543, ht := by decide },
  { original := ⟨47127, by norm_num⟩, p := 574547, hp := Block47104.hp574547, r := 212536, t := 244858, hrt := by decide, hc1 := Block47104.hc1574547, hpExp := Block47104.hpExp574547, ht := by decide },
  { original := ⟨47128, by norm_num⟩, p := 574597, hp := Block47104.hp574597, r := 322445, t := 312882, hrt := by decide, hc1 := Block47104.hc1574597, hpExp := Block47104.hpExp574597, ht := by decide },
  { original := ⟨47129, by norm_num⟩, p := 574619, hp := Block47104.hp574619, r := 379191, t := 573630, hrt := by decide, hc1 := Block47104.hc1574619, hpExp := Block47104.hpExp574619, ht := by decide },
  { original := ⟨47130, by norm_num⟩, p := 574621, hp := Block47104.hp574621, r := 136403, t := 565172, hrt := by decide, hc1 := Block47104.hc1574621, hpExp := Block47104.hpExp574621, ht := by decide },
  { original := ⟨47131, by norm_num⟩, p := 574657, hp := Block47104.hp574657, r := 461753, t := 422867, hrt := by decide, hc1 := Block47104.hc1574657, hpExp := Block47104.hpExp574657, ht := by decide },
  { original := ⟨47132, by norm_num⟩, p := 574657, hp := Block47104.hp574657, r := 556031, t := 381369, hrt := by decide, hc1 := Block47104.hc1574657, hpExp := Block47104.hpExp574657, ht := by decide },
  { original := ⟨47133, by norm_num⟩, p := 574657, hp := Block47104.hp574657, r := 567717, t := 345078, hrt := by decide, hc1 := Block47104.hc1574657, hpExp := Block47104.hpExp574657, ht := by decide },
  { original := ⟨47134, by norm_num⟩, p := 574667, hp := Block47104.hp574667, r := 248788, t := 243219, hrt := by decide, hc1 := Block47104.hc1574667, hpExp := Block47104.hpExp574667, ht := by decide },
  { original := ⟨47135, by norm_num⟩, p := 574687, hp := Block47104.hp574687, r := 45991, t := 125408, hrt := by decide, hc1 := Block47104.hc1574687, hpExp := Block47104.hpExp574687, ht := by decide },
  { original := ⟨47136, by norm_num⟩, p := 574699, hp := Block47104.hp574699, r := 110217, t := 532644, hrt := by decide, hc1 := Block47104.hc1574699, hpExp := Block47104.hpExp574699, ht := by decide },
  { original := ⟨47137, by norm_num⟩, p := 574699, hp := Block47104.hp574699, r := 209814, t := 161810, hrt := by decide, hc1 := Block47104.hc1574699, hpExp := Block47104.hpExp574699, ht := by decide },
  { original := ⟨47138, by norm_num⟩, p := 574699, hp := Block47104.hp574699, r := 218987, t := 454944, hrt := by decide, hc1 := Block47104.hc1574699, hpExp := Block47104.hpExp574699, ht := by decide },
  { original := ⟨47139, by norm_num⟩, p := 574711, hp := Block47104.hp574711, r := 39135, t := 27494, hrt := by decide, hc1 := Block47104.hc1574711, hpExp := Block47104.hpExp574711, ht := by decide },
  { original := ⟨47140, by norm_num⟩, p := 574723, hp := Block47104.hp574723, r := 322550, t := 205441, hrt := by decide, hc1 := Block47104.hc1574723, hpExp := Block47104.hpExp574723, ht := by decide },
  { original := ⟨47141, by norm_num⟩, p := 574727, hp := Block47104.hp574727, r := 347748, t := 542117, hrt := by decide, hc1 := Block47104.hc1574727, hpExp := Block47104.hpExp574727, ht := by decide },
  { original := ⟨47142, by norm_num⟩, p := 574741, hp := Block47104.hp574741, r := 503145, t := 257842, hrt := by decide, hc1 := Block47104.hc1574741, hpExp := Block47104.hpExp574741, ht := by decide },
  { original := ⟨47143, by norm_num⟩, p := 574789, hp := Block47104.hp574789, r := 321474, t := 424919, hrt := by decide, hc1 := Block47104.hc1574789, hpExp := Block47104.hpExp574789, ht := by decide },
  { original := ⟨47144, by norm_num⟩, p := 574789, hp := Block47104.hp574789, r := 393547, t := 472595, hrt := by decide, hc1 := Block47104.hc1574789, hpExp := Block47104.hpExp574789, ht := by decide },
  { original := ⟨47145, by norm_num⟩, p := 574789, hp := Block47104.hp574789, r := 523350, t := 252064, hrt := by decide, hc1 := Block47104.hc1574789, hpExp := Block47104.hpExp574789, ht := by decide },
  { original := ⟨47146, by norm_num⟩, p := 574799, hp := Block47104.hp574799, r := 282816, t := 6004, hrt := by decide, hc1 := Block47104.hc1574799, hpExp := Block47104.hpExp574799, ht := by decide },
  { original := ⟨47147, by norm_num⟩, p := 574817, hp := Block47104.hp574817, r := 131402, t := 293014, hrt := by decide, hc1 := Block47104.hc1574817, hpExp := Block47104.hpExp574817, ht := by decide },
  { original := ⟨47148, by norm_num⟩, p := 574817, hp := Block47104.hp574817, r := 199043, t := 334657, hrt := by decide, hc1 := Block47104.hc1574817, hpExp := Block47104.hpExp574817, ht := by decide },
  { original := ⟨47149, by norm_num⟩, p := 574817, hp := Block47104.hp574817, r := 376901, t := 521963, hrt := by decide, hc1 := Block47104.hc1574817, hpExp := Block47104.hpExp574817, ht := by decide },
  { original := ⟨47150, by norm_num⟩, p := 574907, hp := Block47104.hp574907, r := 263405, t := 451105, hrt := by decide, hc1 := Block47104.hc1574907, hpExp := Block47104.hpExp574907, ht := by decide },
  { original := ⟨47151, by norm_num⟩, p := 574907, hp := Block47104.hp574907, r := 388704, t := 343895, hrt := by decide, hc1 := Block47104.hc1574907, hpExp := Block47104.hpExp574907, ht := by decide },
  { original := ⟨47152, by norm_num⟩, p := 574907, hp := Block47104.hp574907, r := 562947, t := 354814, hrt := by decide, hc1 := Block47104.hc1574907, hpExp := Block47104.hpExp574907, ht := by decide },
  { original := ⟨47153, by norm_num⟩, p := 574913, hp := Block47104.hp574913, r := 118035, t := 493092, hrt := by decide, hc1 := Block47104.hc1574913, hpExp := Block47104.hpExp574913, ht := by decide },
  { original := ⟨47154, by norm_num⟩, p := 574933, hp := Block47104.hp574933, r := 201439, t := 1818, hrt := by decide, hc1 := Block47104.hc1574933, hpExp := Block47104.hpExp574933, ht := by decide },
  { original := ⟨47155, by norm_num⟩, p := 574939, hp := Block47104.hp574939, r := 158869, t := 281019, hrt := by decide, hc1 := Block47104.hc1574939, hpExp := Block47104.hpExp574939, ht := by decide },
  { original := ⟨47156, by norm_num⟩, p := 574949, hp := Block47104.hp574949, r := 290847, t := 373816, hrt := by decide, hc1 := Block47104.hc1574949, hpExp := Block47104.hpExp574949, ht := by decide },
  { original := ⟨47157, by norm_num⟩, p := 574963, hp := Block47104.hp574963, r := 39084, t := 382060, hrt := by decide, hc1 := Block47104.hc1574963, hpExp := Block47104.hpExp574963, ht := by decide },
  { original := ⟨47158, by norm_num⟩, p := 574963, hp := Block47104.hp574963, r := 180689, t := 44194, hrt := by decide, hc1 := Block47104.hc1574963, hpExp := Block47104.hpExp574963, ht := by decide },
  { original := ⟨47159, by norm_num⟩, p := 574963, hp := Block47104.hp574963, r := 225051, t := 148709, hrt := by decide, hc1 := Block47104.hc1574963, hpExp := Block47104.hpExp574963, ht := by decide },
  { original := ⟨47160, by norm_num⟩, p := 574967, hp := Block47104.hp574967, r := 352043, t := 548218, hrt := by decide, hc1 := Block47104.hc1574967, hpExp := Block47104.hpExp574967, ht := by decide },
  { original := ⟨47161, by norm_num⟩, p := 574969, hp := Block47104.hp574969, r := 243945, t := 169255, hrt := by decide, hc1 := Block47104.hc1574969, hpExp := Block47104.hpExp574969, ht := by decide },
  { original := ⟨47162, by norm_num⟩, p := 575009, hp := Block47104.hp575009, r := 510800, t := 113595, hrt := by decide, hc1 := Block47104.hc1575009, hpExp := Block47104.hpExp575009, ht := by decide },
  { original := ⟨47163, by norm_num⟩, p := 575033, hp := Block47104.hp575033, r := 297291, t := 4031, hrt := by decide, hc1 := Block47104.hc1575033, hpExp := Block47104.hpExp575033, ht := by decide },
  { original := ⟨47164, by norm_num⟩, p := 575053, hp := Block47104.hp575053, r := 420828, t := 27983, hrt := by decide, hc1 := Block47104.hc1575053, hpExp := Block47104.hpExp575053, ht := by decide },
  { original := ⟨47165, by norm_num⟩, p := 575053, hp := Block47104.hp575053, r := 473695, t := 13180, hrt := by decide, hc1 := Block47104.hc1575053, hpExp := Block47104.hpExp575053, ht := by decide },
  { original := ⟨47166, by norm_num⟩, p := 575053, hp := Block47104.hp575053, r := 482862, t := 533890, hrt := by decide, hc1 := Block47104.hc1575053, hpExp := Block47104.hpExp575053, ht := by decide },
  { original := ⟨47167, by norm_num⟩, p := 575063, hp := Block47104.hp575063, r := 504117, t := 543255, hrt := by decide, hc1 := Block47104.hc1575063, hpExp := Block47104.hpExp575063, ht := by decide },
  { original := ⟨47168, by norm_num⟩, p := 575119, hp := Block47104.hp575119, r := 40139, t := 574814, hrt := by decide, hc1 := Block47104.hc1575119, hpExp := Block47104.hpExp575119, ht := by decide },
  { original := ⟨47169, by norm_num⟩, p := 575123, hp := Block47104.hp575123, r := 292656, t := 88263, hrt := by decide, hc1 := Block47104.hc1575123, hpExp := Block47104.hpExp575123, ht := by decide },
  { original := ⟨47170, by norm_num⟩, p := 575129, hp := Block47104.hp575129, r := 54289, t := 72661, hrt := by decide, hc1 := Block47104.hc1575129, hpExp := Block47104.hpExp575129, ht := by decide },
  { original := ⟨47171, by norm_num⟩, p := 575129, hp := Block47104.hp575129, r := 151806, t := 334942, hrt := by decide, hc1 := Block47104.hc1575129, hpExp := Block47104.hpExp575129, ht := by decide },
  { original := ⟨47172, by norm_num⟩, p := 575129, hp := Block47104.hp575129, r := 288335, t := 167526, hrt := by decide, hc1 := Block47104.hc1575129, hpExp := Block47104.hpExp575129, ht := by decide },
  { original := ⟨47173, by norm_num⟩, p := 575137, hp := Block47104.hp575137, r := 38048, t := 22247, hrt := by decide, hc1 := Block47104.hc1575137, hpExp := Block47104.hpExp575137, ht := by decide },
  { original := ⟨47174, by norm_num⟩, p := 575153, hp := Block47104.hp575153, r := 531519, t := 106021, hrt := by decide, hc1 := Block47104.hc1575153, hpExp := Block47104.hpExp575153, ht := by decide },
  { original := ⟨47175, by norm_num⟩, p := 575173, hp := Block47104.hp575173, r := 27596, t := 455137, hrt := by decide, hc1 := Block47104.hc1575173, hpExp := Block47104.hpExp575173, ht := by decide },
  { original := ⟨47176, by norm_num⟩, p := 575173, hp := Block47104.hp575173, r := 210363, t := 126969, hrt := by decide, hc1 := Block47104.hc1575173, hpExp := Block47104.hpExp575173, ht := by decide },
  { original := ⟨47177, by norm_num⟩, p := 575173, hp := Block47104.hp575173, r := 395717, t := 568240, hrt := by decide, hc1 := Block47104.hc1575173, hpExp := Block47104.hpExp575173, ht := by decide },
  { original := ⟨47178, by norm_num⟩, p := 575177, hp := Block47104.hp575177, r := 304248, t := 391237, hrt := by decide, hc1 := Block47104.hc1575177, hpExp := Block47104.hpExp575177, ht := by decide },
  { original := ⟨47179, by norm_num⟩, p := 575177, hp := Block47104.hp575177, r := 496830, t := 206818, hrt := by decide, hc1 := Block47104.hc1575177, hpExp := Block47104.hpExp575177, ht := by decide },
  { original := ⟨47180, by norm_num⟩, p := 575177, hp := Block47104.hp575177, r := 554717, t := 552299, hrt := by decide, hc1 := Block47104.hc1575177, hpExp := Block47104.hpExp575177, ht := by decide },
  { original := ⟨47181, by norm_num⟩, p := 575219, hp := Block47104.hp575219, r := 5673, t := 358201, hrt := by decide, hc1 := Block47104.hc1575219, hpExp := Block47104.hpExp575219, ht := by decide },
  { original := ⟨47182, by norm_num⟩, p := 575231, hp := Block47104.hp575231, r := 194597, t := 425788, hrt := by decide, hc1 := Block47104.hc1575231, hpExp := Block47104.hpExp575231, ht := by decide },
  { original := ⟨47183, by norm_num⟩, p := 575243, hp := Block47104.hp575243, r := 470555, t := 34605, hrt := by decide, hc1 := Block47104.hc1575243, hpExp := Block47104.hpExp575243, ht := by decide },
  { original := ⟨47184, by norm_num⟩, p := 575251, hp := Block47104.hp575251, r := 56705, t := 297170, hrt := by decide, hc1 := Block47104.hc1575251, hpExp := Block47104.hpExp575251, ht := by decide },
  { original := ⟨47185, by norm_num⟩, p := 575257, hp := Block47104.hp575257, r := 467352, t := 112471, hrt := by decide, hc1 := Block47104.hc1575257, hpExp := Block47104.hpExp575257, ht := by decide },
  { original := ⟨47186, by norm_num⟩, p := 575257, hp := Block47104.hp575257, r := 519391, t := 475749, hrt := by decide, hc1 := Block47104.hc1575257, hpExp := Block47104.hpExp575257, ht := by decide },
  { original := ⟨47187, by norm_num⟩, p := 575257, hp := Block47104.hp575257, r := 560325, t := 562294, hrt := by decide, hc1 := Block47104.hc1575257, hpExp := Block47104.hpExp575257, ht := by decide },
  { original := ⟨47188, by norm_num⟩, p := 575303, hp := Block47104.hp575303, r := 429498, t := 171037, hrt := by decide, hc1 := Block47104.hc1575303, hpExp := Block47104.hpExp575303, ht := by decide },
  { original := ⟨47189, by norm_num⟩, p := 575317, hp := Block47104.hp575317, r := 536882, t := 286945, hrt := by decide, hc1 := Block47104.hc1575317, hpExp := Block47104.hpExp575317, ht := by decide },
  { original := ⟨47190, by norm_num⟩, p := 575359, hp := Block47104.hp575359, r := 14383, t := 453970, hrt := by decide, hc1 := Block47104.hc1575359, hpExp := Block47104.hpExp575359, ht := by decide },
  { original := ⟨47191, by norm_num⟩, p := 575371, hp := Block47104.hp575371, r := 254892, t := 47332, hrt := by decide, hc1 := Block47104.hc1575371, hpExp := Block47104.hpExp575371, ht := by decide },
  { original := ⟨47192, by norm_num⟩, p := 575401, hp := Block47104.hp575401, r := 520910, t := 567948, hrt := by decide, hc1 := Block47104.hc1575401, hpExp := Block47104.hpExp575401, ht := by decide },
  { original := ⟨47193, by norm_num⟩, p := 575429, hp := Block47104.hp575429, r := 487451, t := 467160, hrt := by decide, hc1 := Block47104.hc1575429, hpExp := Block47104.hpExp575429, ht := by decide },
  { original := ⟨47194, by norm_num⟩, p := 575431, hp := Block47104.hp575431, r := 126730, t := 375503, hrt := by decide, hc1 := Block47104.hc1575431, hpExp := Block47104.hpExp575431, ht := by decide },
  { original := ⟨47195, by norm_num⟩, p := 575513, hp := Block47104.hp575513, r := 139668, t := 205575, hrt := by decide, hc1 := Block47104.hc1575513, hpExp := Block47104.hpExp575513, ht := by decide },
  { original := ⟨47196, by norm_num⟩, p := 575513, hp := Block47104.hp575513, r := 255338, t := 526536, hrt := by decide, hc1 := Block47104.hc1575513, hpExp := Block47104.hpExp575513, ht := by decide },
  { original := ⟨47197, by norm_num⟩, p := 575513, hp := Block47104.hp575513, r := 311065, t := 418915, hrt := by decide, hc1 := Block47104.hc1575513, hpExp := Block47104.hpExp575513, ht := by decide },
  { original := ⟨47198, by norm_num⟩, p := 575573, hp := Block47104.hp575573, r := 17996, t := 181724, hrt := by decide, hc1 := Block47104.hc1575573, hpExp := Block47104.hpExp575573, ht := by decide },
  { original := ⟨47199, by norm_num⟩, p := 575573, hp := Block47104.hp575573, r := 26529, t := 322671, hrt := by decide, hc1 := Block47104.hc1575573, hpExp := Block47104.hpExp575573, ht := by decide },
  { original := ⟨47200, by norm_num⟩, p := 575573, hp := Block47104.hp575573, r := 501823, t := 71178, hrt := by decide, hc1 := Block47104.hc1575573, hpExp := Block47104.hpExp575573, ht := by decide },
  { original := ⟨47201, by norm_num⟩, p := 575581, hp := Block47104.hp575581, r := 462773, t := 546516, hrt := by decide, hc1 := Block47104.hc1575581, hpExp := Block47104.hpExp575581, ht := by decide },
  { original := ⟨47202, by norm_num⟩, p := 575591, hp := Block47104.hp575591, r := 414710, t := 512513, hrt := by decide, hc1 := Block47104.hc1575591, hpExp := Block47104.hpExp575591, ht := by decide },
  { original := ⟨47203, by norm_num⟩, p := 575593, hp := Block47104.hp575593, r := 529317, t := 409433, hrt := by decide, hc1 := Block47104.hc1575593, hpExp := Block47104.hpExp575593, ht := by decide },
  { original := ⟨47204, by norm_num⟩, p := 575611, hp := Block47104.hp575611, r := 89920, t := 57628, hrt := by decide, hc1 := Block47104.hc1575611, hpExp := Block47104.hpExp575611, ht := by decide },
  { original := ⟨47205, by norm_num⟩, p := 575623, hp := Block47104.hp575623, r := 100412, t := 379939, hrt := by decide, hc1 := Block47104.hc1575623, hpExp := Block47104.hpExp575623, ht := by decide },
  { original := ⟨47206, by norm_num⟩, p := 575623, hp := Block47104.hp575623, r := 163347, t := 485547, hrt := by decide, hc1 := Block47104.hc1575623, hpExp := Block47104.hpExp575623, ht := by decide },
  { original := ⟨47207, by norm_num⟩, p := 575623, hp := Block47104.hp575623, r := 340466, t := 285760, hrt := by decide, hc1 := Block47104.hc1575623, hpExp := Block47104.hpExp575623, ht := by decide },
  { original := ⟨47208, by norm_num⟩, p := 575647, hp := Block47104.hp575647, r := 269758, t := 331944, hrt := by decide, hc1 := Block47104.hc1575647, hpExp := Block47104.hpExp575647, ht := by decide },
  { original := ⟨47209, by norm_num⟩, p := 575647, hp := Block47104.hp575647, r := 411094, t := 498102, hrt := by decide, hc1 := Block47104.hc1575647, hpExp := Block47104.hpExp575647, ht := by decide },
  { original := ⟨47210, by norm_num⟩, p := 575647, hp := Block47104.hp575647, r := 531802, t := 321248, hrt := by decide, hc1 := Block47104.hc1575647, hpExp := Block47104.hpExp575647, ht := by decide },
  { original := ⟨47211, by norm_num⟩, p := 575651, hp := Block47104.hp575651, r := 166027, t := 385155, hrt := by decide, hc1 := Block47104.hc1575651, hpExp := Block47104.hpExp575651, ht := by decide },
  { original := ⟨47212, by norm_num⟩, p := 575651, hp := Block47104.hp575651, r := 253787, t := 356271, hrt := by decide, hc1 := Block47104.hc1575651, hpExp := Block47104.hpExp575651, ht := by decide },
  { original := ⟨47213, by norm_num⟩, p := 575651, hp := Block47104.hp575651, r := 438092, t := 409876, hrt := by decide, hc1 := Block47104.hc1575651, hpExp := Block47104.hpExp575651, ht := by decide },
  { original := ⟨47214, by norm_num⟩, p := 575669, hp := Block47104.hp575669, r := 77031, t := 484434, hrt := by decide, hc1 := Block47104.hc1575669, hpExp := Block47104.hpExp575669, ht := by decide },
  { original := ⟨47215, by norm_num⟩, p := 575669, hp := Block47104.hp575669, r := 165130, t := 168361, hrt := by decide, hc1 := Block47104.hc1575669, hpExp := Block47104.hpExp575669, ht := by decide },
  { original := ⟨47216, by norm_num⟩, p := 575669, hp := Block47104.hp575669, r := 501330, t := 498543, hrt := by decide, hc1 := Block47104.hc1575669, hpExp := Block47104.hpExp575669, ht := by decide },
  { original := ⟨47217, by norm_num⟩, p := 575677, hp := Block47104.hp575677, r := 514554, t := 194721, hrt := by decide, hc1 := Block47104.hc1575677, hpExp := Block47104.hpExp575677, ht := by decide },
  { original := ⟨47218, by norm_num⟩, p := 575689, hp := Block47104.hp575689, r := 410214, t := 175861, hrt := by decide, hc1 := Block47104.hc1575689, hpExp := Block47104.hpExp575689, ht := by decide },
  { original := ⟨47219, by norm_num⟩, p := 575699, hp := Block47104.hp575699, r := 26434, t := 285328, hrt := by decide, hc1 := Block47104.hc1575699, hpExp := Block47104.hpExp575699, ht := by decide },
  { original := ⟨47220, by norm_num⟩, p := 575699, hp := Block47104.hp575699, r := 488690, t := 281821, hrt := by decide, hc1 := Block47104.hc1575699, hpExp := Block47104.hpExp575699, ht := by decide },
  { original := ⟨47221, by norm_num⟩, p := 575699, hp := Block47104.hp575699, r := 540930, t := 8550, hrt := by decide, hc1 := Block47104.hc1575699, hpExp := Block47104.hpExp575699, ht := by decide },
  { original := ⟨47222, by norm_num⟩, p := 575711, hp := Block47104.hp575711, r := 173754, t := 162463, hrt := by decide, hc1 := Block47104.hc1575711, hpExp := Block47104.hpExp575711, ht := by decide },
  { original := ⟨47223, by norm_num⟩, p := 575747, hp := Block47104.hp575747, r := 75247, t := 509611, hrt := by decide, hc1 := Block47104.hc1575747, hpExp := Block47104.hpExp575747, ht := by decide },
  { original := ⟨47224, by norm_num⟩, p := 575747, hp := Block47104.hp575747, r := 86181, t := 568479, hrt := by decide, hc1 := Block47104.hc1575747, hpExp := Block47104.hpExp575747, ht := by decide },
  { original := ⟨47225, by norm_num⟩, p := 575747, hp := Block47104.hp575747, r := 369732, t := 73404, hrt := by decide, hc1 := Block47104.hc1575747, hpExp := Block47104.hpExp575747, ht := by decide },
  { original := ⟨47226, by norm_num⟩, p := 575753, hp := Block47104.hp575753, r := 101295, t := 157956, hrt := by decide, hc1 := Block47104.hc1575753, hpExp := Block47104.hpExp575753, ht := by decide },
  { original := ⟨47227, by norm_num⟩, p := 575777, hp := Block47104.hp575777, r := 331908, t := 394129, hrt := by decide, hc1 := Block47104.hc1575777, hpExp := Block47104.hpExp575777, ht := by decide },
  { original := ⟨47228, by norm_num⟩, p := 575791, hp := Block47104.hp575791, r := 483822, t := 431999, hrt := by decide, hc1 := Block47104.hc1575791, hpExp := Block47104.hpExp575791, ht := by decide },
  { original := ⟨47229, by norm_num⟩, p := 575821, hp := Block47104.hp575821, r := 20697, t := 531986, hrt := by decide, hc1 := Block47104.hc1575821, hpExp := Block47104.hpExp575821, ht := by decide },
  { original := ⟨47230, by norm_num⟩, p := 575821, hp := Block47104.hp575821, r := 258986, t := 337621, hrt := by decide, hc1 := Block47104.hc1575821, hpExp := Block47104.hpExp575821, ht := by decide },
  { original := ⟨47231, by norm_num⟩, p := 575821, hp := Block47104.hp575821, r := 422739, t := 282035, hrt := by decide, hc1 := Block47104.hc1575821, hpExp := Block47104.hpExp575821, ht := by decide },
  { original := ⟨47232, by norm_num⟩, p := 575837, hp := Block47104.hp575837, r := 38055, t := 405489, hrt := by decide, hc1 := Block47104.hc1575837, hpExp := Block47104.hpExp575837, ht := by decide },
  { original := ⟨47233, by norm_num⟩, p := 575837, hp := Block47104.hp575837, r := 124505, t := 530603, hrt := by decide, hc1 := Block47104.hc1575837, hpExp := Block47104.hpExp575837, ht := by decide },
  { original := ⟨47234, by norm_num⟩, p := 575837, hp := Block47104.hp575837, r := 347110, t := 215582, hrt := by decide, hc1 := Block47104.hc1575837, hpExp := Block47104.hpExp575837, ht := by decide },
  { original := ⟨47235, by norm_num⟩, p := 575849, hp := Block47104.hp575849, r := 331440, t := 328583, hrt := by decide, hc1 := Block47104.hc1575849, hpExp := Block47104.hpExp575849, ht := by decide },
  { original := ⟨47236, by norm_num⟩, p := 575857, hp := Block47104.hp575857, r := 294505, t := 103855, hrt := by decide, hc1 := Block47104.hc1575857, hpExp := Block47104.hpExp575857, ht := by decide },
  { original := ⟨47237, by norm_num⟩, p := 575867, hp := Block47104.hp575867, r := 65365, t := 549949, hrt := by decide, hc1 := Block47104.hc1575867, hpExp := Block47104.hpExp575867, ht := by decide },
  { original := ⟨47238, by norm_num⟩, p := 575867, hp := Block47104.hp575867, r := 313788, t := 469770, hrt := by decide, hc1 := Block47104.hc1575867, hpExp := Block47104.hpExp575867, ht := by decide },
  { original := ⟨47239, by norm_num⟩, p := 575867, hp := Block47104.hp575867, r := 434572, t := 132015, hrt := by decide, hc1 := Block47104.hc1575867, hpExp := Block47104.hpExp575867, ht := by decide },
  { original := ⟨47240, by norm_num⟩, p := 575893, hp := Block47104.hp575893, r := 393357, t := 126972, hrt := by decide, hc1 := Block47104.hc1575893, hpExp := Block47104.hpExp575893, ht := by decide },
  { original := ⟨47241, by norm_num⟩, p := 575903, hp := Block47104.hp575903, r := 210645, t := 209436, hrt := by decide, hc1 := Block47104.hc1575903, hpExp := Block47104.hpExp575903, ht := by decide },
  { original := ⟨47242, by norm_num⟩, p := 575903, hp := Block47104.hp575903, r := 245486, t := 5217, hrt := by decide, hc1 := Block47104.hc1575903, hpExp := Block47104.hpExp575903, ht := by decide },
  { original := ⟨47243, by norm_num⟩, p := 575903, hp := Block47104.hp575903, r := 391853, t := 361250, hrt := by decide, hc1 := Block47104.hc1575903, hpExp := Block47104.hpExp575903, ht := by decide },
  { original := ⟨47244, by norm_num⟩, p := 575923, hp := Block47104.hp575923, r := 517461, t := 363238, hrt := by decide, hc1 := Block47104.hc1575923, hpExp := Block47104.hpExp575923, ht := by decide },
  { original := ⟨47245, by norm_num⟩, p := 575941, hp := Block47104.hp575941, r := 344324, t := 162855, hrt := by decide, hc1 := Block47104.hc1575941, hpExp := Block47104.hpExp575941, ht := by decide },
  { original := ⟨47246, by norm_num⟩, p := 575957, hp := Block47104.hp575957, r := 420044, t := 447391, hrt := by decide, hc1 := Block47104.hc1575957, hpExp := Block47104.hpExp575957, ht := by decide },
  { original := ⟨47247, by norm_num⟩, p := 575959, hp := Block47104.hp575959, r := 23441, t := 295844, hrt := by decide, hc1 := Block47104.hc1575959, hpExp := Block47104.hpExp575959, ht := by decide },
  { original := ⟨47248, by norm_num⟩, p := 575987, hp := Block47104.hp575987, r := 44257, t := 513871, hrt := by decide, hc1 := Block47104.hc1575987, hpExp := Block47104.hpExp575987, ht := by decide },
  { original := ⟨47249, by norm_num⟩, p := 575987, hp := Block47104.hp575987, r := 411108, t := 427243, hrt := by decide, hc1 := Block47104.hc1575987, hpExp := Block47104.hpExp575987, ht := by decide },
  { original := ⟨47250, by norm_num⟩, p := 575987, hp := Block47104.hp575987, r := 525744, t := 210860, hrt := by decide, hc1 := Block47104.hc1575987, hpExp := Block47104.hpExp575987, ht := by decide },
  { original := ⟨47251, by norm_num⟩, p := 576001, hp := Block47104.hp576001, r := 107263, t := 392360, hrt := by decide, hc1 := Block47104.hc1576001, hpExp := Block47104.hpExp576001, ht := by decide },
  { original := ⟨47252, by norm_num⟩, p := 576019, hp := Block47104.hp576019, r := 83261, t := 194464, hrt := by decide, hc1 := Block47104.hc1576019, hpExp := Block47104.hpExp576019, ht := by decide },
  { original := ⟨47253, by norm_num⟩, p := 576019, hp := Block47104.hp576019, r := 241372, t := 3372, hrt := by decide, hc1 := Block47104.hc1576019, hpExp := Block47104.hpExp576019, ht := by decide },
  { original := ⟨47254, by norm_num⟩, p := 576019, hp := Block47104.hp576019, r := 258534, t := 378183, hrt := by decide, hc1 := Block47104.hc1576019, hpExp := Block47104.hpExp576019, ht := by decide },
  { original := ⟨47255, by norm_num⟩, p := 576049, hp := Block47104.hp576049, r := 178038, t := 459135, hrt := by decide, hc1 := Block47104.hc1576049, hpExp := Block47104.hpExp576049, ht := by decide },
  { original := ⟨47256, by norm_num⟩, p := 576089, hp := Block47104.hp576089, r := 414764, t := 384724, hrt := by decide, hc1 := Block47104.hc1576089, hpExp := Block47104.hpExp576089, ht := by decide },
  { original := ⟨47257, by norm_num⟩, p := 576101, hp := Block47104.hp576101, r := 546810, t := 410260, hrt := by decide, hc1 := Block47104.hc1576101, hpExp := Block47104.hpExp576101, ht := by decide },
  { original := ⟨47258, by norm_num⟩, p := 576119, hp := Block47104.hp576119, r := 271751, t := 445029, hrt := by decide, hc1 := Block47104.hc1576119, hpExp := Block47104.hpExp576119, ht := by decide },
  { original := ⟨47259, by norm_num⟩, p := 576131, hp := Block47104.hp576131, r := 317582, t := 474265, hrt := by decide, hc1 := Block47104.hc1576131, hpExp := Block47104.hpExp576131, ht := by decide },
  { original := ⟨47260, by norm_num⟩, p := 576161, hp := Block47104.hp576161, r := 502848, t := 192023, hrt := by decide, hc1 := Block47104.hc1576161, hpExp := Block47104.hpExp576161, ht := by decide },
  { original := ⟨47261, by norm_num⟩, p := 576167, hp := Block47104.hp576167, r := 121119, t := 542083, hrt := by decide, hc1 := Block47104.hc1576167, hpExp := Block47104.hpExp576167, ht := by decide },
  { original := ⟨47262, by norm_num⟩, p := 576167, hp := Block47104.hp576167, r := 222390, t := 171345, hrt := by decide, hc1 := Block47104.hc1576167, hpExp := Block47104.hpExp576167, ht := by decide },
  { original := ⟨47263, by norm_num⟩, p := 576167, hp := Block47104.hp576167, r := 305483, t := 438906, hrt := by decide, hc1 := Block47104.hc1576167, hpExp := Block47104.hpExp576167, ht := by decide },
  { original := ⟨47264, by norm_num⟩, p := 576193, hp := Block47104.hp576193, r := 25755, t := 31251, hrt := by decide, hc1 := Block47104.hc1576193, hpExp := Block47104.hpExp576193, ht := by decide },
  { original := ⟨47265, by norm_num⟩, p := 576203, hp := Block47104.hp576203, r := 562050, t := 269766, hrt := by decide, hc1 := Block47104.hc1576203, hpExp := Block47104.hpExp576203, ht := by decide },
  { original := ⟨47266, by norm_num⟩, p := 576299, hp := Block47104.hp576299, r := 213618, t := 46575, hrt := by decide, hc1 := Block47104.hc1576299, hpExp := Block47104.hpExp576299, ht := by decide },
  { original := ⟨47267, by norm_num⟩, p := 576319, hp := Block47104.hp576319, r := 296872, t := 105457, hrt := by decide, hc1 := Block47104.hc1576319, hpExp := Block47104.hpExp576319, ht := by decide },
  { original := ⟨47268, by norm_num⟩, p := 576341, hp := Block47104.hp576341, r := 87438, t := 217637, hrt := by decide, hc1 := Block47104.hc1576341, hpExp := Block47104.hpExp576341, ht := by decide },
  { original := ⟨47269, by norm_num⟩, p := 576377, hp := Block47104.hp576377, r := 49410, t := 128472, hrt := by decide, hc1 := Block47104.hc1576377, hpExp := Block47104.hpExp576377, ht := by decide },
  { original := ⟨47270, by norm_num⟩, p := 576379, hp := Block47104.hp576379, r := 25654, t := 476715, hrt := by decide, hc1 := Block47104.hc1576379, hpExp := Block47104.hpExp576379, ht := by decide },
  { original := ⟨47271, by norm_num⟩, p := 576391, hp := Block47104.hp576391, r := 183551, t := 158635, hrt := by decide, hc1 := Block47104.hc1576391, hpExp := Block47104.hpExp576391, ht := by decide },
  { original := ⟨47272, by norm_num⟩, p := 576391, hp := Block47104.hp576391, r := 268949, t := 263406, hrt := by decide, hc1 := Block47104.hc1576391, hpExp := Block47104.hpExp576391, ht := by decide },
  { original := ⟨47273, by norm_num⟩, p := 576391, hp := Block47104.hp576391, r := 464114, t := 154350, hrt := by decide, hc1 := Block47104.hc1576391, hpExp := Block47104.hpExp576391, ht := by decide },
  { original := ⟨47274, by norm_num⟩, p := 576427, hp := Block47104.hp576427, r := 112464, t := 221556, hrt := by decide, hc1 := Block47104.hc1576427, hpExp := Block47104.hpExp576427, ht := by decide },
  { original := ⟨47275, by norm_num⟩, p := 576431, hp := Block47104.hp576431, r := 70881, t := 123572, hrt := by decide, hc1 := Block47104.hc1576431, hpExp := Block47104.hpExp576431, ht := by decide },
  { original := ⟨47276, by norm_num⟩, p := 576461, hp := Block47104.hp576461, r := 164212, t := 420527, hrt := by decide, hc1 := Block47104.hc1576461, hpExp := Block47104.hpExp576461, ht := by decide },
  { original := ⟨47277, by norm_num⟩, p := 576469, hp := Block47104.hp576469, r := 152041, t := 415572, hrt := by decide, hc1 := Block47104.hc1576469, hpExp := Block47104.hpExp576469, ht := by decide },
  { original := ⟨47278, by norm_num⟩, p := 576469, hp := Block47104.hp576469, r := 180852, t := 510049, hrt := by decide, hc1 := Block47104.hc1576469, hpExp := Block47104.hpExp576469, ht := by decide },
  { original := ⟨47279, by norm_num⟩, p := 576469, hp := Block47104.hp576469, r := 206952, t := 227317, hrt := by decide, hc1 := Block47104.hc1576469, hpExp := Block47104.hpExp576469, ht := by decide },
  { original := ⟨47280, by norm_num⟩, p := 576473, hp := Block47104.hp576473, r := 472093, t := 156434, hrt := by decide, hc1 := Block47104.hc1576473, hpExp := Block47104.hpExp576473, ht := by decide },
  { original := ⟨47281, by norm_num⟩, p := 576509, hp := Block47104.hp576509, r := 174590, t := 554273, hrt := by decide, hc1 := Block47104.hc1576509, hpExp := Block47104.hpExp576509, ht := by decide },
  { original := ⟨47282, by norm_num⟩, p := 576509, hp := Block47104.hp576509, r := 175900, t := 132572, hrt := by decide, hc1 := Block47104.hc1576509, hpExp := Block47104.hpExp576509, ht := by decide },
  { original := ⟨47283, by norm_num⟩, p := 576509, hp := Block47104.hp576509, r := 569485, t := 466173, hrt := by decide, hc1 := Block47104.hc1576509, hpExp := Block47104.hpExp576509, ht := by decide },
  { original := ⟨47284, by norm_num⟩, p := 576533, hp := Block47104.hp576533, r := 313632, t := 398347, hrt := by decide, hc1 := Block47104.hc1576533, hpExp := Block47104.hpExp576533, ht := by decide },
  { original := ⟨47285, by norm_num⟩, p := 576539, hp := Block47104.hp576539, r := 19952, t := 273326, hrt := by decide, hc1 := Block47104.hc1576539, hpExp := Block47104.hpExp576539, ht := by decide },
  { original := ⟨47286, by norm_num⟩, p := 576553, hp := Block47104.hp576553, r := 15541, t := 107792, hrt := by decide, hc1 := Block47104.hc1576553, hpExp := Block47104.hpExp576553, ht := by decide },
  { original := ⟨47287, by norm_num⟩, p := 576577, hp := Block47104.hp576577, r := 401367, t := 228591, hrt := by decide, hc1 := Block47104.hc1576577, hpExp := Block47104.hpExp576577, ht := by decide },
  { original := ⟨47288, by norm_num⟩, p := 576637, hp := Block47104.hp576637, r := 265059, t := 425206, hrt := by decide, hc1 := Block47104.hc1576637, hpExp := Block47104.hpExp576637, ht := by decide },
  { original := ⟨47289, by norm_num⟩, p := 576637, hp := Block47104.hp576637, r := 377099, t := 509575, hrt := by decide, hc1 := Block47104.hc1576637, hpExp := Block47104.hpExp576637, ht := by decide },
  { original := ⟨47290, by norm_num⟩, p := 576637, hp := Block47104.hp576637, r := 378562, t := 218493, hrt := by decide, hc1 := Block47104.hc1576637, hpExp := Block47104.hpExp576637, ht := by decide },
  { original := ⟨47291, by norm_num⟩, p := 576659, hp := Block47104.hp576659, r := 445488, t := 518046, hrt := by decide, hc1 := Block47104.hc1576659, hpExp := Block47104.hpExp576659, ht := by decide },
  { original := ⟨47292, by norm_num⟩, p := 576659, hp := Block47104.hp576659, r := 485995, t := 216029, hrt := by decide, hc1 := Block47104.hc1576659, hpExp := Block47104.hpExp576659, ht := by decide },
  { original := ⟨47293, by norm_num⟩, p := 576659, hp := Block47104.hp576659, r := 530648, t := 419243, hrt := by decide, hc1 := Block47104.hc1576659, hpExp := Block47104.hpExp576659, ht := by decide },
  { original := ⟨47294, by norm_num⟩, p := 576671, hp := Block47104.hp576671, r := 281297, t := 376738, hrt := by decide, hc1 := Block47104.hc1576671, hpExp := Block47104.hpExp576671, ht := by decide },
  { original := ⟨47295, by norm_num⟩, p := 576677, hp := Block47104.hp576677, r := 181298, t := 494812, hrt := by decide, hc1 := Block47104.hc1576677, hpExp := Block47104.hpExp576677, ht := by decide },
  { original := ⟨47296, by norm_num⟩, p := 576683, hp := Block47104.hp576683, r := 321520, t := 310250, hrt := by decide, hc1 := Block47104.hc1576683, hpExp := Block47104.hpExp576683, ht := by decide },
  { original := ⟨47297, by norm_num⟩, p := 576689, hp := Block47104.hp576689, r := 64104, t := 6648, hrt := by decide, hc1 := Block47104.hc1576689, hpExp := Block47104.hpExp576689, ht := by decide },
  { original := ⟨47298, by norm_num⟩, p := 576701, hp := Block47104.hp576701, r := 459314, t := 183695, hrt := by decide, hc1 := Block47104.hc1576701, hpExp := Block47104.hpExp576701, ht := by decide },
  { original := ⟨47299, by norm_num⟩, p := 576727, hp := Block47104.hp576727, r := 353091, t := 132058, hrt := by decide, hc1 := Block47104.hc1576727, hpExp := Block47104.hpExp576727, ht := by decide },
  { original := ⟨47300, by norm_num⟩, p := 576739, hp := Block47104.hp576739, r := 104393, t := 548320, hrt := by decide, hc1 := Block47104.hc1576739, hpExp := Block47104.hpExp576739, ht := by decide },
  { original := ⟨47301, by norm_num⟩, p := 576739, hp := Block47104.hp576739, r := 278336, t := 23316, hrt := by decide, hc1 := Block47104.hc1576739, hpExp := Block47104.hpExp576739, ht := by decide },
  { original := ⟨47302, by norm_num⟩, p := 576739, hp := Block47104.hp576739, r := 380206, t := 5103, hrt := by decide, hc1 := Block47104.hc1576739, hpExp := Block47104.hpExp576739, ht := by decide },
  { original := ⟨47303, by norm_num⟩, p := 576757, hp := Block47104.hp576757, r := 415394, t := 401569, hrt := by decide, hc1 := Block47104.hc1576757, hpExp := Block47104.hpExp576757, ht := by decide },
  { original := ⟨47304, by norm_num⟩, p := 576757, hp := Block47104.hp576757, r := 521508, t := 168728, hrt := by decide, hc1 := Block47104.hc1576757, hpExp := Block47104.hpExp576757, ht := by decide },
  { original := ⟨47305, by norm_num⟩, p := 576757, hp := Block47104.hp576757, r := 523261, t := 6460, hrt := by decide, hc1 := Block47104.hc1576757, hpExp := Block47104.hpExp576757, ht := by decide },
  { original := ⟨47306, by norm_num⟩, p := 576769, hp := Block47104.hp576769, r := 18774, t := 486950, hrt := by decide, hc1 := Block47104.hc1576769, hpExp := Block47104.hpExp576769, ht := by decide },
  { original := ⟨47307, by norm_num⟩, p := 576787, hp := Block47104.hp576787, r := 178678, t := 146187, hrt := by decide, hc1 := Block47104.hc1576787, hpExp := Block47104.hpExp576787, ht := by decide },
  { original := ⟨47308, by norm_num⟩, p := 576787, hp := Block47104.hp576787, r := 355878, t := 118818, hrt := by decide, hc1 := Block47104.hc1576787, hpExp := Block47104.hpExp576787, ht := by decide },
  { original := ⟨47309, by norm_num⟩, p := 576787, hp := Block47104.hp576787, r := 368012, t := 311782, hrt := by decide, hc1 := Block47104.hc1576787, hpExp := Block47104.hpExp576787, ht := by decide },
  { original := ⟨47310, by norm_num⟩, p := 576791, hp := Block47104.hp576791, r := 561393, t := 403280, hrt := by decide, hc1 := Block47104.hc1576791, hpExp := Block47104.hpExp576791, ht := by decide },
  { original := ⟨47311, by norm_num⟩, p := 576881, hp := Block47104.hp576881, r := 544921, t := 130609, hrt := by decide, hc1 := Block47104.hc1576881, hpExp := Block47104.hpExp576881, ht := by decide },
  { original := ⟨47312, by norm_num⟩, p := 576889, hp := Block47104.hp576889, r := 285696, t := 217197, hrt := by decide, hc1 := Block47104.hc1576889, hpExp := Block47104.hpExp576889, ht := by decide },
  { original := ⟨47313, by norm_num⟩, p := 576899, hp := Block47104.hp576899, r := 446211, t := 475780, hrt := by decide, hc1 := Block47104.hc1576899, hpExp := Block47104.hpExp576899, ht := by decide },
  { original := ⟨47314, by norm_num⟩, p := 576943, hp := Block47104.hp576943, r := 324146, t := 106595, hrt := by decide, hc1 := Block47104.hc1576943, hpExp := Block47104.hpExp576943, ht := by decide },
  { original := ⟨47315, by norm_num⟩, p := 576949, hp := Block47104.hp576949, r := 72343, t := 233324, hrt := by decide, hc1 := Block47104.hc1576949, hpExp := Block47104.hpExp576949, ht := by decide },
  { original := ⟨47316, by norm_num⟩, p := 576949, hp := Block47104.hp576949, r := 333802, t := 84063, hrt := by decide, hc1 := Block47104.hc1576949, hpExp := Block47104.hpExp576949, ht := by decide },
  { original := ⟨47317, by norm_num⟩, p := 576949, hp := Block47104.hp576949, r := 573792, t := 259562, hrt := by decide, hc1 := Block47104.hc1576949, hpExp := Block47104.hpExp576949, ht := by decide },
  { original := ⟨47318, by norm_num⟩, p := 577007, hp := Block47104.hp577007, r := 571364, t := 515288, hrt := by decide, hc1 := Block47104.hc1577007, hpExp := Block47104.hpExp577007, ht := by decide },
  { original := ⟨47319, by norm_num⟩, p := 577033, hp := Block47104.hp577033, r := 316659, t := 148387, hrt := by decide, hc1 := Block47104.hc1577033, hpExp := Block47104.hpExp577033, ht := by decide },
  { original := ⟨47320, by norm_num⟩, p := 577043, hp := Block47104.hp577043, r := 3688, t := 447883, hrt := by decide, hc1 := Block47104.hc1577043, hpExp := Block47104.hpExp577043, ht := by decide },
  { original := ⟨47321, by norm_num⟩, p := 577043, hp := Block47104.hp577043, r := 416262, t := 72193, hrt := by decide, hc1 := Block47104.hc1577043, hpExp := Block47104.hpExp577043, ht := by decide },
  { original := ⟨47322, by norm_num⟩, p := 577043, hp := Block47104.hp577043, r := 576567, t := 56967, hrt := by decide, hc1 := Block47104.hc1577043, hpExp := Block47104.hpExp577043, ht := by decide },
  { original := ⟨47323, by norm_num⟩, p := 577063, hp := Block47104.hp577063, r := 353226, t := 106312, hrt := by decide, hc1 := Block47104.hc1577063, hpExp := Block47104.hpExp577063, ht := by decide },
  { original := ⟨47324, by norm_num⟩, p := 577067, hp := Block47104.hp577067, r := 51405, t := 562375, hrt := by decide, hc1 := Block47104.hc1577067, hpExp := Block47104.hpExp577067, ht := by decide },
  { original := ⟨47325, by norm_num⟩, p := 577067, hp := Block47104.hp577067, r := 413119, t := 439877, hrt := by decide, hc1 := Block47104.hc1577067, hpExp := Block47104.hpExp577067, ht := by decide },
  { original := ⟨47326, by norm_num⟩, p := 577067, hp := Block47104.hp577067, r := 438847, t := 151882, hrt := by decide, hc1 := Block47104.hc1577067, hpExp := Block47104.hpExp577067, ht := by decide },
  { original := ⟨47327, by norm_num⟩, p := 577069, hp := Block47104.hp577069, r := 109036, t := 164297, hrt := by decide, hc1 := Block47104.hc1577069, hpExp := Block47104.hpExp577069, ht := by decide },
  { original := ⟨47328, by norm_num⟩, p := 577081, hp := Block47104.hp577081, r := 256059, t := 481099, hrt := by decide, hc1 := Block47104.hc1577081, hpExp := Block47104.hpExp577081, ht := by decide },
  { original := ⟨47329, by norm_num⟩, p := 577081, hp := Block47104.hp577081, r := 476628, t := 463212, hrt := by decide, hc1 := Block47104.hc1577081, hpExp := Block47104.hpExp577081, ht := by decide },
  { original := ⟨47330, by norm_num⟩, p := 577081, hp := Block47104.hp577081, r := 508967, t := 209851, hrt := by decide, hc1 := Block47104.hc1577081, hpExp := Block47104.hpExp577081, ht := by decide },
  { original := ⟨47331, by norm_num⟩, p := 577097, hp := Block47104.hp577097, r := 197073, t := 361966, hrt := by decide, hc1 := Block47104.hc1577097, hpExp := Block47104.hpExp577097, ht := by decide },
  { original := ⟨47332, by norm_num⟩, p := 577111, hp := Block47104.hp577111, r := 339854, t := 511560, hrt := by decide, hc1 := Block47104.hc1577111, hpExp := Block47104.hpExp577111, ht := by decide },
  { original := ⟨47333, by norm_num⟩, p := 577123, hp := Block47104.hp577123, r := 204703, t := 348798, hrt := by decide, hc1 := Block47104.hc1577123, hpExp := Block47104.hpExp577123, ht := by decide },
  { original := ⟨47334, by norm_num⟩, p := 577147, hp := Block47104.hp577147, r := 435437, t := 129516, hrt := by decide, hc1 := Block47104.hc1577147, hpExp := Block47104.hpExp577147, ht := by decide },
  { original := ⟨47335, by norm_num⟩, p := 577151, hp := Block47104.hp577151, r := 491267, t := 454093, hrt := by decide, hc1 := Block47104.hc1577151, hpExp := Block47104.hpExp577151, ht := by decide },
  { original := ⟨47336, by norm_num⟩, p := 577193, hp := Block47104.hp577193, r := 46690, t := 282443, hrt := by decide, hc1 := Block47104.hc1577193, hpExp := Block47104.hpExp577193, ht := by decide },
  { original := ⟨47337, by norm_num⟩, p := 577219, hp := Block47104.hp577219, r := 129972, t := 427016, hrt := by decide, hc1 := Block47104.hc1577219, hpExp := Block47104.hpExp577219, ht := by decide },
  { original := ⟨47338, by norm_num⟩, p := 577259, hp := Block47104.hp577259, r := 176228, t := 41550, hrt := by decide, hc1 := Block47104.hc1577259, hpExp := Block47104.hpExp577259, ht := by decide },
  { original := ⟨47339, by norm_num⟩, p := 577271, hp := Block47104.hp577271, r := 250537, t := 512587, hrt := by decide, hc1 := Block47104.hc1577271, hpExp := Block47104.hpExp577271, ht := by decide },
  { original := ⟨47340, by norm_num⟩, p := 577279, hp := Block47104.hp577279, r := 81677, t := 507842, hrt := by decide, hc1 := Block47104.hc1577279, hpExp := Block47104.hpExp577279, ht := by decide },
  { original := ⟨47341, by norm_num⟩, p := 577307, hp := Block47104.hp577307, r := 194870, t := 208713, hrt := by decide, hc1 := Block47104.hc1577307, hpExp := Block47104.hpExp577307, ht := by decide },
  { original := ⟨47342, by norm_num⟩, p := 577327, hp := Block47104.hp577327, r := 377924, t := 308464, hrt := by decide, hc1 := Block47104.hc1577327, hpExp := Block47104.hpExp577327, ht := by decide },
  { original := ⟨47343, by norm_num⟩, p := 577331, hp := Block47104.hp577331, r := 356960, t := 556781, hrt := by decide, hc1 := Block47104.hc1577331, hpExp := Block47104.hpExp577331, ht := by decide },
  { original := ⟨47344, by norm_num⟩, p := 577349, hp := Block47104.hp577349, r := 245100, t := 56044, hrt := by decide, hc1 := Block47104.hc1577349, hpExp := Block47104.hpExp577349, ht := by decide },
  { original := ⟨47345, by norm_num⟩, p := 577363, hp := Block47104.hp577363, r := 403732, t := 91366, hrt := by decide, hc1 := Block47104.hc1577363, hpExp := Block47104.hpExp577363, ht := by decide },
  { original := ⟨47346, by norm_num⟩, p := 577387, hp := Block47104.hp577387, r := 22391, t := 420751, hrt := by decide, hc1 := Block47104.hc1577387, hpExp := Block47104.hpExp577387, ht := by decide },
  { original := ⟨47347, by norm_num⟩, p := 577427, hp := Block47104.hp577427, r := 98818, t := 363238, hrt := by decide, hc1 := Block47104.hc1577427, hpExp := Block47104.hpExp577427, ht := by decide },
  { original := ⟨47348, by norm_num⟩, p := 577427, hp := Block47104.hp577427, r := 354134, t := 449196, hrt := by decide, hc1 := Block47104.hc1577427, hpExp := Block47104.hpExp577427, ht := by decide },
  { original := ⟨47349, by norm_num⟩, p := 577427, hp := Block47104.hp577427, r := 568046, t := 342420, hrt := by decide, hc1 := Block47104.hc1577427, hpExp := Block47104.hpExp577427, ht := by decide },
  { original := ⟨47350, by norm_num⟩, p := 577457, hp := Block47104.hp577457, r := 118839, t := 183756, hrt := by decide, hc1 := Block47104.hc1577457, hpExp := Block47104.hpExp577457, ht := by decide },
  { original := ⟨47351, by norm_num⟩, p := 577457, hp := Block47104.hp577457, r := 308843, t := 309820, hrt := by decide, hc1 := Block47104.hc1577457, hpExp := Block47104.hpExp577457, ht := by decide },
  { original := ⟨47352, by norm_num⟩, p := 577457, hp := Block47104.hp577457, r := 472162, t := 83881, hrt := by decide, hc1 := Block47104.hc1577457, hpExp := Block47104.hpExp577457, ht := by decide },
  { original := ⟨47353, by norm_num⟩, p := 577463, hp := Block47104.hp577463, r := 64271, t := 252829, hrt := by decide, hc1 := Block47104.hc1577463, hpExp := Block47104.hpExp577463, ht := by decide },
  { original := ⟨47354, by norm_num⟩, p := 577471, hp := Block47104.hp577471, r := 224309, t := 257590, hrt := by decide, hc1 := Block47104.hc1577471, hpExp := Block47104.hpExp577471, ht := by decide },
  { original := ⟨47355, by norm_num⟩, p := 577483, hp := Block47104.hp577483, r := 61988, t := 71036, hrt := by decide, hc1 := Block47104.hc1577483, hpExp := Block47104.hpExp577483, ht := by decide },
  { original := ⟨47356, by norm_num⟩, p := 577517, hp := Block47104.hp577517, r := 219209, t := 33406, hrt := by decide, hc1 := Block47104.hc1577517, hpExp := Block47104.hpExp577517, ht := by decide },
  { original := ⟨47357, by norm_num⟩, p := 577523, hp := Block47104.hp577523, r := 174148, t := 296505, hrt := by decide, hc1 := Block47104.hc1577523, hpExp := Block47104.hpExp577523, ht := by decide },
  { original := ⟨47358, by norm_num⟩, p := 577523, hp := Block47104.hp577523, r := 432106, t := 1490, hrt := by decide, hc1 := Block47104.hc1577523, hpExp := Block47104.hpExp577523, ht := by decide },
  { original := ⟨47359, by norm_num⟩, p := 577523, hp := Block47104.hp577523, r := 436704, t := 279528, hrt := by decide, hc1 := Block47104.hc1577523, hpExp := Block47104.hpExp577523, ht := by decide },
  { original := ⟨47360, by norm_num⟩, p := 577529, hp := Block47104.hp577529, r := 250747, t := 292012, hrt := by decide, hc1 := Block47104.hc1577529, hpExp := Block47104.hpExp577529, ht := by decide },
  { original := ⟨47361, by norm_num⟩, p := 577537, hp := Block47104.hp577537, r := 5375, t := 417067, hrt := by decide, hc1 := Block47104.hc1577537, hpExp := Block47104.hpExp577537, ht := by decide },
  { original := ⟨47362, by norm_num⟩, p := 577537, hp := Block47104.hp577537, r := 532974, t := 243279, hrt := by decide, hc1 := Block47104.hc1577537, hpExp := Block47104.hpExp577537, ht := by decide },
  { original := ⟨47363, by norm_num⟩, p := 577537, hp := Block47104.hp577537, r := 551704, t := 494728, hrt := by decide, hc1 := Block47104.hc1577537, hpExp := Block47104.hpExp577537, ht := by decide },
  { original := ⟨47364, by norm_num⟩, p := 577573, hp := Block47104.hp577573, r := 575883, t := 356160, hrt := by decide, hc1 := Block47104.hc1577573, hpExp := Block47104.hpExp577573, ht := by decide },
  { original := ⟨47365, by norm_num⟩, p := 577601, hp := Block47104.hp577601, r := 14769, t := 89409, hrt := by decide, hc1 := Block47104.hc1577601, hpExp := Block47104.hpExp577601, ht := by decide },
  { original := ⟨47366, by norm_num⟩, p := 577627, hp := Block47104.hp577627, r := 482234, t := 217013, hrt := by decide, hc1 := Block47104.hc1577627, hpExp := Block47104.hpExp577627, ht := by decide },
  { original := ⟨47367, by norm_num⟩, p := 577637, hp := Block47104.hp577637, r := 52564, t := 118549, hrt := by decide, hc1 := Block47104.hc1577637, hpExp := Block47104.hpExp577637, ht := by decide },
  { original := ⟨47368, by norm_num⟩, p := 577639, hp := Block47104.hp577639, r := 25373, t := 392575, hrt := by decide, hc1 := Block47104.hc1577639, hpExp := Block47104.hpExp577639, ht := by decide },
  { original := ⟨47369, by norm_num⟩, p := 577667, hp := Block47104.hp577667, r := 24086, t := 234111, hrt := by decide, hc1 := Block47104.hc1577667, hpExp := Block47104.hpExp577667, ht := by decide },
  { original := ⟨47370, by norm_num⟩, p := 577721, hp := Block47104.hp577721, r := 297104, t := 25285, hrt := by decide, hc1 := Block47104.hc1577721, hpExp := Block47104.hpExp577721, ht := by decide },
  { original := ⟨47371, by norm_num⟩, p := 577739, hp := Block47104.hp577739, r := 401848, t := 90405, hrt := by decide, hc1 := Block47104.hc1577739, hpExp := Block47104.hpExp577739, ht := by decide },
  { original := ⟨47372, by norm_num⟩, p := 577751, hp := Block47104.hp577751, r := 212272, t := 363177, hrt := by decide, hc1 := Block47104.hc1577751, hpExp := Block47104.hpExp577751, ht := by decide },
  { original := ⟨47373, by norm_num⟩, p := 577781, hp := Block47104.hp577781, r := 562953, t := 204513, hrt := by decide, hc1 := Block47104.hc1577781, hpExp := Block47104.hpExp577781, ht := by decide },
  { original := ⟨47374, by norm_num⟩, p := 577831, hp := Block47104.hp577831, r := 165695, t := 6474, hrt := by decide, hc1 := Block47104.hc1577831, hpExp := Block47104.hpExp577831, ht := by decide },
  { original := ⟨47375, by norm_num⟩, p := 577873, hp := Block47104.hp577873, r := 197865, t := 545573, hrt := by decide, hc1 := Block47104.hc1577873, hpExp := Block47104.hpExp577873, ht := by decide },
  { original := ⟨47376, by norm_num⟩, p := 577879, hp := Block47104.hp577879, r := 192580, t := 199508, hrt := by decide, hc1 := Block47104.hc1577879, hpExp := Block47104.hpExp577879, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime47104 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert47104 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert47104_original : CertSeq 47104 cert47104 := by intro i; fin_cases i <;> rfl

theorem cert47104_rawRoot (i : Fin 256) : rawEval (cert47104 i).p (cert47104 i).r = 0 := by
  exact cert_rawRoot (cert47104 i)

@[simp] theorem prime47104_absNorm (i : Fin 256) :
    (prime47104 i).asIdeal.absNorm = (cert47104 i).p := by
  simp [prime47104]

@[simp] theorem prime47104_inertiaDeg (i : Fin 256) :
    (prime47104 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime47104]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert47104_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert47104_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime47104_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime47104_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
