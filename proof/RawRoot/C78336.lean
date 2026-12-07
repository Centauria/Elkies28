import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block78336
theorem hp998281 : Nat.Prime 998281 := by norm_num
theorem hc1998281 : (K28Cubic.c1 : ZMod 998281) ≠ 0 := by decide
theorem hpExp998281 : ¬ 998281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998287 : Nat.Prime 998287 := by norm_num
theorem hc1998287 : (K28Cubic.c1 : ZMod 998287) ≠ 0 := by decide
theorem hpExp998287 : ¬ 998287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998311 : Nat.Prime 998311 := by norm_num
theorem hc1998311 : (K28Cubic.c1 : ZMod 998311) ≠ 0 := by decide
theorem hpExp998311 : ¬ 998311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998329 : Nat.Prime 998329 := by norm_num
theorem hc1998329 : (K28Cubic.c1 : ZMod 998329) ≠ 0 := by decide
theorem hpExp998329 : ¬ 998329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998353 : Nat.Prime 998353 := by norm_num
theorem hc1998353 : (K28Cubic.c1 : ZMod 998353) ≠ 0 := by decide
theorem hpExp998353 : ¬ 998353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998411 : Nat.Prime 998411 := by norm_num
theorem hc1998411 : (K28Cubic.c1 : ZMod 998411) ≠ 0 := by decide
theorem hpExp998411 : ¬ 998411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998429 : Nat.Prime 998429 := by norm_num
theorem hc1998429 : (K28Cubic.c1 : ZMod 998429) ≠ 0 := by decide
theorem hpExp998429 : ¬ 998429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998443 : Nat.Prime 998443 := by norm_num
theorem hc1998443 : (K28Cubic.c1 : ZMod 998443) ≠ 0 := by decide
theorem hpExp998443 : ¬ 998443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998471 : Nat.Prime 998471 := by norm_num
theorem hc1998471 : (K28Cubic.c1 : ZMod 998471) ≠ 0 := by decide
theorem hpExp998471 : ¬ 998471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998497 : Nat.Prime 998497 := by norm_num
theorem hc1998497 : (K28Cubic.c1 : ZMod 998497) ≠ 0 := by decide
theorem hpExp998497 : ¬ 998497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998513 : Nat.Prime 998513 := by norm_num
theorem hc1998513 : (K28Cubic.c1 : ZMod 998513) ≠ 0 := by decide
theorem hpExp998513 : ¬ 998513 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998513 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998527 : Nat.Prime 998527 := by norm_num
theorem hc1998527 : (K28Cubic.c1 : ZMod 998527) ≠ 0 := by decide
theorem hpExp998527 : ¬ 998527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998537 : Nat.Prime 998537 := by norm_num
theorem hc1998537 : (K28Cubic.c1 : ZMod 998537) ≠ 0 := by decide
theorem hpExp998537 : ¬ 998537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998539 : Nat.Prime 998539 := by norm_num
theorem hc1998539 : (K28Cubic.c1 : ZMod 998539) ≠ 0 := by decide
theorem hpExp998539 : ¬ 998539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998551 : Nat.Prime 998551 := by norm_num
theorem hc1998551 : (K28Cubic.c1 : ZMod 998551) ≠ 0 := by decide
theorem hpExp998551 : ¬ 998551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998623 : Nat.Prime 998623 := by norm_num
theorem hc1998623 : (K28Cubic.c1 : ZMod 998623) ≠ 0 := by decide
theorem hpExp998623 : ¬ 998623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998633 : Nat.Prime 998633 := by norm_num
theorem hc1998633 : (K28Cubic.c1 : ZMod 998633) ≠ 0 := by decide
theorem hpExp998633 : ¬ 998633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998653 : Nat.Prime 998653 := by norm_num
theorem hc1998653 : (K28Cubic.c1 : ZMod 998653) ≠ 0 := by decide
theorem hpExp998653 : ¬ 998653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998681 : Nat.Prime 998681 := by norm_num
theorem hc1998681 : (K28Cubic.c1 : ZMod 998681) ≠ 0 := by decide
theorem hpExp998681 : ¬ 998681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998687 : Nat.Prime 998687 := by norm_num
theorem hc1998687 : (K28Cubic.c1 : ZMod 998687) ≠ 0 := by decide
theorem hpExp998687 : ¬ 998687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998689 : Nat.Prime 998689 := by norm_num
theorem hc1998689 : (K28Cubic.c1 : ZMod 998689) ≠ 0 := by decide
theorem hpExp998689 : ¬ 998689 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998689 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998717 : Nat.Prime 998717 := by norm_num
theorem hc1998717 : (K28Cubic.c1 : ZMod 998717) ≠ 0 := by decide
theorem hpExp998717 : ¬ 998717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998737 : Nat.Prime 998737 := by norm_num
theorem hc1998737 : (K28Cubic.c1 : ZMod 998737) ≠ 0 := by decide
theorem hpExp998737 : ¬ 998737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998749 : Nat.Prime 998749 := by norm_num
theorem hc1998749 : (K28Cubic.c1 : ZMod 998749) ≠ 0 := by decide
theorem hpExp998749 : ¬ 998749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998759 : Nat.Prime 998759 := by norm_num
theorem hc1998759 : (K28Cubic.c1 : ZMod 998759) ≠ 0 := by decide
theorem hpExp998759 : ¬ 998759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998779 : Nat.Prime 998779 := by norm_num
theorem hc1998779 : (K28Cubic.c1 : ZMod 998779) ≠ 0 := by decide
theorem hpExp998779 : ¬ 998779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998813 : Nat.Prime 998813 := by norm_num
theorem hc1998813 : (K28Cubic.c1 : ZMod 998813) ≠ 0 := by decide
theorem hpExp998813 : ¬ 998813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998839 : Nat.Prime 998839 := by norm_num
theorem hc1998839 : (K28Cubic.c1 : ZMod 998839) ≠ 0 := by decide
theorem hpExp998839 : ¬ 998839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998843 : Nat.Prime 998843 := by norm_num
theorem hc1998843 : (K28Cubic.c1 : ZMod 998843) ≠ 0 := by decide
theorem hpExp998843 : ¬ 998843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998909 : Nat.Prime 998909 := by norm_num
theorem hc1998909 : (K28Cubic.c1 : ZMod 998909) ≠ 0 := by decide
theorem hpExp998909 : ¬ 998909 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998909 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998917 : Nat.Prime 998917 := by norm_num
theorem hc1998917 : (K28Cubic.c1 : ZMod 998917) ≠ 0 := by decide
theorem hpExp998917 : ¬ 998917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998927 : Nat.Prime 998927 := by norm_num
theorem hc1998927 : (K28Cubic.c1 : ZMod 998927) ≠ 0 := by decide
theorem hpExp998927 : ¬ 998927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998941 : Nat.Prime 998941 := by norm_num
theorem hc1998941 : (K28Cubic.c1 : ZMod 998941) ≠ 0 := by decide
theorem hpExp998941 : ¬ 998941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998947 : Nat.Prime 998947 := by norm_num
theorem hc1998947 : (K28Cubic.c1 : ZMod 998947) ≠ 0 := by decide
theorem hpExp998947 : ¬ 998947 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998947 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998951 : Nat.Prime 998951 := by norm_num
theorem hc1998951 : (K28Cubic.c1 : ZMod 998951) ≠ 0 := by decide
theorem hpExp998951 : ¬ 998951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998957 : Nat.Prime 998957 := by norm_num
theorem hc1998957 : (K28Cubic.c1 : ZMod 998957) ≠ 0 := by decide
theorem hpExp998957 : ¬ 998957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998969 : Nat.Prime 998969 := by norm_num
theorem hc1998969 : (K28Cubic.c1 : ZMod 998969) ≠ 0 := by decide
theorem hpExp998969 : ¬ 998969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp998989 : Nat.Prime 998989 := by norm_num
theorem hc1998989 : (K28Cubic.c1 : ZMod 998989) ≠ 0 := by decide
theorem hpExp998989 : ¬ 998989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 998989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999007 : Nat.Prime 999007 := by norm_num
theorem hc1999007 : (K28Cubic.c1 : ZMod 999007) ≠ 0 := by decide
theorem hpExp999007 : ¬ 999007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999043 : Nat.Prime 999043 := by norm_num
theorem hc1999043 : (K28Cubic.c1 : ZMod 999043) ≠ 0 := by decide
theorem hpExp999043 : ¬ 999043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999067 : Nat.Prime 999067 := by norm_num
theorem hc1999067 : (K28Cubic.c1 : ZMod 999067) ≠ 0 := by decide
theorem hpExp999067 : ¬ 999067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999083 : Nat.Prime 999083 := by norm_num
theorem hc1999083 : (K28Cubic.c1 : ZMod 999083) ≠ 0 := by decide
theorem hpExp999083 : ¬ 999083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999091 : Nat.Prime 999091 := by norm_num
theorem hc1999091 : (K28Cubic.c1 : ZMod 999091) ≠ 0 := by decide
theorem hpExp999091 : ¬ 999091 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999091 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999101 : Nat.Prime 999101 := by norm_num
theorem hc1999101 : (K28Cubic.c1 : ZMod 999101) ≠ 0 := by decide
theorem hpExp999101 : ¬ 999101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999133 : Nat.Prime 999133 := by norm_num
theorem hc1999133 : (K28Cubic.c1 : ZMod 999133) ≠ 0 := by decide
theorem hpExp999133 : ¬ 999133 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999133 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999149 : Nat.Prime 999149 := by norm_num
theorem hc1999149 : (K28Cubic.c1 : ZMod 999149) ≠ 0 := by decide
theorem hpExp999149 : ¬ 999149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999169 : Nat.Prime 999169 := by norm_num
theorem hc1999169 : (K28Cubic.c1 : ZMod 999169) ≠ 0 := by decide
theorem hpExp999169 : ¬ 999169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999181 : Nat.Prime 999181 := by norm_num
theorem hc1999181 : (K28Cubic.c1 : ZMod 999181) ≠ 0 := by decide
theorem hpExp999181 : ¬ 999181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999199 : Nat.Prime 999199 := by norm_num
theorem hc1999199 : (K28Cubic.c1 : ZMod 999199) ≠ 0 := by decide
theorem hpExp999199 : ¬ 999199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999221 : Nat.Prime 999221 := by norm_num
theorem hc1999221 : (K28Cubic.c1 : ZMod 999221) ≠ 0 := by decide
theorem hpExp999221 : ¬ 999221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999307 : Nat.Prime 999307 := by norm_num
theorem hc1999307 : (K28Cubic.c1 : ZMod 999307) ≠ 0 := by decide
theorem hpExp999307 : ¬ 999307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999329 : Nat.Prime 999329 := by norm_num
theorem hc1999329 : (K28Cubic.c1 : ZMod 999329) ≠ 0 := by decide
theorem hpExp999329 : ¬ 999329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999331 : Nat.Prime 999331 := by norm_num
theorem hc1999331 : (K28Cubic.c1 : ZMod 999331) ≠ 0 := by decide
theorem hpExp999331 : ¬ 999331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999359 : Nat.Prime 999359 := by norm_num
theorem hc1999359 : (K28Cubic.c1 : ZMod 999359) ≠ 0 := by decide
theorem hpExp999359 : ¬ 999359 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999359 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999377 : Nat.Prime 999377 := by norm_num
theorem hc1999377 : (K28Cubic.c1 : ZMod 999377) ≠ 0 := by decide
theorem hpExp999377 : ¬ 999377 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999377 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999389 : Nat.Prime 999389 := by norm_num
theorem hc1999389 : (K28Cubic.c1 : ZMod 999389) ≠ 0 := by decide
theorem hpExp999389 : ¬ 999389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999451 : Nat.Prime 999451 := by norm_num
theorem hc1999451 : (K28Cubic.c1 : ZMod 999451) ≠ 0 := by decide
theorem hpExp999451 : ¬ 999451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999491 : Nat.Prime 999491 := by norm_num
theorem hc1999491 : (K28Cubic.c1 : ZMod 999491) ≠ 0 := by decide
theorem hpExp999491 : ¬ 999491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999499 : Nat.Prime 999499 := by norm_num
theorem hc1999499 : (K28Cubic.c1 : ZMod 999499) ≠ 0 := by decide
theorem hpExp999499 : ¬ 999499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999529 : Nat.Prime 999529 := by norm_num
theorem hc1999529 : (K28Cubic.c1 : ZMod 999529) ≠ 0 := by decide
theorem hpExp999529 : ¬ 999529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999541 : Nat.Prime 999541 := by norm_num
theorem hc1999541 : (K28Cubic.c1 : ZMod 999541) ≠ 0 := by decide
theorem hpExp999541 : ¬ 999541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999553 : Nat.Prime 999553 := by norm_num
theorem hc1999553 : (K28Cubic.c1 : ZMod 999553) ≠ 0 := by decide
theorem hpExp999553 : ¬ 999553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999563 : Nat.Prime 999563 := by norm_num
theorem hc1999563 : (K28Cubic.c1 : ZMod 999563) ≠ 0 := by decide
theorem hpExp999563 : ¬ 999563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999611 : Nat.Prime 999611 := by norm_num
theorem hc1999611 : (K28Cubic.c1 : ZMod 999611) ≠ 0 := by decide
theorem hpExp999611 : ¬ 999611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999623 : Nat.Prime 999623 := by norm_num
theorem hc1999623 : (K28Cubic.c1 : ZMod 999623) ≠ 0 := by decide
theorem hpExp999623 : ¬ 999623 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999623 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999631 : Nat.Prime 999631 := by norm_num
theorem hc1999631 : (K28Cubic.c1 : ZMod 999631) ≠ 0 := by decide
theorem hpExp999631 : ¬ 999631 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999631 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999667 : Nat.Prime 999667 := by norm_num
theorem hc1999667 : (K28Cubic.c1 : ZMod 999667) ≠ 0 := by decide
theorem hpExp999667 : ¬ 999667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999671 : Nat.Prime 999671 := by norm_num
theorem hc1999671 : (K28Cubic.c1 : ZMod 999671) ≠ 0 := by decide
theorem hpExp999671 : ¬ 999671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999683 : Nat.Prime 999683 := by norm_num
theorem hc1999683 : (K28Cubic.c1 : ZMod 999683) ≠ 0 := by decide
theorem hpExp999683 : ¬ 999683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999749 : Nat.Prime 999749 := by norm_num
theorem hc1999749 : (K28Cubic.c1 : ZMod 999749) ≠ 0 := by decide
theorem hpExp999749 : ¬ 999749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999763 : Nat.Prime 999763 := by norm_num
theorem hc1999763 : (K28Cubic.c1 : ZMod 999763) ≠ 0 := by decide
theorem hpExp999763 : ¬ 999763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999773 : Nat.Prime 999773 := by norm_num
theorem hc1999773 : (K28Cubic.c1 : ZMod 999773) ≠ 0 := by decide
theorem hpExp999773 : ¬ 999773 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999773 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999809 : Nat.Prime 999809 := by norm_num
theorem hc1999809 : (K28Cubic.c1 : ZMod 999809) ≠ 0 := by decide
theorem hpExp999809 : ¬ 999809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999853 : Nat.Prime 999853 := by norm_num
theorem hc1999853 : (K28Cubic.c1 : ZMod 999853) ≠ 0 := by decide
theorem hpExp999853 : ¬ 999853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999863 : Nat.Prime 999863 := by norm_num
theorem hc1999863 : (K28Cubic.c1 : ZMod 999863) ≠ 0 := by decide
theorem hpExp999863 : ¬ 999863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999917 : Nat.Prime 999917 := by norm_num
theorem hc1999917 : (K28Cubic.c1 : ZMod 999917) ≠ 0 := by decide
theorem hpExp999917 : ¬ 999917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp999959 : Nat.Prime 999959 := by norm_num
theorem hc1999959 : (K28Cubic.c1 : ZMod 999959) ≠ 0 := by decide
theorem hpExp999959 : ¬ 999959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 999959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000003 : Nat.Prime 1000003 := by norm_num
theorem hc11000003 : (K28Cubic.c1 : ZMod 1000003) ≠ 0 := by decide
theorem hpExp1000003 : ¬ 1000003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000033 : Nat.Prime 1000033 := by norm_num
theorem hc11000033 : (K28Cubic.c1 : ZMod 1000033) ≠ 0 := by decide
theorem hpExp1000033 : ¬ 1000033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000037 : Nat.Prime 1000037 := by norm_num
theorem hc11000037 : (K28Cubic.c1 : ZMod 1000037) ≠ 0 := by decide
theorem hpExp1000037 : ¬ 1000037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000099 : Nat.Prime 1000099 := by norm_num
theorem hc11000099 : (K28Cubic.c1 : ZMod 1000099) ≠ 0 := by decide
theorem hpExp1000099 : ¬ 1000099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000121 : Nat.Prime 1000121 := by norm_num
theorem hc11000121 : (K28Cubic.c1 : ZMod 1000121) ≠ 0 := by decide
theorem hpExp1000121 : ¬ 1000121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000159 : Nat.Prime 1000159 := by norm_num
theorem hc11000159 : (K28Cubic.c1 : ZMod 1000159) ≠ 0 := by decide
theorem hpExp1000159 : ¬ 1000159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000171 : Nat.Prime 1000171 := by norm_num
theorem hc11000171 : (K28Cubic.c1 : ZMod 1000171) ≠ 0 := by decide
theorem hpExp1000171 : ¬ 1000171 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000171 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000187 : Nat.Prime 1000187 := by norm_num
theorem hc11000187 : (K28Cubic.c1 : ZMod 1000187) ≠ 0 := by decide
theorem hpExp1000187 : ¬ 1000187 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000187 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000193 : Nat.Prime 1000193 := by norm_num
theorem hc11000193 : (K28Cubic.c1 : ZMod 1000193) ≠ 0 := by decide
theorem hpExp1000193 : ¬ 1000193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000199 : Nat.Prime 1000199 := by norm_num
theorem hc11000199 : (K28Cubic.c1 : ZMod 1000199) ≠ 0 := by decide
theorem hpExp1000199 : ¬ 1000199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000211 : Nat.Prime 1000211 := by norm_num
theorem hc11000211 : (K28Cubic.c1 : ZMod 1000211) ≠ 0 := by decide
theorem hpExp1000211 : ¬ 1000211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000213 : Nat.Prime 1000213 := by norm_num
theorem hc11000213 : (K28Cubic.c1 : ZMod 1000213) ≠ 0 := by decide
theorem hpExp1000213 : ¬ 1000213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000231 : Nat.Prime 1000231 := by norm_num
theorem hc11000231 : (K28Cubic.c1 : ZMod 1000231) ≠ 0 := by decide
theorem hpExp1000231 : ¬ 1000231 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000231 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000249 : Nat.Prime 1000249 := by norm_num
theorem hc11000249 : (K28Cubic.c1 : ZMod 1000249) ≠ 0 := by decide
theorem hpExp1000249 : ¬ 1000249 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000249 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000273 : Nat.Prime 1000273 := by norm_num
theorem hc11000273 : (K28Cubic.c1 : ZMod 1000273) ≠ 0 := by decide
theorem hpExp1000273 : ¬ 1000273 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000273 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000291 : Nat.Prime 1000291 := by norm_num
theorem hc11000291 : (K28Cubic.c1 : ZMod 1000291) ≠ 0 := by decide
theorem hpExp1000291 : ¬ 1000291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000303 : Nat.Prime 1000303 := by norm_num
theorem hc11000303 : (K28Cubic.c1 : ZMod 1000303) ≠ 0 := by decide
theorem hpExp1000303 : ¬ 1000303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000333 : Nat.Prime 1000333 := by norm_num
theorem hc11000333 : (K28Cubic.c1 : ZMod 1000333) ≠ 0 := by decide
theorem hpExp1000333 : ¬ 1000333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000357 : Nat.Prime 1000357 := by norm_num
theorem hc11000357 : (K28Cubic.c1 : ZMod 1000357) ≠ 0 := by decide
theorem hpExp1000357 : ¬ 1000357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000381 : Nat.Prime 1000381 := by norm_num
theorem hc11000381 : (K28Cubic.c1 : ZMod 1000381) ≠ 0 := by decide
theorem hpExp1000381 : ¬ 1000381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000397 : Nat.Prime 1000397 := by norm_num
theorem hc11000397 : (K28Cubic.c1 : ZMod 1000397) ≠ 0 := by decide
theorem hpExp1000397 : ¬ 1000397 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000397 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000403 : Nat.Prime 1000403 := by norm_num
theorem hc11000403 : (K28Cubic.c1 : ZMod 1000403) ≠ 0 := by decide
theorem hpExp1000403 : ¬ 1000403 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000403 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000409 : Nat.Prime 1000409 := by norm_num
theorem hc11000409 : (K28Cubic.c1 : ZMod 1000409) ≠ 0 := by decide
theorem hpExp1000409 : ¬ 1000409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000429 : Nat.Prime 1000429 := by norm_num
theorem hc11000429 : (K28Cubic.c1 : ZMod 1000429) ≠ 0 := by decide
theorem hpExp1000429 : ¬ 1000429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000453 : Nat.Prime 1000453 := by norm_num
theorem hc11000453 : (K28Cubic.c1 : ZMod 1000453) ≠ 0 := by decide
theorem hpExp1000453 : ¬ 1000453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000507 : Nat.Prime 1000507 := by norm_num
theorem hc11000507 : (K28Cubic.c1 : ZMod 1000507) ≠ 0 := by decide
theorem hpExp1000507 : ¬ 1000507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000537 : Nat.Prime 1000537 := by norm_num
theorem hc11000537 : (K28Cubic.c1 : ZMod 1000537) ≠ 0 := by decide
theorem hpExp1000537 : ¬ 1000537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000577 : Nat.Prime 1000577 := by norm_num
theorem hc11000577 : (K28Cubic.c1 : ZMod 1000577) ≠ 0 := by decide
theorem hpExp1000577 : ¬ 1000577 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000577 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000579 : Nat.Prime 1000579 := by norm_num
theorem hc11000579 : (K28Cubic.c1 : ZMod 1000579) ≠ 0 := by decide
theorem hpExp1000579 : ¬ 1000579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000619 : Nat.Prime 1000619 := by norm_num
theorem hc11000619 : (K28Cubic.c1 : ZMod 1000619) ≠ 0 := by decide
theorem hpExp1000619 : ¬ 1000619 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000619 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000639 : Nat.Prime 1000639 := by norm_num
theorem hc11000639 : (K28Cubic.c1 : ZMod 1000639) ≠ 0 := by decide
theorem hpExp1000639 : ¬ 1000639 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000639 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000651 : Nat.Prime 1000651 := by norm_num
theorem hc11000651 : (K28Cubic.c1 : ZMod 1000651) ≠ 0 := by decide
theorem hpExp1000651 : ¬ 1000651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000669 : Nat.Prime 1000669 := by norm_num
theorem hc11000669 : (K28Cubic.c1 : ZMod 1000669) ≠ 0 := by decide
theorem hpExp1000669 : ¬ 1000669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000679 : Nat.Prime 1000679 := by norm_num
theorem hc11000679 : (K28Cubic.c1 : ZMod 1000679) ≠ 0 := by decide
theorem hpExp1000679 : ¬ 1000679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000691 : Nat.Prime 1000691 := by norm_num
theorem hc11000691 : (K28Cubic.c1 : ZMod 1000691) ≠ 0 := by decide
theorem hpExp1000691 : ¬ 1000691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000763 : Nat.Prime 1000763 := by norm_num
theorem hc11000763 : (K28Cubic.c1 : ZMod 1000763) ≠ 0 := by decide
theorem hpExp1000763 : ¬ 1000763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000793 : Nat.Prime 1000793 := by norm_num
theorem hc11000793 : (K28Cubic.c1 : ZMod 1000793) ≠ 0 := by decide
theorem hpExp1000793 : ¬ 1000793 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000793 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000829 : Nat.Prime 1000829 := by norm_num
theorem hc11000829 : (K28Cubic.c1 : ZMod 1000829) ≠ 0 := by decide
theorem hpExp1000829 : ¬ 1000829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000847 : Nat.Prime 1000847 := by norm_num
theorem hc11000847 : (K28Cubic.c1 : ZMod 1000847) ≠ 0 := by decide
theorem hpExp1000847 : ¬ 1000847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000849 : Nat.Prime 1000849 := by norm_num
theorem hc11000849 : (K28Cubic.c1 : ZMod 1000849) ≠ 0 := by decide
theorem hpExp1000849 : ¬ 1000849 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000849 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000859 : Nat.Prime 1000859 := by norm_num
theorem hc11000859 : (K28Cubic.c1 : ZMod 1000859) ≠ 0 := by decide
theorem hpExp1000859 : ¬ 1000859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000861 : Nat.Prime 1000861 := by norm_num
theorem hc11000861 : (K28Cubic.c1 : ZMod 1000861) ≠ 0 := by decide
theorem hpExp1000861 : ¬ 1000861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000889 : Nat.Prime 1000889 := by norm_num
theorem hc11000889 : (K28Cubic.c1 : ZMod 1000889) ≠ 0 := by decide
theorem hpExp1000889 : ¬ 1000889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000907 : Nat.Prime 1000907 := by norm_num
theorem hc11000907 : (K28Cubic.c1 : ZMod 1000907) ≠ 0 := by decide
theorem hpExp1000907 : ¬ 1000907 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000907 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000931 : Nat.Prime 1000931 := by norm_num
theorem hc11000931 : (K28Cubic.c1 : ZMod 1000931) ≠ 0 := by decide
theorem hpExp1000931 : ¬ 1000931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000969 : Nat.Prime 1000969 := by norm_num
theorem hc11000969 : (K28Cubic.c1 : ZMod 1000969) ≠ 0 := by decide
theorem hpExp1000969 : ¬ 1000969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1000973 : Nat.Prime 1000973 := by norm_num
theorem hc11000973 : (K28Cubic.c1 : ZMod 1000973) ≠ 0 := by decide
theorem hpExp1000973 : ¬ 1000973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1000973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001003 : Nat.Prime 1001003 := by norm_num
theorem hc11001003 : (K28Cubic.c1 : ZMod 1001003) ≠ 0 := by decide
theorem hpExp1001003 : ¬ 1001003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001027 : Nat.Prime 1001027 := by norm_num
theorem hc11001027 : (K28Cubic.c1 : ZMod 1001027) ≠ 0 := by decide
theorem hpExp1001027 : ¬ 1001027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001041 : Nat.Prime 1001041 := by norm_num
theorem hc11001041 : (K28Cubic.c1 : ZMod 1001041) ≠ 0 := by decide
theorem hpExp1001041 : ¬ 1001041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001081 : Nat.Prime 1001081 := by norm_num
theorem hc11001081 : (K28Cubic.c1 : ZMod 1001081) ≠ 0 := by decide
theorem hpExp1001081 : ¬ 1001081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001087 : Nat.Prime 1001087 := by norm_num
theorem hc11001087 : (K28Cubic.c1 : ZMod 1001087) ≠ 0 := by decide
theorem hpExp1001087 : ¬ 1001087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001089 : Nat.Prime 1001089 := by norm_num
theorem hc11001089 : (K28Cubic.c1 : ZMod 1001089) ≠ 0 := by decide
theorem hpExp1001089 : ¬ 1001089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001153 : Nat.Prime 1001153 := by norm_num
theorem hc11001153 : (K28Cubic.c1 : ZMod 1001153) ≠ 0 := by decide
theorem hpExp1001153 : ¬ 1001153 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001153 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001173 : Nat.Prime 1001173 := by norm_num
theorem hc11001173 : (K28Cubic.c1 : ZMod 1001173) ≠ 0 := by decide
theorem hpExp1001173 : ¬ 1001173 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001173 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001177 : Nat.Prime 1001177 := by norm_num
theorem hc11001177 : (K28Cubic.c1 : ZMod 1001177) ≠ 0 := by decide
theorem hpExp1001177 : ¬ 1001177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001191 : Nat.Prime 1001191 := by norm_num
theorem hc11001191 : (K28Cubic.c1 : ZMod 1001191) ≠ 0 := by decide
theorem hpExp1001191 : ¬ 1001191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001197 : Nat.Prime 1001197 := by norm_num
theorem hc11001197 : (K28Cubic.c1 : ZMod 1001197) ≠ 0 := by decide
theorem hpExp1001197 : ¬ 1001197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001219 : Nat.Prime 1001219 := by norm_num
theorem hc11001219 : (K28Cubic.c1 : ZMod 1001219) ≠ 0 := by decide
theorem hpExp1001219 : ¬ 1001219 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001219 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001291 : Nat.Prime 1001291 := by norm_num
theorem hc11001291 : (K28Cubic.c1 : ZMod 1001291) ≠ 0 := by decide
theorem hpExp1001291 : ¬ 1001291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001303 : Nat.Prime 1001303 := by norm_num
theorem hc11001303 : (K28Cubic.c1 : ZMod 1001303) ≠ 0 := by decide
theorem hpExp1001303 : ¬ 1001303 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001303 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001311 : Nat.Prime 1001311 := by norm_num
theorem hc11001311 : (K28Cubic.c1 : ZMod 1001311) ≠ 0 := by decide
theorem hpExp1001311 : ¬ 1001311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001323 : Nat.Prime 1001323 := by norm_num
theorem hc11001323 : (K28Cubic.c1 : ZMod 1001323) ≠ 0 := by decide
theorem hpExp1001323 : ¬ 1001323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001327 : Nat.Prime 1001327 := by norm_num
theorem hc11001327 : (K28Cubic.c1 : ZMod 1001327) ≠ 0 := by decide
theorem hpExp1001327 : ¬ 1001327 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001327 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001347 : Nat.Prime 1001347 := by norm_num
theorem hc11001347 : (K28Cubic.c1 : ZMod 1001347) ≠ 0 := by decide
theorem hpExp1001347 : ¬ 1001347 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001347 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001353 : Nat.Prime 1001353 := by norm_num
theorem hc11001353 : (K28Cubic.c1 : ZMod 1001353) ≠ 0 := by decide
theorem hpExp1001353 : ¬ 1001353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001369 : Nat.Prime 1001369 := by norm_num
theorem hc11001369 : (K28Cubic.c1 : ZMod 1001369) ≠ 0 := by decide
theorem hpExp1001369 : ¬ 1001369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001381 : Nat.Prime 1001381 := by norm_num
theorem hc11001381 : (K28Cubic.c1 : ZMod 1001381) ≠ 0 := by decide
theorem hpExp1001381 : ¬ 1001381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001387 : Nat.Prime 1001387 := by norm_num
theorem hc11001387 : (K28Cubic.c1 : ZMod 1001387) ≠ 0 := by decide
theorem hpExp1001387 : ¬ 1001387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001389 : Nat.Prime 1001389 := by norm_num
theorem hc11001389 : (K28Cubic.c1 : ZMod 1001389) ≠ 0 := by decide
theorem hpExp1001389 : ¬ 1001389 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001389 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001411 : Nat.Prime 1001411 := by norm_num
theorem hc11001411 : (K28Cubic.c1 : ZMod 1001411) ≠ 0 := by decide
theorem hpExp1001411 : ¬ 1001411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001459 : Nat.Prime 1001459 := by norm_num
theorem hc11001459 : (K28Cubic.c1 : ZMod 1001459) ≠ 0 := by decide
theorem hpExp1001459 : ¬ 1001459 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001459 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001467 : Nat.Prime 1001467 := by norm_num
theorem hc11001467 : (K28Cubic.c1 : ZMod 1001467) ≠ 0 := by decide
theorem hpExp1001467 : ¬ 1001467 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001467 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001491 : Nat.Prime 1001491 := by norm_num
theorem hc11001491 : (K28Cubic.c1 : ZMod 1001491) ≠ 0 := by decide
theorem hpExp1001491 : ¬ 1001491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001551 : Nat.Prime 1001551 := by norm_num
theorem hc11001551 : (K28Cubic.c1 : ZMod 1001551) ≠ 0 := by decide
theorem hpExp1001551 : ¬ 1001551 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001551 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001569 : Nat.Prime 1001569 := by norm_num
theorem hc11001569 : (K28Cubic.c1 : ZMod 1001569) ≠ 0 := by decide
theorem hpExp1001569 : ¬ 1001569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001587 : Nat.Prime 1001587 := by norm_num
theorem hc11001587 : (K28Cubic.c1 : ZMod 1001587) ≠ 0 := by decide
theorem hpExp1001587 : ¬ 1001587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001593 : Nat.Prime 1001593 := by norm_num
theorem hc11001593 : (K28Cubic.c1 : ZMod 1001593) ≠ 0 := by decide
theorem hpExp1001593 : ¬ 1001593 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001593 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001621 : Nat.Prime 1001621 := by norm_num
theorem hc11001621 : (K28Cubic.c1 : ZMod 1001621) ≠ 0 := by decide
theorem hpExp1001621 : ¬ 1001621 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001621 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001629 : Nat.Prime 1001629 := by norm_num
theorem hc11001629 : (K28Cubic.c1 : ZMod 1001629) ≠ 0 := by decide
theorem hpExp1001629 : ¬ 1001629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001659 : Nat.Prime 1001659 := by norm_num
theorem hc11001659 : (K28Cubic.c1 : ZMod 1001659) ≠ 0 := by decide
theorem hpExp1001659 : ¬ 1001659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001669 : Nat.Prime 1001669 := by norm_num
theorem hc11001669 : (K28Cubic.c1 : ZMod 1001669) ≠ 0 := by decide
theorem hpExp1001669 : ¬ 1001669 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001669 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001683 : Nat.Prime 1001683 := by norm_num
theorem hc11001683 : (K28Cubic.c1 : ZMod 1001683) ≠ 0 := by decide
theorem hpExp1001683 : ¬ 1001683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001687 : Nat.Prime 1001687 := by norm_num
theorem hc11001687 : (K28Cubic.c1 : ZMod 1001687) ≠ 0 := by decide
theorem hpExp1001687 : ¬ 1001687 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001687 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001743 : Nat.Prime 1001743 := by norm_num
theorem hc11001743 : (K28Cubic.c1 : ZMod 1001743) ≠ 0 := by decide
theorem hpExp1001743 : ¬ 1001743 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001743 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001783 : Nat.Prime 1001783 := by norm_num
theorem hc11001783 : (K28Cubic.c1 : ZMod 1001783) ≠ 0 := by decide
theorem hpExp1001783 : ¬ 1001783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp1001797 : Nat.Prime 1001797 := by norm_num
theorem hc11001797 : (K28Cubic.c1 : ZMod 1001797) ≠ 0 := by decide
theorem hpExp1001797 : ¬ 1001797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 1001797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block78336

/-- Raw-root certificates 78336 through 78591; original columns are stored explicitly. -/
def cert78336 : Fin 256 → RootCert := ![
  { original := ⟨78353, by norm_num⟩, p := 998281, hp := Block78336.hp998281, r := 740288, t := 263792, hrt := by decide, hc1 := Block78336.hc1998281, hpExp := Block78336.hpExp998281, ht := by decide },
  { original := ⟨78354, by norm_num⟩, p := 998287, hp := Block78336.hp998287, r := 435618, t := 298949, hrt := by decide, hc1 := Block78336.hc1998287, hpExp := Block78336.hpExp998287, ht := by decide },
  { original := ⟨78355, by norm_num⟩, p := 998311, hp := Block78336.hp998311, r := 264478, t := 30623, hrt := by decide, hc1 := Block78336.hc1998311, hpExp := Block78336.hpExp998311, ht := by decide },
  { original := ⟨78356, by norm_num⟩, p := 998311, hp := Block78336.hp998311, r := 334255, t := 424062, hrt := by decide, hc1 := Block78336.hc1998311, hpExp := Block78336.hpExp998311, ht := by decide },
  { original := ⟨78357, by norm_num⟩, p := 998311, hp := Block78336.hp998311, r := 539411, t := 543626, hrt := by decide, hc1 := Block78336.hc1998311, hpExp := Block78336.hpExp998311, ht := by decide },
  { original := ⟨78358, by norm_num⟩, p := 998329, hp := Block78336.hp998329, r := 279864, t := 286016, hrt := by decide, hc1 := Block78336.hc1998329, hpExp := Block78336.hpExp998329, ht := by decide },
  { original := ⟨78359, by norm_num⟩, p := 998329, hp := Block78336.hp998329, r := 361094, t := 425965, hrt := by decide, hc1 := Block78336.hc1998329, hpExp := Block78336.hpExp998329, ht := by decide },
  { original := ⟨78360, by norm_num⟩, p := 998329, hp := Block78336.hp998329, r := 416257, t := 286348, hrt := by decide, hc1 := Block78336.hc1998329, hpExp := Block78336.hpExp998329, ht := by decide },
  { original := ⟨78361, by norm_num⟩, p := 998353, hp := Block78336.hp998353, r := 649492, t := 173363, hrt := by decide, hc1 := Block78336.hc1998353, hpExp := Block78336.hpExp998353, ht := by decide },
  { original := ⟨78362, by norm_num⟩, p := 998411, hp := Block78336.hp998411, r := 439335, t := 523213, hrt := by decide, hc1 := Block78336.hc1998411, hpExp := Block78336.hpExp998411, ht := by decide },
  { original := ⟨78363, by norm_num⟩, p := 998429, hp := Block78336.hp998429, r := 912711, t := 909989, hrt := by decide, hc1 := Block78336.hc1998429, hpExp := Block78336.hpExp998429, ht := by decide },
  { original := ⟨78364, by norm_num⟩, p := 998443, hp := Block78336.hp998443, r := 519725, t := 335770, hrt := by decide, hc1 := Block78336.hc1998443, hpExp := Block78336.hpExp998443, ht := by decide },
  { original := ⟨78365, by norm_num⟩, p := 998443, hp := Block78336.hp998443, r := 610143, t := 786182, hrt := by decide, hc1 := Block78336.hc1998443, hpExp := Block78336.hpExp998443, ht := by decide },
  { original := ⟨78366, by norm_num⟩, p := 998443, hp := Block78336.hp998443, r := 749002, t := 874934, hrt := by decide, hc1 := Block78336.hc1998443, hpExp := Block78336.hpExp998443, ht := by decide },
  { original := ⟨78367, by norm_num⟩, p := 998471, hp := Block78336.hp998471, r := 988825, t := 613618, hrt := by decide, hc1 := Block78336.hc1998471, hpExp := Block78336.hpExp998471, ht := by decide },
  { original := ⟨78368, by norm_num⟩, p := 998497, hp := Block78336.hp998497, r := 216789, t := 432595, hrt := by decide, hc1 := Block78336.hc1998497, hpExp := Block78336.hpExp998497, ht := by decide },
  { original := ⟨78369, by norm_num⟩, p := 998497, hp := Block78336.hp998497, r := 435825, t := 374777, hrt := by decide, hc1 := Block78336.hc1998497, hpExp := Block78336.hpExp998497, ht := by decide },
  { original := ⟨78370, by norm_num⟩, p := 998497, hp := Block78336.hp998497, r := 596691, t := 191125, hrt := by decide, hc1 := Block78336.hc1998497, hpExp := Block78336.hpExp998497, ht := by decide },
  { original := ⟨78371, by norm_num⟩, p := 998513, hp := Block78336.hp998513, r := 95488, t := 196261, hrt := by decide, hc1 := Block78336.hc1998513, hpExp := Block78336.hpExp998513, ht := by decide },
  { original := ⟨78372, by norm_num⟩, p := 998513, hp := Block78336.hp998513, r := 343406, t := 665461, hrt := by decide, hc1 := Block78336.hc1998513, hpExp := Block78336.hpExp998513, ht := by decide },
  { original := ⟨78373, by norm_num⟩, p := 998513, hp := Block78336.hp998513, r := 613162, t := 136791, hrt := by decide, hc1 := Block78336.hc1998513, hpExp := Block78336.hpExp998513, ht := by decide },
  { original := ⟨78374, by norm_num⟩, p := 998527, hp := Block78336.hp998527, r := 845594, t := 328780, hrt := by decide, hc1 := Block78336.hc1998527, hpExp := Block78336.hpExp998527, ht := by decide },
  { original := ⟨78375, by norm_num⟩, p := 998537, hp := Block78336.hp998537, r := 630949, t := 482552, hrt := by decide, hc1 := Block78336.hc1998537, hpExp := Block78336.hpExp998537, ht := by decide },
  { original := ⟨78376, by norm_num⟩, p := 998539, hp := Block78336.hp998539, r := 226810, t := 101535, hrt := by decide, hc1 := Block78336.hc1998539, hpExp := Block78336.hpExp998539, ht := by decide },
  { original := ⟨78377, by norm_num⟩, p := 998551, hp := Block78336.hp998551, r := 945589, t := 475892, hrt := by decide, hc1 := Block78336.hc1998551, hpExp := Block78336.hpExp998551, ht := by decide },
  { original := ⟨78378, by norm_num⟩, p := 998623, hp := Block78336.hp998623, r := 406012, t := 873842, hrt := by decide, hc1 := Block78336.hc1998623, hpExp := Block78336.hpExp998623, ht := by decide },
  { original := ⟨78379, by norm_num⟩, p := 998633, hp := Block78336.hp998633, r := 494753, t := 421111, hrt := by decide, hc1 := Block78336.hc1998633, hpExp := Block78336.hpExp998633, ht := by decide },
  { original := ⟨78380, by norm_num⟩, p := 998653, hp := Block78336.hp998653, r := 446265, t := 803858, hrt := by decide, hc1 := Block78336.hc1998653, hpExp := Block78336.hpExp998653, ht := by decide },
  { original := ⟨78381, by norm_num⟩, p := 998681, hp := Block78336.hp998681, r := 315381, t := 481848, hrt := by decide, hc1 := Block78336.hc1998681, hpExp := Block78336.hpExp998681, ht := by decide },
  { original := ⟨78382, by norm_num⟩, p := 998687, hp := Block78336.hp998687, r := 590801, t := 248288, hrt := by decide, hc1 := Block78336.hc1998687, hpExp := Block78336.hpExp998687, ht := by decide },
  { original := ⟨78383, by norm_num⟩, p := 998689, hp := Block78336.hp998689, r := 16748, t := 554923, hrt := by decide, hc1 := Block78336.hc1998689, hpExp := Block78336.hpExp998689, ht := by decide },
  { original := ⟨78384, by norm_num⟩, p := 998717, hp := Block78336.hp998717, r := 462253, t := 353499, hrt := by decide, hc1 := Block78336.hc1998717, hpExp := Block78336.hpExp998717, ht := by decide },
  { original := ⟨78385, by norm_num⟩, p := 998737, hp := Block78336.hp998737, r := 47044, t := 130110, hrt := by decide, hc1 := Block78336.hc1998737, hpExp := Block78336.hpExp998737, ht := by decide },
  { original := ⟨78386, by norm_num⟩, p := 998737, hp := Block78336.hp998737, r := 950671, t := 698282, hrt := by decide, hc1 := Block78336.hc1998737, hpExp := Block78336.hpExp998737, ht := by decide },
  { original := ⟨78387, by norm_num⟩, p := 998737, hp := Block78336.hp998737, r := 975037, t := 170345, hrt := by decide, hc1 := Block78336.hc1998737, hpExp := Block78336.hpExp998737, ht := by decide },
  { original := ⟨78388, by norm_num⟩, p := 998749, hp := Block78336.hp998749, r := 35029, t := 827499, hrt := by decide, hc1 := Block78336.hc1998749, hpExp := Block78336.hpExp998749, ht := by decide },
  { original := ⟨78389, by norm_num⟩, p := 998759, hp := Block78336.hp998759, r := 4988, t := 781330, hrt := by decide, hc1 := Block78336.hc1998759, hpExp := Block78336.hpExp998759, ht := by decide },
  { original := ⟨78390, by norm_num⟩, p := 998759, hp := Block78336.hp998759, r := 698181, t := 444174, hrt := by decide, hc1 := Block78336.hc1998759, hpExp := Block78336.hpExp998759, ht := by decide },
  { original := ⟨78391, by norm_num⟩, p := 998759, hp := Block78336.hp998759, r := 707273, t := 772014, hrt := by decide, hc1 := Block78336.hc1998759, hpExp := Block78336.hpExp998759, ht := by decide },
  { original := ⟨78392, by norm_num⟩, p := 998779, hp := Block78336.hp998779, r := 193663, t := 92317, hrt := by decide, hc1 := Block78336.hc1998779, hpExp := Block78336.hpExp998779, ht := by decide },
  { original := ⟨78393, by norm_num⟩, p := 998779, hp := Block78336.hp998779, r := 821582, t := 541378, hrt := by decide, hc1 := Block78336.hc1998779, hpExp := Block78336.hpExp998779, ht := by decide },
  { original := ⟨78394, by norm_num⟩, p := 998779, hp := Block78336.hp998779, r := 961137, t := 365084, hrt := by decide, hc1 := Block78336.hc1998779, hpExp := Block78336.hpExp998779, ht := by decide },
  { original := ⟨78395, by norm_num⟩, p := 998813, hp := Block78336.hp998813, r := 739612, t := 879424, hrt := by decide, hc1 := Block78336.hc1998813, hpExp := Block78336.hpExp998813, ht := by decide },
  { original := ⟨78396, by norm_num⟩, p := 998813, hp := Block78336.hp998813, r := 834268, t := 615965, hrt := by decide, hc1 := Block78336.hc1998813, hpExp := Block78336.hpExp998813, ht := by decide },
  { original := ⟨78397, by norm_num⟩, p := 998813, hp := Block78336.hp998813, r := 866041, t := 502237, hrt := by decide, hc1 := Block78336.hc1998813, hpExp := Block78336.hpExp998813, ht := by decide },
  { original := ⟨78398, by norm_num⟩, p := 998839, hp := Block78336.hp998839, r := 304987, t := 876277, hrt := by decide, hc1 := Block78336.hc1998839, hpExp := Block78336.hpExp998839, ht := by decide },
  { original := ⟨78399, by norm_num⟩, p := 998839, hp := Block78336.hp998839, r := 545025, t := 656053, hrt := by decide, hc1 := Block78336.hc1998839, hpExp := Block78336.hpExp998839, ht := by decide },
  { original := ⟨78400, by norm_num⟩, p := 998839, hp := Block78336.hp998839, r := 616268, t := 465348, hrt := by decide, hc1 := Block78336.hc1998839, hpExp := Block78336.hpExp998839, ht := by decide },
  { original := ⟨78401, by norm_num⟩, p := 998843, hp := Block78336.hp998843, r := 155334, t := 921862, hrt := by decide, hc1 := Block78336.hc1998843, hpExp := Block78336.hpExp998843, ht := by decide },
  { original := ⟨78402, by norm_num⟩, p := 998843, hp := Block78336.hp998843, r := 474398, t := 991984, hrt := by decide, hc1 := Block78336.hc1998843, hpExp := Block78336.hpExp998843, ht := by decide },
  { original := ⟨78403, by norm_num⟩, p := 998843, hp := Block78336.hp998843, r := 577617, t := 83840, hrt := by decide, hc1 := Block78336.hc1998843, hpExp := Block78336.hpExp998843, ht := by decide },
  { original := ⟨78404, by norm_num⟩, p := 998909, hp := Block78336.hp998909, r := 138122, t := 678880, hrt := by decide, hc1 := Block78336.hc1998909, hpExp := Block78336.hpExp998909, ht := by decide },
  { original := ⟨78405, by norm_num⟩, p := 998917, hp := Block78336.hp998917, r := 46613, t := 833745, hrt := by decide, hc1 := Block78336.hc1998917, hpExp := Block78336.hpExp998917, ht := by decide },
  { original := ⟨78406, by norm_num⟩, p := 998917, hp := Block78336.hp998917, r := 649496, t := 351895, hrt := by decide, hc1 := Block78336.hc1998917, hpExp := Block78336.hpExp998917, ht := by decide },
  { original := ⟨78407, by norm_num⟩, p := 998917, hp := Block78336.hp998917, r := 814397, t := 812194, hrt := by decide, hc1 := Block78336.hc1998917, hpExp := Block78336.hpExp998917, ht := by decide },
  { original := ⟨78408, by norm_num⟩, p := 998927, hp := Block78336.hp998927, r := 740143, t := 343046, hrt := by decide, hc1 := Block78336.hc1998927, hpExp := Block78336.hpExp998927, ht := by decide },
  { original := ⟨78409, by norm_num⟩, p := 998941, hp := Block78336.hp998941, r := 745585, t := 464422, hrt := by decide, hc1 := Block78336.hc1998941, hpExp := Block78336.hpExp998941, ht := by decide },
  { original := ⟨78410, by norm_num⟩, p := 998947, hp := Block78336.hp998947, r := 421703, t := 222683, hrt := by decide, hc1 := Block78336.hc1998947, hpExp := Block78336.hpExp998947, ht := by decide },
  { original := ⟨78411, by norm_num⟩, p := 998951, hp := Block78336.hp998951, r := 944633, t := 814208, hrt := by decide, hc1 := Block78336.hc1998951, hpExp := Block78336.hpExp998951, ht := by decide },
  { original := ⟨78412, by norm_num⟩, p := 998957, hp := Block78336.hp998957, r := 361705, t := 166071, hrt := by decide, hc1 := Block78336.hc1998957, hpExp := Block78336.hpExp998957, ht := by decide },
  { original := ⟨78413, by norm_num⟩, p := 998957, hp := Block78336.hp998957, r := 785935, t := 808404, hrt := by decide, hc1 := Block78336.hc1998957, hpExp := Block78336.hpExp998957, ht := by decide },
  { original := ⟨78414, by norm_num⟩, p := 998957, hp := Block78336.hp998957, r := 892520, t := 24482, hrt := by decide, hc1 := Block78336.hc1998957, hpExp := Block78336.hpExp998957, ht := by decide },
  { original := ⟨78415, by norm_num⟩, p := 998969, hp := Block78336.hp998969, r := 654861, t := 228916, hrt := by decide, hc1 := Block78336.hc1998969, hpExp := Block78336.hpExp998969, ht := by decide },
  { original := ⟨78416, by norm_num⟩, p := 998989, hp := Block78336.hp998989, r := 892291, t := 418306, hrt := by decide, hc1 := Block78336.hc1998989, hpExp := Block78336.hpExp998989, ht := by decide },
  { original := ⟨78417, by norm_num⟩, p := 999007, hp := Block78336.hp999007, r := 227366, t := 829513, hrt := by decide, hc1 := Block78336.hc1999007, hpExp := Block78336.hpExp999007, ht := by decide },
  { original := ⟨78418, by norm_num⟩, p := 999007, hp := Block78336.hp999007, r := 776423, t := 440573, hrt := by decide, hc1 := Block78336.hc1999007, hpExp := Block78336.hpExp999007, ht := by decide },
  { original := ⟨78419, by norm_num⟩, p := 999007, hp := Block78336.hp999007, r := 851460, t := 727928, hrt := by decide, hc1 := Block78336.hc1999007, hpExp := Block78336.hpExp999007, ht := by decide },
  { original := ⟨78420, by norm_num⟩, p := 999043, hp := Block78336.hp999043, r := 387486, t := 411433, hrt := by decide, hc1 := Block78336.hc1999043, hpExp := Block78336.hpExp999043, ht := by decide },
  { original := ⟨78421, by norm_num⟩, p := 999043, hp := Block78336.hp999043, r := 546323, t := 1299, hrt := by decide, hc1 := Block78336.hc1999043, hpExp := Block78336.hpExp999043, ht := by decide },
  { original := ⟨78422, by norm_num⟩, p := 999043, hp := Block78336.hp999043, r := 595249, t := 586311, hrt := by decide, hc1 := Block78336.hc1999043, hpExp := Block78336.hpExp999043, ht := by decide },
  { original := ⟨78423, by norm_num⟩, p := 999067, hp := Block78336.hp999067, r := 195582, t := 736624, hrt := by decide, hc1 := Block78336.hc1999067, hpExp := Block78336.hpExp999067, ht := by decide },
  { original := ⟨78424, by norm_num⟩, p := 999083, hp := Block78336.hp999083, r := 618919, t := 932777, hrt := by decide, hc1 := Block78336.hc1999083, hpExp := Block78336.hpExp999083, ht := by decide },
  { original := ⟨78425, by norm_num⟩, p := 999091, hp := Block78336.hp999091, r := 254241, t := 510787, hrt := by decide, hc1 := Block78336.hc1999091, hpExp := Block78336.hpExp999091, ht := by decide },
  { original := ⟨78426, by norm_num⟩, p := 999091, hp := Block78336.hp999091, r := 729200, t := 697419, hrt := by decide, hc1 := Block78336.hc1999091, hpExp := Block78336.hpExp999091, ht := by decide },
  { original := ⟨78427, by norm_num⟩, p := 999091, hp := Block78336.hp999091, r := 924486, t := 789976, hrt := by decide, hc1 := Block78336.hc1999091, hpExp := Block78336.hpExp999091, ht := by decide },
  { original := ⟨78428, by norm_num⟩, p := 999101, hp := Block78336.hp999101, r := 381583, t := 234976, hrt := by decide, hc1 := Block78336.hc1999101, hpExp := Block78336.hpExp999101, ht := by decide },
  { original := ⟨78429, by norm_num⟩, p := 999101, hp := Block78336.hp999101, r := 410386, t := 150867, hrt := by decide, hc1 := Block78336.hc1999101, hpExp := Block78336.hpExp999101, ht := by decide },
  { original := ⟨78430, by norm_num⟩, p := 999101, hp := Block78336.hp999101, r := 739493, t := 613258, hrt := by decide, hc1 := Block78336.hc1999101, hpExp := Block78336.hpExp999101, ht := by decide },
  { original := ⟨78431, by norm_num⟩, p := 999133, hp := Block78336.hp999133, r := 579097, t := 302360, hrt := by decide, hc1 := Block78336.hc1999133, hpExp := Block78336.hpExp999133, ht := by decide },
  { original := ⟨78432, by norm_num⟩, p := 999149, hp := Block78336.hp999149, r := 686133, t := 695607, hrt := by decide, hc1 := Block78336.hc1999149, hpExp := Block78336.hpExp999149, ht := by decide },
  { original := ⟨78433, by norm_num⟩, p := 999169, hp := Block78336.hp999169, r := 433453, t := 813688, hrt := by decide, hc1 := Block78336.hc1999169, hpExp := Block78336.hpExp999169, ht := by decide },
  { original := ⟨78434, by norm_num⟩, p := 999181, hp := Block78336.hp999181, r := 95981, t := 465116, hrt := by decide, hc1 := Block78336.hc1999181, hpExp := Block78336.hpExp999181, ht := by decide },
  { original := ⟨78435, by norm_num⟩, p := 999181, hp := Block78336.hp999181, r := 218931, t := 86775, hrt := by decide, hc1 := Block78336.hc1999181, hpExp := Block78336.hpExp999181, ht := by decide },
  { original := ⟨78436, by norm_num⟩, p := 999181, hp := Block78336.hp999181, r := 425436, t := 447290, hrt := by decide, hc1 := Block78336.hc1999181, hpExp := Block78336.hpExp999181, ht := by decide },
  { original := ⟨78437, by norm_num⟩, p := 999199, hp := Block78336.hp999199, r := 197043, t := 953217, hrt := by decide, hc1 := Block78336.hc1999199, hpExp := Block78336.hpExp999199, ht := by decide },
  { original := ⟨78438, by norm_num⟩, p := 999221, hp := Block78336.hp999221, r := 58574, t := 842840, hrt := by decide, hc1 := Block78336.hc1999221, hpExp := Block78336.hpExp999221, ht := by decide },
  { original := ⟨78439, by norm_num⟩, p := 999221, hp := Block78336.hp999221, r := 176488, t := 570947, hrt := by decide, hc1 := Block78336.hc1999221, hpExp := Block78336.hpExp999221, ht := by decide },
  { original := ⟨78440, by norm_num⟩, p := 999221, hp := Block78336.hp999221, r := 422185, t := 584655, hrt := by decide, hc1 := Block78336.hc1999221, hpExp := Block78336.hpExp999221, ht := by decide },
  { original := ⟨78441, by norm_num⟩, p := 999307, hp := Block78336.hp999307, r := 397230, t := 613636, hrt := by decide, hc1 := Block78336.hc1999307, hpExp := Block78336.hpExp999307, ht := by decide },
  { original := ⟨78442, by norm_num⟩, p := 999307, hp := Block78336.hp999307, r := 429306, t := 621771, hrt := by decide, hc1 := Block78336.hc1999307, hpExp := Block78336.hpExp999307, ht := by decide },
  { original := ⟨78443, by norm_num⟩, p := 999307, hp := Block78336.hp999307, r := 952219, t := 763207, hrt := by decide, hc1 := Block78336.hc1999307, hpExp := Block78336.hpExp999307, ht := by decide },
  { original := ⟨78444, by norm_num⟩, p := 999329, hp := Block78336.hp999329, r := 658479, t := 816637, hrt := by decide, hc1 := Block78336.hc1999329, hpExp := Block78336.hpExp999329, ht := by decide },
  { original := ⟨78445, by norm_num⟩, p := 999331, hp := Block78336.hp999331, r := 711766, t := 750144, hrt := by decide, hc1 := Block78336.hc1999331, hpExp := Block78336.hpExp999331, ht := by decide },
  { original := ⟨78446, by norm_num⟩, p := 999359, hp := Block78336.hp999359, r := 39819, t := 141296, hrt := by decide, hc1 := Block78336.hc1999359, hpExp := Block78336.hpExp999359, ht := by decide },
  { original := ⟨78447, by norm_num⟩, p := 999377, hp := Block78336.hp999377, r := 174674, t := 95286, hrt := by decide, hc1 := Block78336.hc1999377, hpExp := Block78336.hpExp999377, ht := by decide },
  { original := ⟨78448, by norm_num⟩, p := 999389, hp := Block78336.hp999389, r := 384074, t := 222849, hrt := by decide, hc1 := Block78336.hc1999389, hpExp := Block78336.hpExp999389, ht := by decide },
  { original := ⟨78449, by norm_num⟩, p := 999451, hp := Block78336.hp999451, r := 287612, t := 50264, hrt := by decide, hc1 := Block78336.hc1999451, hpExp := Block78336.hpExp999451, ht := by decide },
  { original := ⟨78450, by norm_num⟩, p := 999491, hp := Block78336.hp999491, r := 100403, t := 940323, hrt := by decide, hc1 := Block78336.hc1999491, hpExp := Block78336.hpExp999491, ht := by decide },
  { original := ⟨78451, by norm_num⟩, p := 999499, hp := Block78336.hp999499, r := 403134, t := 554534, hrt := by decide, hc1 := Block78336.hc1999499, hpExp := Block78336.hpExp999499, ht := by decide },
  { original := ⟨78452, by norm_num⟩, p := 999529, hp := Block78336.hp999529, r := 426345, t := 641213, hrt := by decide, hc1 := Block78336.hc1999529, hpExp := Block78336.hpExp999529, ht := by decide },
  { original := ⟨78453, by norm_num⟩, p := 999541, hp := Block78336.hp999541, r := 22537, t := 232669, hrt := by decide, hc1 := Block78336.hc1999541, hpExp := Block78336.hpExp999541, ht := by decide },
  { original := ⟨78454, by norm_num⟩, p := 999541, hp := Block78336.hp999541, r := 471173, t := 177651, hrt := by decide, hc1 := Block78336.hc1999541, hpExp := Block78336.hpExp999541, ht := by decide },
  { original := ⟨78455, by norm_num⟩, p := 999541, hp := Block78336.hp999541, r := 640605, t := 589221, hrt := by decide, hc1 := Block78336.hc1999541, hpExp := Block78336.hpExp999541, ht := by decide },
  { original := ⟨78456, by norm_num⟩, p := 999553, hp := Block78336.hp999553, r := 880260, t := 304497, hrt := by decide, hc1 := Block78336.hc1999553, hpExp := Block78336.hpExp999553, ht := by decide },
  { original := ⟨78457, by norm_num⟩, p := 999563, hp := Block78336.hp999563, r := 247450, t := 808753, hrt := by decide, hc1 := Block78336.hc1999563, hpExp := Block78336.hpExp999563, ht := by decide },
  { original := ⟨78458, by norm_num⟩, p := 999563, hp := Block78336.hp999563, r := 299167, t := 891541, hrt := by decide, hc1 := Block78336.hc1999563, hpExp := Block78336.hpExp999563, ht := by decide },
  { original := ⟨78459, by norm_num⟩, p := 999563, hp := Block78336.hp999563, r := 784200, t := 298832, hrt := by decide, hc1 := Block78336.hc1999563, hpExp := Block78336.hpExp999563, ht := by decide },
  { original := ⟨78460, by norm_num⟩, p := 999611, hp := Block78336.hp999611, r := 14324, t := 342666, hrt := by decide, hc1 := Block78336.hc1999611, hpExp := Block78336.hpExp999611, ht := by decide },
  { original := ⟨78461, by norm_num⟩, p := 999611, hp := Block78336.hp999611, r := 231862, t := 448518, hrt := by decide, hc1 := Block78336.hc1999611, hpExp := Block78336.hpExp999611, ht := by decide },
  { original := ⟨78462, by norm_num⟩, p := 999611, hp := Block78336.hp999611, r := 284526, t := 208427, hrt := by decide, hc1 := Block78336.hc1999611, hpExp := Block78336.hpExp999611, ht := by decide },
  { original := ⟨78463, by norm_num⟩, p := 999623, hp := Block78336.hp999623, r := 427384, t := 618641, hrt := by decide, hc1 := Block78336.hc1999623, hpExp := Block78336.hpExp999623, ht := by decide },
  { original := ⟨78464, by norm_num⟩, p := 999631, hp := Block78336.hp999631, r := 751249, t := 309061, hrt := by decide, hc1 := Block78336.hc1999631, hpExp := Block78336.hpExp999631, ht := by decide },
  { original := ⟨78465, by norm_num⟩, p := 999667, hp := Block78336.hp999667, r := 300124, t := 620179, hrt := by decide, hc1 := Block78336.hc1999667, hpExp := Block78336.hpExp999667, ht := by decide },
  { original := ⟨78466, by norm_num⟩, p := 999671, hp := Block78336.hp999671, r := 20636, t := 554826, hrt := by decide, hc1 := Block78336.hc1999671, hpExp := Block78336.hpExp999671, ht := by decide },
  { original := ⟨78467, by norm_num⟩, p := 999683, hp := Block78336.hp999683, r := 484814, t := 7357, hrt := by decide, hc1 := Block78336.hc1999683, hpExp := Block78336.hpExp999683, ht := by decide },
  { original := ⟨78468, by norm_num⟩, p := 999749, hp := Block78336.hp999749, r := 347701, t := 569170, hrt := by decide, hc1 := Block78336.hc1999749, hpExp := Block78336.hpExp999749, ht := by decide },
  { original := ⟨78469, by norm_num⟩, p := 999763, hp := Block78336.hp999763, r := 330896, t := 859924, hrt := by decide, hc1 := Block78336.hc1999763, hpExp := Block78336.hpExp999763, ht := by decide },
  { original := ⟨78470, by norm_num⟩, p := 999773, hp := Block78336.hp999773, r := 104471, t := 931431, hrt := by decide, hc1 := Block78336.hc1999773, hpExp := Block78336.hpExp999773, ht := by decide },
  { original := ⟨78471, by norm_num⟩, p := 999773, hp := Block78336.hp999773, r := 421932, t := 629060, hrt := by decide, hc1 := Block78336.hc1999773, hpExp := Block78336.hpExp999773, ht := by decide },
  { original := ⟨78472, by norm_num⟩, p := 999773, hp := Block78336.hp999773, r := 870960, t := 439055, hrt := by decide, hc1 := Block78336.hc1999773, hpExp := Block78336.hpExp999773, ht := by decide },
  { original := ⟨78473, by norm_num⟩, p := 999809, hp := Block78336.hp999809, r := 722816, t := 444514, hrt := by decide, hc1 := Block78336.hc1999809, hpExp := Block78336.hpExp999809, ht := by decide },
  { original := ⟨78474, by norm_num⟩, p := 999853, hp := Block78336.hp999853, r := 679316, t := 649478, hrt := by decide, hc1 := Block78336.hc1999853, hpExp := Block78336.hpExp999853, ht := by decide },
  { original := ⟨78475, by norm_num⟩, p := 999863, hp := Block78336.hp999863, r := 687413, t := 468160, hrt := by decide, hc1 := Block78336.hc1999863, hpExp := Block78336.hpExp999863, ht := by decide },
  { original := ⟨78476, by norm_num⟩, p := 999917, hp := Block78336.hp999917, r := 724189, t := 1123, hrt := by decide, hc1 := Block78336.hc1999917, hpExp := Block78336.hpExp999917, ht := by decide },
  { original := ⟨78477, by norm_num⟩, p := 999959, hp := Block78336.hp999959, r := 867268, t := 891934, hrt := by decide, hc1 := Block78336.hc1999959, hpExp := Block78336.hpExp999959, ht := by decide },
  { original := ⟨78478, by norm_num⟩, p := 1000003, hp := Block78336.hp1000003, r := 183244, t := 489049, hrt := by decide, hc1 := Block78336.hc11000003, hpExp := Block78336.hpExp1000003, ht := by decide },
  { original := ⟨78479, by norm_num⟩, p := 1000033, hp := Block78336.hp1000033, r := 772872, t := 475127, hrt := by decide, hc1 := Block78336.hc11000033, hpExp := Block78336.hpExp1000033, ht := by decide },
  { original := ⟨78480, by norm_num⟩, p := 1000037, hp := Block78336.hp1000037, r := 87273, t := 614140, hrt := by decide, hc1 := Block78336.hc11000037, hpExp := Block78336.hpExp1000037, ht := by decide },
  { original := ⟨78481, by norm_num⟩, p := 1000099, hp := Block78336.hp1000099, r := 317439, t := 422292, hrt := by decide, hc1 := Block78336.hc11000099, hpExp := Block78336.hpExp1000099, ht := by decide },
  { original := ⟨78482, by norm_num⟩, p := 1000099, hp := Block78336.hp1000099, r := 491295, t := 290665, hrt := by decide, hc1 := Block78336.hc11000099, hpExp := Block78336.hpExp1000099, ht := by decide },
  { original := ⟨78483, by norm_num⟩, p := 1000099, hp := Block78336.hp1000099, r := 832797, t := 287142, hrt := by decide, hc1 := Block78336.hc11000099, hpExp := Block78336.hpExp1000099, ht := by decide },
  { original := ⟨78484, by norm_num⟩, p := 1000121, hp := Block78336.hp1000121, r := 973980, t := 115055, hrt := by decide, hc1 := Block78336.hc11000121, hpExp := Block78336.hpExp1000121, ht := by decide },
  { original := ⟨78485, by norm_num⟩, p := 1000159, hp := Block78336.hp1000159, r := 68283, t := 282579, hrt := by decide, hc1 := Block78336.hc11000159, hpExp := Block78336.hpExp1000159, ht := by decide },
  { original := ⟨78486, by norm_num⟩, p := 1000171, hp := Block78336.hp1000171, r := 792983, t := 788776, hrt := by decide, hc1 := Block78336.hc11000171, hpExp := Block78336.hpExp1000171, ht := by decide },
  { original := ⟨78487, by norm_num⟩, p := 1000187, hp := Block78336.hp1000187, r := 160626, t := 400038, hrt := by decide, hc1 := Block78336.hc11000187, hpExp := Block78336.hpExp1000187, ht := by decide },
  { original := ⟨78488, by norm_num⟩, p := 1000193, hp := Block78336.hp1000193, r := 291237, t := 51556, hrt := by decide, hc1 := Block78336.hc11000193, hpExp := Block78336.hpExp1000193, ht := by decide },
  { original := ⟨78489, by norm_num⟩, p := 1000193, hp := Block78336.hp1000193, r := 678647, t := 421246, hrt := by decide, hc1 := Block78336.hc11000193, hpExp := Block78336.hpExp1000193, ht := by decide },
  { original := ⟨78490, by norm_num⟩, p := 1000193, hp := Block78336.hp1000193, r := 746646, t := 527391, hrt := by decide, hc1 := Block78336.hc11000193, hpExp := Block78336.hpExp1000193, ht := by decide },
  { original := ⟨78491, by norm_num⟩, p := 1000199, hp := Block78336.hp1000199, r := 721780, t := 933243, hrt := by decide, hc1 := Block78336.hc11000199, hpExp := Block78336.hpExp1000199, ht := by decide },
  { original := ⟨78492, by norm_num⟩, p := 1000211, hp := Block78336.hp1000211, r := 766996, t := 983107, hrt := by decide, hc1 := Block78336.hc11000211, hpExp := Block78336.hpExp1000211, ht := by decide },
  { original := ⟨78493, by norm_num⟩, p := 1000213, hp := Block78336.hp1000213, r := 575158, t := 730555, hrt := by decide, hc1 := Block78336.hc11000213, hpExp := Block78336.hpExp1000213, ht := by decide },
  { original := ⟨78494, by norm_num⟩, p := 1000231, hp := Block78336.hp1000231, r := 348586, t := 681910, hrt := by decide, hc1 := Block78336.hc11000231, hpExp := Block78336.hpExp1000231, ht := by decide },
  { original := ⟨78495, by norm_num⟩, p := 1000249, hp := Block78336.hp1000249, r := 601072, t := 438731, hrt := by decide, hc1 := Block78336.hc11000249, hpExp := Block78336.hpExp1000249, ht := by decide },
  { original := ⟨78496, by norm_num⟩, p := 1000249, hp := Block78336.hp1000249, r := 736348, t := 89704, hrt := by decide, hc1 := Block78336.hc11000249, hpExp := Block78336.hpExp1000249, ht := by decide },
  { original := ⟨78497, by norm_num⟩, p := 1000249, hp := Block78336.hp1000249, r := 945139, t := 471814, hrt := by decide, hc1 := Block78336.hc11000249, hpExp := Block78336.hpExp1000249, ht := by decide },
  { original := ⟨78498, by norm_num⟩, p := 1000273, hp := Block78336.hp1000273, r := 226318, t := 163823, hrt := by decide, hc1 := Block78336.hc11000273, hpExp := Block78336.hpExp1000273, ht := by decide },
  { original := ⟨78499, by norm_num⟩, p := 1000291, hp := Block78336.hp1000291, r := 445123, t := 818651, hrt := by decide, hc1 := Block78336.hc11000291, hpExp := Block78336.hpExp1000291, ht := by decide },
  { original := ⟨78500, by norm_num⟩, p := 1000303, hp := Block78336.hp1000303, r := 968679, t := 35062, hrt := by decide, hc1 := Block78336.hc11000303, hpExp := Block78336.hpExp1000303, ht := by decide },
  { original := ⟨78501, by norm_num⟩, p := 1000333, hp := Block78336.hp1000333, r := 194429, t := 505168, hrt := by decide, hc1 := Block78336.hc11000333, hpExp := Block78336.hpExp1000333, ht := by decide },
  { original := ⟨78502, by norm_num⟩, p := 1000333, hp := Block78336.hp1000333, r := 341488, t := 954191, hrt := by decide, hc1 := Block78336.hc11000333, hpExp := Block78336.hpExp1000333, ht := by decide },
  { original := ⟨78503, by norm_num⟩, p := 1000333, hp := Block78336.hp1000333, r := 457643, t := 541307, hrt := by decide, hc1 := Block78336.hc11000333, hpExp := Block78336.hpExp1000333, ht := by decide },
  { original := ⟨78504, by norm_num⟩, p := 1000357, hp := Block78336.hp1000357, r := 48235, t := 888897, hrt := by decide, hc1 := Block78336.hc11000357, hpExp := Block78336.hpExp1000357, ht := by decide },
  { original := ⟨78505, by norm_num⟩, p := 1000381, hp := Block78336.hp1000381, r := 295022, t := 717512, hrt := by decide, hc1 := Block78336.hc11000381, hpExp := Block78336.hpExp1000381, ht := by decide },
  { original := ⟨78506, by norm_num⟩, p := 1000397, hp := Block78336.hp1000397, r := 40134, t := 442052, hrt := by decide, hc1 := Block78336.hc11000397, hpExp := Block78336.hpExp1000397, ht := by decide },
  { original := ⟨78507, by norm_num⟩, p := 1000397, hp := Block78336.hp1000397, r := 414343, t := 175914, hrt := by decide, hc1 := Block78336.hc11000397, hpExp := Block78336.hpExp1000397, ht := by decide },
  { original := ⟨78508, by norm_num⟩, p := 1000397, hp := Block78336.hp1000397, r := 563675, t := 382431, hrt := by decide, hc1 := Block78336.hc11000397, hpExp := Block78336.hpExp1000397, ht := by decide },
  { original := ⟨78509, by norm_num⟩, p := 1000403, hp := Block78336.hp1000403, r := 467893, t := 158607, hrt := by decide, hc1 := Block78336.hc11000403, hpExp := Block78336.hpExp1000403, ht := by decide },
  { original := ⟨78510, by norm_num⟩, p := 1000409, hp := Block78336.hp1000409, r := 339938, t := 530356, hrt := by decide, hc1 := Block78336.hc11000409, hpExp := Block78336.hpExp1000409, ht := by decide },
  { original := ⟨78511, by norm_num⟩, p := 1000429, hp := Block78336.hp1000429, r := 206333, t := 756151, hrt := by decide, hc1 := Block78336.hc11000429, hpExp := Block78336.hpExp1000429, ht := by decide },
  { original := ⟨78512, by norm_num⟩, p := 1000453, hp := Block78336.hp1000453, r := 820811, t := 167221, hrt := by decide, hc1 := Block78336.hc11000453, hpExp := Block78336.hpExp1000453, ht := by decide },
  { original := ⟨78513, by norm_num⟩, p := 1000507, hp := Block78336.hp1000507, r := 475077, t := 355496, hrt := by decide, hc1 := Block78336.hc11000507, hpExp := Block78336.hpExp1000507, ht := by decide },
  { original := ⟨78514, by norm_num⟩, p := 1000537, hp := Block78336.hp1000537, r := 485407, t := 997070, hrt := by decide, hc1 := Block78336.hc11000537, hpExp := Block78336.hpExp1000537, ht := by decide },
  { original := ⟨78515, by norm_num⟩, p := 1000577, hp := Block78336.hp1000577, r := 397276, t := 522017, hrt := by decide, hc1 := Block78336.hc11000577, hpExp := Block78336.hpExp1000577, ht := by decide },
  { original := ⟨78516, by norm_num⟩, p := 1000579, hp := Block78336.hp1000579, r := 401740, t := 8450, hrt := by decide, hc1 := Block78336.hc11000579, hpExp := Block78336.hpExp1000579, ht := by decide },
  { original := ⟨78517, by norm_num⟩, p := 1000619, hp := Block78336.hp1000619, r := 641121, t := 311067, hrt := by decide, hc1 := Block78336.hc11000619, hpExp := Block78336.hpExp1000619, ht := by decide },
  { original := ⟨78518, by norm_num⟩, p := 1000639, hp := Block78336.hp1000639, r := 591202, t := 262847, hrt := by decide, hc1 := Block78336.hc11000639, hpExp := Block78336.hpExp1000639, ht := by decide },
  { original := ⟨78519, by norm_num⟩, p := 1000651, hp := Block78336.hp1000651, r := 699934, t := 237083, hrt := by decide, hc1 := Block78336.hc11000651, hpExp := Block78336.hpExp1000651, ht := by decide },
  { original := ⟨78520, by norm_num⟩, p := 1000669, hp := Block78336.hp1000669, r := 393, t := 338074, hrt := by decide, hc1 := Block78336.hc11000669, hpExp := Block78336.hpExp1000669, ht := by decide },
  { original := ⟨78521, by norm_num⟩, p := 1000679, hp := Block78336.hp1000679, r := 134427, t := 459498, hrt := by decide, hc1 := Block78336.hc11000679, hpExp := Block78336.hpExp1000679, ht := by decide },
  { original := ⟨78522, by norm_num⟩, p := 1000691, hp := Block78336.hp1000691, r := 712416, t := 682729, hrt := by decide, hc1 := Block78336.hc11000691, hpExp := Block78336.hpExp1000691, ht := by decide },
  { original := ⟨78523, by norm_num⟩, p := 1000763, hp := Block78336.hp1000763, r := 769812, t := 38959, hrt := by decide, hc1 := Block78336.hc11000763, hpExp := Block78336.hpExp1000763, ht := by decide },
  { original := ⟨78524, by norm_num⟩, p := 1000793, hp := Block78336.hp1000793, r := 543475, t := 549578, hrt := by decide, hc1 := Block78336.hc11000793, hpExp := Block78336.hpExp1000793, ht := by decide },
  { original := ⟨78525, by norm_num⟩, p := 1000793, hp := Block78336.hp1000793, r := 773324, t := 427283, hrt := by decide, hc1 := Block78336.hc11000793, hpExp := Block78336.hpExp1000793, ht := by decide },
  { original := ⟨78526, by norm_num⟩, p := 1000793, hp := Block78336.hp1000793, r := 975646, t := 23932, hrt := by decide, hc1 := Block78336.hc11000793, hpExp := Block78336.hpExp1000793, ht := by decide },
  { original := ⟨78527, by norm_num⟩, p := 1000829, hp := Block78336.hp1000829, r := 659752, t := 473118, hrt := by decide, hc1 := Block78336.hc11000829, hpExp := Block78336.hpExp1000829, ht := by decide },
  { original := ⟨78528, by norm_num⟩, p := 1000847, hp := Block78336.hp1000847, r := 48599, t := 80732, hrt := by decide, hc1 := Block78336.hc11000847, hpExp := Block78336.hpExp1000847, ht := by decide },
  { original := ⟨78529, by norm_num⟩, p := 1000849, hp := Block78336.hp1000849, r := 215383, t := 988772, hrt := by decide, hc1 := Block78336.hc11000849, hpExp := Block78336.hpExp1000849, ht := by decide },
  { original := ⟨78530, by norm_num⟩, p := 1000849, hp := Block78336.hp1000849, r := 536172, t := 520970, hrt := by decide, hc1 := Block78336.hc11000849, hpExp := Block78336.hpExp1000849, ht := by decide },
  { original := ⟨78531, by norm_num⟩, p := 1000849, hp := Block78336.hp1000849, r := 705356, t := 491956, hrt := by decide, hc1 := Block78336.hc11000849, hpExp := Block78336.hpExp1000849, ht := by decide },
  { original := ⟨78532, by norm_num⟩, p := 1000859, hp := Block78336.hp1000859, r := 96534, t := 869865, hrt := by decide, hc1 := Block78336.hc11000859, hpExp := Block78336.hpExp1000859, ht := by decide },
  { original := ⟨78533, by norm_num⟩, p := 1000859, hp := Block78336.hp1000859, r := 112947, t := 609141, hrt := by decide, hc1 := Block78336.hc11000859, hpExp := Block78336.hpExp1000859, ht := by decide },
  { original := ⟨78534, by norm_num⟩, p := 1000859, hp := Block78336.hp1000859, r := 945247, t := 522712, hrt := by decide, hc1 := Block78336.hc11000859, hpExp := Block78336.hpExp1000859, ht := by decide },
  { original := ⟨78535, by norm_num⟩, p := 1000861, hp := Block78336.hp1000861, r := 714275, t := 763374, hrt := by decide, hc1 := Block78336.hc11000861, hpExp := Block78336.hpExp1000861, ht := by decide },
  { original := ⟨78536, by norm_num⟩, p := 1000889, hp := Block78336.hp1000889, r := 308339, t := 656917, hrt := by decide, hc1 := Block78336.hc11000889, hpExp := Block78336.hpExp1000889, ht := by decide },
  { original := ⟨78537, by norm_num⟩, p := 1000907, hp := Block78336.hp1000907, r := 943578, t := 157924, hrt := by decide, hc1 := Block78336.hc11000907, hpExp := Block78336.hpExp1000907, ht := by decide },
  { original := ⟨78538, by norm_num⟩, p := 1000931, hp := Block78336.hp1000931, r := 637803, t := 813529, hrt := by decide, hc1 := Block78336.hc11000931, hpExp := Block78336.hpExp1000931, ht := by decide },
  { original := ⟨78539, by norm_num⟩, p := 1000969, hp := Block78336.hp1000969, r := 601448, t := 682252, hrt := by decide, hc1 := Block78336.hc11000969, hpExp := Block78336.hpExp1000969, ht := by decide },
  { original := ⟨78540, by norm_num⟩, p := 1000973, hp := Block78336.hp1000973, r := 107264, t := 477901, hrt := by decide, hc1 := Block78336.hc11000973, hpExp := Block78336.hpExp1000973, ht := by decide },
  { original := ⟨78541, by norm_num⟩, p := 1001003, hp := Block78336.hp1001003, r := 531877, t := 593134, hrt := by decide, hc1 := Block78336.hc11001003, hpExp := Block78336.hpExp1001003, ht := by decide },
  { original := ⟨78542, by norm_num⟩, p := 1001003, hp := Block78336.hp1001003, r := 632195, t := 870966, hrt := by decide, hc1 := Block78336.hc11001003, hpExp := Block78336.hpExp1001003, ht := by decide },
  { original := ⟨78543, by norm_num⟩, p := 1001003, hp := Block78336.hp1001003, r := 908486, t := 537906, hrt := by decide, hc1 := Block78336.hc11001003, hpExp := Block78336.hpExp1001003, ht := by decide },
  { original := ⟨78544, by norm_num⟩, p := 1001027, hp := Block78336.hp1001027, r := 141905, t := 372634, hrt := by decide, hc1 := Block78336.hc11001027, hpExp := Block78336.hpExp1001027, ht := by decide },
  { original := ⟨78545, by norm_num⟩, p := 1001041, hp := Block78336.hp1001041, r := 853013, t := 839966, hrt := by decide, hc1 := Block78336.hc11001041, hpExp := Block78336.hpExp1001041, ht := by decide },
  { original := ⟨78546, by norm_num⟩, p := 1001081, hp := Block78336.hp1001081, r := 534733, t := 273896, hrt := by decide, hc1 := Block78336.hc11001081, hpExp := Block78336.hpExp1001081, ht := by decide },
  { original := ⟨78547, by norm_num⟩, p := 1001087, hp := Block78336.hp1001087, r := 15799, t := 367454, hrt := by decide, hc1 := Block78336.hc11001087, hpExp := Block78336.hpExp1001087, ht := by decide },
  { original := ⟨78548, by norm_num⟩, p := 1001087, hp := Block78336.hp1001087, r := 136869, t := 880871, hrt := by decide, hc1 := Block78336.hc11001087, hpExp := Block78336.hpExp1001087, ht := by decide },
  { original := ⟨78549, by norm_num⟩, p := 1001087, hp := Block78336.hp1001087, r := 927384, t := 753849, hrt := by decide, hc1 := Block78336.hc11001087, hpExp := Block78336.hpExp1001087, ht := by decide },
  { original := ⟨78550, by norm_num⟩, p := 1001089, hp := Block78336.hp1001089, r := 701215, t := 132150, hrt := by decide, hc1 := Block78336.hc11001089, hpExp := Block78336.hpExp1001089, ht := by decide },
  { original := ⟨78551, by norm_num⟩, p := 1001153, hp := Block78336.hp1001153, r := 205866, t := 944019, hrt := by decide, hc1 := Block78336.hc11001153, hpExp := Block78336.hpExp1001153, ht := by decide },
  { original := ⟨78552, by norm_num⟩, p := 1001153, hp := Block78336.hp1001153, r := 599900, t := 170324, hrt := by decide, hc1 := Block78336.hc11001153, hpExp := Block78336.hpExp1001153, ht := by decide },
  { original := ⟨78553, by norm_num⟩, p := 1001153, hp := Block78336.hp1001153, r := 635431, t := 887963, hrt := by decide, hc1 := Block78336.hc11001153, hpExp := Block78336.hpExp1001153, ht := by decide },
  { original := ⟨78554, by norm_num⟩, p := 1001173, hp := Block78336.hp1001173, r := 696153, t := 646923, hrt := by decide, hc1 := Block78336.hc11001173, hpExp := Block78336.hpExp1001173, ht := by decide },
  { original := ⟨78555, by norm_num⟩, p := 1001177, hp := Block78336.hp1001177, r := 76159, t := 808208, hrt := by decide, hc1 := Block78336.hc11001177, hpExp := Block78336.hpExp1001177, ht := by decide },
  { original := ⟨78556, by norm_num⟩, p := 1001191, hp := Block78336.hp1001191, r := 767675, t := 246631, hrt := by decide, hc1 := Block78336.hc11001191, hpExp := Block78336.hpExp1001191, ht := by decide },
  { original := ⟨78557, by norm_num⟩, p := 1001197, hp := Block78336.hp1001197, r := 331003, t := 620000, hrt := by decide, hc1 := Block78336.hc11001197, hpExp := Block78336.hpExp1001197, ht := by decide },
  { original := ⟨78558, by norm_num⟩, p := 1001197, hp := Block78336.hp1001197, r := 592257, t := 40494, hrt := by decide, hc1 := Block78336.hc11001197, hpExp := Block78336.hpExp1001197, ht := by decide },
  { original := ⟨78559, by norm_num⟩, p := 1001197, hp := Block78336.hp1001197, r := 667796, t := 340703, hrt := by decide, hc1 := Block78336.hc11001197, hpExp := Block78336.hpExp1001197, ht := by decide },
  { original := ⟨78560, by norm_num⟩, p := 1001219, hp := Block78336.hp1001219, r := 234778, t := 76785, hrt := by decide, hc1 := Block78336.hc11001219, hpExp := Block78336.hpExp1001219, ht := by decide },
  { original := ⟨78561, by norm_num⟩, p := 1001219, hp := Block78336.hp1001219, r := 272282, t := 236082, hrt := by decide, hc1 := Block78336.hc11001219, hpExp := Block78336.hpExp1001219, ht := by decide },
  { original := ⟨78562, by norm_num⟩, p := 1001219, hp := Block78336.hp1001219, r := 873831, t := 688352, hrt := by decide, hc1 := Block78336.hc11001219, hpExp := Block78336.hpExp1001219, ht := by decide },
  { original := ⟨78563, by norm_num⟩, p := 1001291, hp := Block78336.hp1001291, r := 211060, t := 927737, hrt := by decide, hc1 := Block78336.hc11001291, hpExp := Block78336.hpExp1001291, ht := by decide },
  { original := ⟨78564, by norm_num⟩, p := 1001291, hp := Block78336.hp1001291, r := 250415, t := 94969, hrt := by decide, hc1 := Block78336.hc11001291, hpExp := Block78336.hpExp1001291, ht := by decide },
  { original := ⟨78565, by norm_num⟩, p := 1001291, hp := Block78336.hp1001291, r := 864254, t := 979876, hrt := by decide, hc1 := Block78336.hc11001291, hpExp := Block78336.hpExp1001291, ht := by decide },
  { original := ⟨78566, by norm_num⟩, p := 1001303, hp := Block78336.hp1001303, r := 854710, t := 427056, hrt := by decide, hc1 := Block78336.hc11001303, hpExp := Block78336.hpExp1001303, ht := by decide },
  { original := ⟨78567, by norm_num⟩, p := 1001311, hp := Block78336.hp1001311, r := 504240, t := 447697, hrt := by decide, hc1 := Block78336.hc11001311, hpExp := Block78336.hpExp1001311, ht := by decide },
  { original := ⟨78568, by norm_num⟩, p := 1001323, hp := Block78336.hp1001323, r := 432757, t := 761393, hrt := by decide, hc1 := Block78336.hc11001323, hpExp := Block78336.hpExp1001323, ht := by decide },
  { original := ⟨78569, by norm_num⟩, p := 1001327, hp := Block78336.hp1001327, r := 940660, t := 10092, hrt := by decide, hc1 := Block78336.hc11001327, hpExp := Block78336.hpExp1001327, ht := by decide },
  { original := ⟨78570, by norm_num⟩, p := 1001347, hp := Block78336.hp1001347, r := 124302, t := 89645, hrt := by decide, hc1 := Block78336.hc11001347, hpExp := Block78336.hpExp1001347, ht := by decide },
  { original := ⟨78571, by norm_num⟩, p := 1001353, hp := Block78336.hp1001353, r := 495485, t := 953886, hrt := by decide, hc1 := Block78336.hc11001353, hpExp := Block78336.hpExp1001353, ht := by decide },
  { original := ⟨78572, by norm_num⟩, p := 1001353, hp := Block78336.hp1001353, r := 626534, t := 583529, hrt := by decide, hc1 := Block78336.hc11001353, hpExp := Block78336.hpExp1001353, ht := by decide },
  { original := ⟨78573, by norm_num⟩, p := 1001353, hp := Block78336.hp1001353, r := 898015, t := 465291, hrt := by decide, hc1 := Block78336.hc11001353, hpExp := Block78336.hpExp1001353, ht := by decide },
  { original := ⟨78574, by norm_num⟩, p := 1001369, hp := Block78336.hp1001369, r := 160863, t := 851402, hrt := by decide, hc1 := Block78336.hc11001369, hpExp := Block78336.hpExp1001369, ht := by decide },
  { original := ⟨78575, by norm_num⟩, p := 1001381, hp := Block78336.hp1001381, r := 684689, t := 319208, hrt := by decide, hc1 := Block78336.hc11001381, hpExp := Block78336.hpExp1001381, ht := by decide },
  { original := ⟨78576, by norm_num⟩, p := 1001387, hp := Block78336.hp1001387, r := 460222, t := 595189, hrt := by decide, hc1 := Block78336.hc11001387, hpExp := Block78336.hpExp1001387, ht := by decide },
  { original := ⟨78577, by norm_num⟩, p := 1001389, hp := Block78336.hp1001389, r := 460100, t := 491760, hrt := by decide, hc1 := Block78336.hc11001389, hpExp := Block78336.hpExp1001389, ht := by decide },
  { original := ⟨78578, by norm_num⟩, p := 1001411, hp := Block78336.hp1001411, r := 830984, t := 253302, hrt := by decide, hc1 := Block78336.hc11001411, hpExp := Block78336.hpExp1001411, ht := by decide },
  { original := ⟨78579, by norm_num⟩, p := 1001411, hp := Block78336.hp1001411, r := 881049, t := 159468, hrt := by decide, hc1 := Block78336.hc11001411, hpExp := Block78336.hpExp1001411, ht := by decide },
  { original := ⟨78580, by norm_num⟩, p := 1001411, hp := Block78336.hp1001411, r := 930106, t := 588641, hrt := by decide, hc1 := Block78336.hc11001411, hpExp := Block78336.hpExp1001411, ht := by decide },
  { original := ⟨78581, by norm_num⟩, p := 1001459, hp := Block78336.hp1001459, r := 97096, t := 212973, hrt := by decide, hc1 := Block78336.hc11001459, hpExp := Block78336.hpExp1001459, ht := by decide },
  { original := ⟨78582, by norm_num⟩, p := 1001467, hp := Block78336.hp1001467, r := 893389, t := 624247, hrt := by decide, hc1 := Block78336.hc11001467, hpExp := Block78336.hpExp1001467, ht := by decide },
  { original := ⟨78583, by norm_num⟩, p := 1001491, hp := Block78336.hp1001491, r := 153960, t := 436655, hrt := by decide, hc1 := Block78336.hc11001491, hpExp := Block78336.hpExp1001491, ht := by decide },
  { original := ⟨78584, by norm_num⟩, p := 1001491, hp := Block78336.hp1001491, r := 155471, t := 472557, hrt := by decide, hc1 := Block78336.hc11001491, hpExp := Block78336.hpExp1001491, ht := by decide },
  { original := ⟨78585, by norm_num⟩, p := 1001491, hp := Block78336.hp1001491, r := 973196, t := 92279, hrt := by decide, hc1 := Block78336.hc11001491, hpExp := Block78336.hpExp1001491, ht := by decide },
  { original := ⟨78586, by norm_num⟩, p := 1001551, hp := Block78336.hp1001551, r := 310504, t := 251691, hrt := by decide, hc1 := Block78336.hc11001551, hpExp := Block78336.hpExp1001551, ht := by decide },
  { original := ⟨78587, by norm_num⟩, p := 1001551, hp := Block78336.hp1001551, r := 543075, t := 954503, hrt := by decide, hc1 := Block78336.hc11001551, hpExp := Block78336.hpExp1001551, ht := by decide },
  { original := ⟨78588, by norm_num⟩, p := 1001551, hp := Block78336.hp1001551, r := 681813, t := 796908, hrt := by decide, hc1 := Block78336.hc11001551, hpExp := Block78336.hpExp1001551, ht := by decide },
  { original := ⟨78589, by norm_num⟩, p := 1001569, hp := Block78336.hp1001569, r := 886272, t := 183752, hrt := by decide, hc1 := Block78336.hc11001569, hpExp := Block78336.hpExp1001569, ht := by decide },
  { original := ⟨78590, by norm_num⟩, p := 1001587, hp := Block78336.hp1001587, r := 13276, t := 112063, hrt := by decide, hc1 := Block78336.hc11001587, hpExp := Block78336.hpExp1001587, ht := by decide },
  { original := ⟨78591, by norm_num⟩, p := 1001587, hp := Block78336.hp1001587, r := 367355, t := 473804, hrt := by decide, hc1 := Block78336.hc11001587, hpExp := Block78336.hpExp1001587, ht := by decide },
  { original := ⟨78592, by norm_num⟩, p := 1001587, hp := Block78336.hp1001587, r := 518424, t := 415720, hrt := by decide, hc1 := Block78336.hc11001587, hpExp := Block78336.hpExp1001587, ht := by decide },
  { original := ⟨78593, by norm_num⟩, p := 1001593, hp := Block78336.hp1001593, r := 68748, t := 998726, hrt := by decide, hc1 := Block78336.hc11001593, hpExp := Block78336.hpExp1001593, ht := by decide },
  { original := ⟨78594, by norm_num⟩, p := 1001593, hp := Block78336.hp1001593, r := 674421, t := 419303, hrt := by decide, hc1 := Block78336.hc11001593, hpExp := Block78336.hpExp1001593, ht := by decide },
  { original := ⟨78595, by norm_num⟩, p := 1001593, hp := Block78336.hp1001593, r := 945524, t := 585157, hrt := by decide, hc1 := Block78336.hc11001593, hpExp := Block78336.hpExp1001593, ht := by decide },
  { original := ⟨78596, by norm_num⟩, p := 1001621, hp := Block78336.hp1001621, r := 573552, t := 284815, hrt := by decide, hc1 := Block78336.hc11001621, hpExp := Block78336.hpExp1001621, ht := by decide },
  { original := ⟨78597, by norm_num⟩, p := 1001629, hp := Block78336.hp1001629, r := 986363, t := 275797, hrt := by decide, hc1 := Block78336.hc11001629, hpExp := Block78336.hpExp1001629, ht := by decide },
  { original := ⟨78598, by norm_num⟩, p := 1001659, hp := Block78336.hp1001659, r := 865243, t := 623525, hrt := by decide, hc1 := Block78336.hc11001659, hpExp := Block78336.hpExp1001659, ht := by decide },
  { original := ⟨78599, by norm_num⟩, p := 1001669, hp := Block78336.hp1001669, r := 734831, t := 181500, hrt := by decide, hc1 := Block78336.hc11001669, hpExp := Block78336.hpExp1001669, ht := by decide },
  { original := ⟨78600, by norm_num⟩, p := 1001683, hp := Block78336.hp1001683, r := 28495, t := 212888, hrt := by decide, hc1 := Block78336.hc11001683, hpExp := Block78336.hpExp1001683, ht := by decide },
  { original := ⟨78601, by norm_num⟩, p := 1001683, hp := Block78336.hp1001683, r := 78329, t := 77723, hrt := by decide, hc1 := Block78336.hc11001683, hpExp := Block78336.hpExp1001683, ht := by decide },
  { original := ⟨78602, by norm_num⟩, p := 1001683, hp := Block78336.hp1001683, r := 838773, t := 711072, hrt := by decide, hc1 := Block78336.hc11001683, hpExp := Block78336.hpExp1001683, ht := by decide },
  { original := ⟨78603, by norm_num⟩, p := 1001687, hp := Block78336.hp1001687, r := 768717, t := 179118, hrt := by decide, hc1 := Block78336.hc11001687, hpExp := Block78336.hpExp1001687, ht := by decide },
  { original := ⟨78604, by norm_num⟩, p := 1001743, hp := Block78336.hp1001743, r := 181622, t := 605333, hrt := by decide, hc1 := Block78336.hc11001743, hpExp := Block78336.hpExp1001743, ht := by decide },
  { original := ⟨78605, by norm_num⟩, p := 1001743, hp := Block78336.hp1001743, r := 240902, t := 471156, hrt := by decide, hc1 := Block78336.hc11001743, hpExp := Block78336.hpExp1001743, ht := by decide },
  { original := ⟨78606, by norm_num⟩, p := 1001743, hp := Block78336.hp1001743, r := 688671, t := 926997, hrt := by decide, hc1 := Block78336.hc11001743, hpExp := Block78336.hpExp1001743, ht := by decide },
  { original := ⟨78607, by norm_num⟩, p := 1001783, hp := Block78336.hp1001783, r := 756946, t := 754898, hrt := by decide, hc1 := Block78336.hc11001783, hpExp := Block78336.hpExp1001783, ht := by decide },
  { original := ⟨78608, by norm_num⟩, p := 1001797, hp := Block78336.hp1001797, r := 172431, t := 992589, hrt := by decide, hc1 := Block78336.hc11001797, hpExp := Block78336.hpExp1001797, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime78336 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert78336 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert78336_original : CertSeq 78336 cert78336 := by intro i; fin_cases i <;> rfl

theorem cert78336_rawRoot (i : Fin 256) : rawEval (cert78336 i).p (cert78336 i).r = 0 := by
  exact cert_rawRoot (cert78336 i)

@[simp] theorem prime78336_absNorm (i : Fin 256) :
    (prime78336 i).asIdeal.absNorm = (cert78336 i).p := by
  simp [prime78336]

@[simp] theorem prime78336_inertiaDeg (i : Fin 256) :
    (prime78336 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime78336]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert78336_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert78336_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime78336_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime78336_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
