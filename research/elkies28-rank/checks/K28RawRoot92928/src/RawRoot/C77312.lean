import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block77312
theorem hp983813 : Nat.Prime 983813 := by norm_num
theorem hc1983813 : (K28Cubic.c1 : ZMod 983813) ≠ 0 := by decide
theorem hpExp983813 : ¬ 983813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983863 : Nat.Prime 983863 := by norm_num
theorem hc1983863 : (K28Cubic.c1 : ZMod 983863) ≠ 0 := by decide
theorem hpExp983863 : ¬ 983863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983911 : Nat.Prime 983911 := by norm_num
theorem hc1983911 : (K28Cubic.c1 : ZMod 983911) ≠ 0 := by decide
theorem hpExp983911 : ¬ 983911 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983911 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983923 : Nat.Prime 983923 := by norm_num
theorem hc1983923 : (K28Cubic.c1 : ZMod 983923) ≠ 0 := by decide
theorem hpExp983923 : ¬ 983923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983929 : Nat.Prime 983929 := by norm_num
theorem hc1983929 : (K28Cubic.c1 : ZMod 983929) ≠ 0 := by decide
theorem hpExp983929 : ¬ 983929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983951 : Nat.Prime 983951 := by norm_num
theorem hc1983951 : (K28Cubic.c1 : ZMod 983951) ≠ 0 := by decide
theorem hpExp983951 : ¬ 983951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983987 : Nat.Prime 983987 := by norm_num
theorem hc1983987 : (K28Cubic.c1 : ZMod 983987) ≠ 0 := by decide
theorem hpExp983987 : ¬ 983987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp983993 : Nat.Prime 983993 := by norm_num
theorem hc1983993 : (K28Cubic.c1 : ZMod 983993) ≠ 0 := by decide
theorem hpExp983993 : ¬ 983993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 983993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984017 : Nat.Prime 984017 := by norm_num
theorem hc1984017 : (K28Cubic.c1 : ZMod 984017) ≠ 0 := by decide
theorem hpExp984017 : ¬ 984017 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984017 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984037 : Nat.Prime 984037 := by norm_num
theorem hc1984037 : (K28Cubic.c1 : ZMod 984037) ≠ 0 := by decide
theorem hpExp984037 : ¬ 984037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984047 : Nat.Prime 984047 := by norm_num
theorem hc1984047 : (K28Cubic.c1 : ZMod 984047) ≠ 0 := by decide
theorem hpExp984047 : ¬ 984047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984059 : Nat.Prime 984059 := by norm_num
theorem hc1984059 : (K28Cubic.c1 : ZMod 984059) ≠ 0 := by decide
theorem hpExp984059 : ¬ 984059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984121 : Nat.Prime 984121 := by norm_num
theorem hc1984121 : (K28Cubic.c1 : ZMod 984121) ≠ 0 := by decide
theorem hpExp984121 : ¬ 984121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984149 : Nat.Prime 984149 := by norm_num
theorem hc1984149 : (K28Cubic.c1 : ZMod 984149) ≠ 0 := by decide
theorem hpExp984149 : ¬ 984149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984167 : Nat.Prime 984167 := by norm_num
theorem hc1984167 : (K28Cubic.c1 : ZMod 984167) ≠ 0 := by decide
theorem hpExp984167 : ¬ 984167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984199 : Nat.Prime 984199 := by norm_num
theorem hc1984199 : (K28Cubic.c1 : ZMod 984199) ≠ 0 := by decide
theorem hpExp984199 : ¬ 984199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984301 : Nat.Prime 984301 := by norm_num
theorem hc1984301 : (K28Cubic.c1 : ZMod 984301) ≠ 0 := by decide
theorem hpExp984301 : ¬ 984301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984307 : Nat.Prime 984307 := by norm_num
theorem hc1984307 : (K28Cubic.c1 : ZMod 984307) ≠ 0 := by decide
theorem hpExp984307 : ¬ 984307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984323 : Nat.Prime 984323 := by norm_num
theorem hc1984323 : (K28Cubic.c1 : ZMod 984323) ≠ 0 := by decide
theorem hpExp984323 : ¬ 984323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984329 : Nat.Prime 984329 := by norm_num
theorem hc1984329 : (K28Cubic.c1 : ZMod 984329) ≠ 0 := by decide
theorem hpExp984329 : ¬ 984329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984341 : Nat.Prime 984341 := by norm_num
theorem hc1984341 : (K28Cubic.c1 : ZMod 984341) ≠ 0 := by decide
theorem hpExp984341 : ¬ 984341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984349 : Nat.Prime 984349 := by norm_num
theorem hc1984349 : (K28Cubic.c1 : ZMod 984349) ≠ 0 := by decide
theorem hpExp984349 : ¬ 984349 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984349 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984391 : Nat.Prime 984391 := by norm_num
theorem hc1984391 : (K28Cubic.c1 : ZMod 984391) ≠ 0 := by decide
theorem hpExp984391 : ¬ 984391 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984391 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984421 : Nat.Prime 984421 := by norm_num
theorem hc1984421 : (K28Cubic.c1 : ZMod 984421) ≠ 0 := by decide
theorem hpExp984421 : ¬ 984421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984427 : Nat.Prime 984427 := by norm_num
theorem hc1984427 : (K28Cubic.c1 : ZMod 984427) ≠ 0 := by decide
theorem hpExp984427 : ¬ 984427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984437 : Nat.Prime 984437 := by norm_num
theorem hc1984437 : (K28Cubic.c1 : ZMod 984437) ≠ 0 := by decide
theorem hpExp984437 : ¬ 984437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984457 : Nat.Prime 984457 := by norm_num
theorem hc1984457 : (K28Cubic.c1 : ZMod 984457) ≠ 0 := by decide
theorem hpExp984457 : ¬ 984457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984461 : Nat.Prime 984461 := by norm_num
theorem hc1984461 : (K28Cubic.c1 : ZMod 984461) ≠ 0 := by decide
theorem hpExp984461 : ¬ 984461 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984461 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984491 : Nat.Prime 984491 := by norm_num
theorem hc1984491 : (K28Cubic.c1 : ZMod 984491) ≠ 0 := by decide
theorem hpExp984491 : ¬ 984491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984539 : Nat.Prime 984539 := by norm_num
theorem hc1984539 : (K28Cubic.c1 : ZMod 984539) ≠ 0 := by decide
theorem hpExp984539 : ¬ 984539 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984539 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984563 : Nat.Prime 984563 := by norm_num
theorem hc1984563 : (K28Cubic.c1 : ZMod 984563) ≠ 0 := by decide
theorem hpExp984563 : ¬ 984563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984583 : Nat.Prime 984583 := by norm_num
theorem hc1984583 : (K28Cubic.c1 : ZMod 984583) ≠ 0 := by decide
theorem hpExp984583 : ¬ 984583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984587 : Nat.Prime 984587 := by norm_num
theorem hc1984587 : (K28Cubic.c1 : ZMod 984587) ≠ 0 := by decide
theorem hpExp984587 : ¬ 984587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984611 : Nat.Prime 984611 := by norm_num
theorem hc1984611 : (K28Cubic.c1 : ZMod 984611) ≠ 0 := by decide
theorem hpExp984611 : ¬ 984611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984617 : Nat.Prime 984617 := by norm_num
theorem hc1984617 : (K28Cubic.c1 : ZMod 984617) ≠ 0 := by decide
theorem hpExp984617 : ¬ 984617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984703 : Nat.Prime 984703 := by norm_num
theorem hc1984703 : (K28Cubic.c1 : ZMod 984703) ≠ 0 := by decide
theorem hpExp984703 : ¬ 984703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984707 : Nat.Prime 984707 := by norm_num
theorem hc1984707 : (K28Cubic.c1 : ZMod 984707) ≠ 0 := by decide
theorem hpExp984707 : ¬ 984707 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984707 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984733 : Nat.Prime 984733 := by norm_num
theorem hc1984733 : (K28Cubic.c1 : ZMod 984733) ≠ 0 := by decide
theorem hpExp984733 : ¬ 984733 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984733 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984749 : Nat.Prime 984749 := by norm_num
theorem hc1984749 : (K28Cubic.c1 : ZMod 984749) ≠ 0 := by decide
theorem hpExp984749 : ¬ 984749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984757 : Nat.Prime 984757 := by norm_num
theorem hc1984757 : (K28Cubic.c1 : ZMod 984757) ≠ 0 := by decide
theorem hpExp984757 : ¬ 984757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984761 : Nat.Prime 984761 := by norm_num
theorem hc1984761 : (K28Cubic.c1 : ZMod 984761) ≠ 0 := by decide
theorem hpExp984761 : ¬ 984761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984817 : Nat.Prime 984817 := by norm_num
theorem hc1984817 : (K28Cubic.c1 : ZMod 984817) ≠ 0 := by decide
theorem hpExp984817 : ¬ 984817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984853 : Nat.Prime 984853 := by norm_num
theorem hc1984853 : (K28Cubic.c1 : ZMod 984853) ≠ 0 := by decide
theorem hpExp984853 : ¬ 984853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984859 : Nat.Prime 984859 := by norm_num
theorem hc1984859 : (K28Cubic.c1 : ZMod 984859) ≠ 0 := by decide
theorem hpExp984859 : ¬ 984859 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984859 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984877 : Nat.Prime 984877 := by norm_num
theorem hc1984877 : (K28Cubic.c1 : ZMod 984877) ≠ 0 := by decide
theorem hpExp984877 : ¬ 984877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984881 : Nat.Prime 984881 := by norm_num
theorem hc1984881 : (K28Cubic.c1 : ZMod 984881) ≠ 0 := by decide
theorem hpExp984881 : ¬ 984881 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984881 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984913 : Nat.Prime 984913 := by norm_num
theorem hc1984913 : (K28Cubic.c1 : ZMod 984913) ≠ 0 := by decide
theorem hpExp984913 : ¬ 984913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984917 : Nat.Prime 984917 := by norm_num
theorem hc1984917 : (K28Cubic.c1 : ZMod 984917) ≠ 0 := by decide
theorem hpExp984917 : ¬ 984917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984923 : Nat.Prime 984923 := by norm_num
theorem hc1984923 : (K28Cubic.c1 : ZMod 984923) ≠ 0 := by decide
theorem hpExp984923 : ¬ 984923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984931 : Nat.Prime 984931 := by norm_num
theorem hc1984931 : (K28Cubic.c1 : ZMod 984931) ≠ 0 := by decide
theorem hpExp984931 : ¬ 984931 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984931 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp984959 : Nat.Prime 984959 := by norm_num
theorem hc1984959 : (K28Cubic.c1 : ZMod 984959) ≠ 0 := by decide
theorem hpExp984959 : ¬ 984959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 984959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985007 : Nat.Prime 985007 := by norm_num
theorem hc1985007 : (K28Cubic.c1 : ZMod 985007) ≠ 0 := by decide
theorem hpExp985007 : ¬ 985007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985013 : Nat.Prime 985013 := by norm_num
theorem hc1985013 : (K28Cubic.c1 : ZMod 985013) ≠ 0 := by decide
theorem hpExp985013 : ¬ 985013 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985013 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985027 : Nat.Prime 985027 := by norm_num
theorem hc1985027 : (K28Cubic.c1 : ZMod 985027) ≠ 0 := by decide
theorem hpExp985027 : ¬ 985027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985063 : Nat.Prime 985063 := by norm_num
theorem hc1985063 : (K28Cubic.c1 : ZMod 985063) ≠ 0 := by decide
theorem hpExp985063 : ¬ 985063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985079 : Nat.Prime 985079 := by norm_num
theorem hc1985079 : (K28Cubic.c1 : ZMod 985079) ≠ 0 := by decide
theorem hpExp985079 : ¬ 985079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985109 : Nat.Prime 985109 := by norm_num
theorem hc1985109 : (K28Cubic.c1 : ZMod 985109) ≠ 0 := by decide
theorem hpExp985109 : ¬ 985109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985121 : Nat.Prime 985121 := by norm_num
theorem hc1985121 : (K28Cubic.c1 : ZMod 985121) ≠ 0 := by decide
theorem hpExp985121 : ¬ 985121 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985121 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985129 : Nat.Prime 985129 := by norm_num
theorem hc1985129 : (K28Cubic.c1 : ZMod 985129) ≠ 0 := by decide
theorem hpExp985129 : ¬ 985129 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985129 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985177 : Nat.Prime 985177 := by norm_num
theorem hc1985177 : (K28Cubic.c1 : ZMod 985177) ≠ 0 := by decide
theorem hpExp985177 : ¬ 985177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985213 : Nat.Prime 985213 := by norm_num
theorem hc1985213 : (K28Cubic.c1 : ZMod 985213) ≠ 0 := by decide
theorem hpExp985213 : ¬ 985213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985253 : Nat.Prime 985253 := by norm_num
theorem hc1985253 : (K28Cubic.c1 : ZMod 985253) ≠ 0 := by decide
theorem hpExp985253 : ¬ 985253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985277 : Nat.Prime 985277 := by norm_num
theorem hc1985277 : (K28Cubic.c1 : ZMod 985277) ≠ 0 := by decide
theorem hpExp985277 : ¬ 985277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985279 : Nat.Prime 985279 := by norm_num
theorem hc1985279 : (K28Cubic.c1 : ZMod 985279) ≠ 0 := by decide
theorem hpExp985279 : ¬ 985279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985291 : Nat.Prime 985291 := by norm_num
theorem hc1985291 : (K28Cubic.c1 : ZMod 985291) ≠ 0 := by decide
theorem hpExp985291 : ¬ 985291 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985291 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985301 : Nat.Prime 985301 := by norm_num
theorem hc1985301 : (K28Cubic.c1 : ZMod 985301) ≠ 0 := by decide
theorem hpExp985301 : ¬ 985301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985307 : Nat.Prime 985307 := by norm_num
theorem hc1985307 : (K28Cubic.c1 : ZMod 985307) ≠ 0 := by decide
theorem hpExp985307 : ¬ 985307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985331 : Nat.Prime 985331 := by norm_num
theorem hc1985331 : (K28Cubic.c1 : ZMod 985331) ≠ 0 := by decide
theorem hpExp985331 : ¬ 985331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985339 : Nat.Prime 985339 := by norm_num
theorem hc1985339 : (K28Cubic.c1 : ZMod 985339) ≠ 0 := by decide
theorem hpExp985339 : ¬ 985339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985351 : Nat.Prime 985351 := by norm_num
theorem hc1985351 : (K28Cubic.c1 : ZMod 985351) ≠ 0 := by decide
theorem hpExp985351 : ¬ 985351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985379 : Nat.Prime 985379 := by norm_num
theorem hc1985379 : (K28Cubic.c1 : ZMod 985379) ≠ 0 := by decide
theorem hpExp985379 : ¬ 985379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985399 : Nat.Prime 985399 := by norm_num
theorem hc1985399 : (K28Cubic.c1 : ZMod 985399) ≠ 0 := by decide
theorem hpExp985399 : ¬ 985399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985417 : Nat.Prime 985417 := by norm_num
theorem hc1985417 : (K28Cubic.c1 : ZMod 985417) ≠ 0 := by decide
theorem hpExp985417 : ¬ 985417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985433 : Nat.Prime 985433 := by norm_num
theorem hc1985433 : (K28Cubic.c1 : ZMod 985433) ≠ 0 := by decide
theorem hpExp985433 : ¬ 985433 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985433 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985447 : Nat.Prime 985447 := by norm_num
theorem hc1985447 : (K28Cubic.c1 : ZMod 985447) ≠ 0 := by decide
theorem hpExp985447 : ¬ 985447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985463 : Nat.Prime 985463 := by norm_num
theorem hc1985463 : (K28Cubic.c1 : ZMod 985463) ≠ 0 := by decide
theorem hpExp985463 : ¬ 985463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985483 : Nat.Prime 985483 := by norm_num
theorem hc1985483 : (K28Cubic.c1 : ZMod 985483) ≠ 0 := by decide
theorem hpExp985483 : ¬ 985483 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985483 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985487 : Nat.Prime 985487 := by norm_num
theorem hc1985487 : (K28Cubic.c1 : ZMod 985487) ≠ 0 := by decide
theorem hpExp985487 : ¬ 985487 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985487 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985499 : Nat.Prime 985499 := by norm_num
theorem hc1985499 : (K28Cubic.c1 : ZMod 985499) ≠ 0 := by decide
theorem hpExp985499 : ¬ 985499 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985499 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985519 : Nat.Prime 985519 := by norm_num
theorem hc1985519 : (K28Cubic.c1 : ZMod 985519) ≠ 0 := by decide
theorem hpExp985519 : ¬ 985519 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985519 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985601 : Nat.Prime 985601 := by norm_num
theorem hc1985601 : (K28Cubic.c1 : ZMod 985601) ≠ 0 := by decide
theorem hpExp985601 : ¬ 985601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985657 : Nat.Prime 985657 := by norm_num
theorem hc1985657 : (K28Cubic.c1 : ZMod 985657) ≠ 0 := by decide
theorem hpExp985657 : ¬ 985657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985667 : Nat.Prime 985667 := by norm_num
theorem hc1985667 : (K28Cubic.c1 : ZMod 985667) ≠ 0 := by decide
theorem hpExp985667 : ¬ 985667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985679 : Nat.Prime 985679 := by norm_num
theorem hc1985679 : (K28Cubic.c1 : ZMod 985679) ≠ 0 := by decide
theorem hpExp985679 : ¬ 985679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985703 : Nat.Prime 985703 := by norm_num
theorem hc1985703 : (K28Cubic.c1 : ZMod 985703) ≠ 0 := by decide
theorem hpExp985703 : ¬ 985703 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985703 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985723 : Nat.Prime 985723 := by norm_num
theorem hc1985723 : (K28Cubic.c1 : ZMod 985723) ≠ 0 := by decide
theorem hpExp985723 : ¬ 985723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985729 : Nat.Prime 985729 := by norm_num
theorem hc1985729 : (K28Cubic.c1 : ZMod 985729) ≠ 0 := by decide
theorem hpExp985729 : ¬ 985729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985741 : Nat.Prime 985741 := by norm_num
theorem hc1985741 : (K28Cubic.c1 : ZMod 985741) ≠ 0 := by decide
theorem hpExp985741 : ¬ 985741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985759 : Nat.Prime 985759 := by norm_num
theorem hc1985759 : (K28Cubic.c1 : ZMod 985759) ≠ 0 := by decide
theorem hpExp985759 : ¬ 985759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985781 : Nat.Prime 985781 := by norm_num
theorem hc1985781 : (K28Cubic.c1 : ZMod 985781) ≠ 0 := by decide
theorem hpExp985781 : ¬ 985781 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985781 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985799 : Nat.Prime 985799 := by norm_num
theorem hc1985799 : (K28Cubic.c1 : ZMod 985799) ≠ 0 := by decide
theorem hpExp985799 : ¬ 985799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985807 : Nat.Prime 985807 := by norm_num
theorem hc1985807 : (K28Cubic.c1 : ZMod 985807) ≠ 0 := by decide
theorem hpExp985807 : ¬ 985807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985819 : Nat.Prime 985819 := by norm_num
theorem hc1985819 : (K28Cubic.c1 : ZMod 985819) ≠ 0 := by decide
theorem hpExp985819 : ¬ 985819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985871 : Nat.Prime 985871 := by norm_num
theorem hc1985871 : (K28Cubic.c1 : ZMod 985871) ≠ 0 := by decide
theorem hpExp985871 : ¬ 985871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985877 : Nat.Prime 985877 := by norm_num
theorem hc1985877 : (K28Cubic.c1 : ZMod 985877) ≠ 0 := by decide
theorem hpExp985877 : ¬ 985877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985921 : Nat.Prime 985921 := by norm_num
theorem hc1985921 : (K28Cubic.c1 : ZMod 985921) ≠ 0 := by decide
theorem hpExp985921 : ¬ 985921 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985921 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985937 : Nat.Prime 985937 := by norm_num
theorem hc1985937 : (K28Cubic.c1 : ZMod 985937) ≠ 0 := by decide
theorem hpExp985937 : ¬ 985937 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985937 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985951 : Nat.Prime 985951 := by norm_num
theorem hc1985951 : (K28Cubic.c1 : ZMod 985951) ≠ 0 := by decide
theorem hpExp985951 : ¬ 985951 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985951 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985969 : Nat.Prime 985969 := by norm_num
theorem hc1985969 : (K28Cubic.c1 : ZMod 985969) ≠ 0 := by decide
theorem hpExp985969 : ¬ 985969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985973 : Nat.Prime 985973 := by norm_num
theorem hc1985973 : (K28Cubic.c1 : ZMod 985973) ≠ 0 := by decide
theorem hpExp985973 : ¬ 985973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985979 : Nat.Prime 985979 := by norm_num
theorem hc1985979 : (K28Cubic.c1 : ZMod 985979) ≠ 0 := by decide
theorem hpExp985979 : ¬ 985979 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985979 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985981 : Nat.Prime 985981 := by norm_num
theorem hc1985981 : (K28Cubic.c1 : ZMod 985981) ≠ 0 := by decide
theorem hpExp985981 : ¬ 985981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985993 : Nat.Prime 985993 := by norm_num
theorem hc1985993 : (K28Cubic.c1 : ZMod 985993) ≠ 0 := by decide
theorem hpExp985993 : ¬ 985993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp985997 : Nat.Prime 985997 := by norm_num
theorem hc1985997 : (K28Cubic.c1 : ZMod 985997) ≠ 0 := by decide
theorem hpExp985997 : ¬ 985997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 985997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986023 : Nat.Prime 986023 := by norm_num
theorem hc1986023 : (K28Cubic.c1 : ZMod 986023) ≠ 0 := by decide
theorem hpExp986023 : ¬ 986023 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986023 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986047 : Nat.Prime 986047 := by norm_num
theorem hc1986047 : (K28Cubic.c1 : ZMod 986047) ≠ 0 := by decide
theorem hpExp986047 : ¬ 986047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986147 : Nat.Prime 986147 := by norm_num
theorem hc1986147 : (K28Cubic.c1 : ZMod 986147) ≠ 0 := by decide
theorem hpExp986147 : ¬ 986147 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986147 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986149 : Nat.Prime 986149 := by norm_num
theorem hc1986149 : (K28Cubic.c1 : ZMod 986149) ≠ 0 := by decide
theorem hpExp986149 : ¬ 986149 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986149 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986177 : Nat.Prime 986177 := by norm_num
theorem hc1986177 : (K28Cubic.c1 : ZMod 986177) ≠ 0 := by decide
theorem hpExp986177 : ¬ 986177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986189 : Nat.Prime 986189 := by norm_num
theorem hc1986189 : (K28Cubic.c1 : ZMod 986189) ≠ 0 := by decide
theorem hpExp986189 : ¬ 986189 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986189 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986191 : Nat.Prime 986191 := by norm_num
theorem hc1986191 : (K28Cubic.c1 : ZMod 986191) ≠ 0 := by decide
theorem hpExp986191 : ¬ 986191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986197 : Nat.Prime 986197 := by norm_num
theorem hc1986197 : (K28Cubic.c1 : ZMod 986197) ≠ 0 := by decide
theorem hpExp986197 : ¬ 986197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986207 : Nat.Prime 986207 := by norm_num
theorem hc1986207 : (K28Cubic.c1 : ZMod 986207) ≠ 0 := by decide
theorem hpExp986207 : ¬ 986207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986213 : Nat.Prime 986213 := by norm_num
theorem hc1986213 : (K28Cubic.c1 : ZMod 986213) ≠ 0 := by decide
theorem hpExp986213 : ¬ 986213 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986213 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986267 : Nat.Prime 986267 := by norm_num
theorem hc1986267 : (K28Cubic.c1 : ZMod 986267) ≠ 0 := by decide
theorem hpExp986267 : ¬ 986267 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986267 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986281 : Nat.Prime 986281 := by norm_num
theorem hc1986281 : (K28Cubic.c1 : ZMod 986281) ≠ 0 := by decide
theorem hpExp986281 : ¬ 986281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986287 : Nat.Prime 986287 := by norm_num
theorem hc1986287 : (K28Cubic.c1 : ZMod 986287) ≠ 0 := by decide
theorem hpExp986287 : ¬ 986287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986339 : Nat.Prime 986339 := by norm_num
theorem hc1986339 : (K28Cubic.c1 : ZMod 986339) ≠ 0 := by decide
theorem hpExp986339 : ¬ 986339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986369 : Nat.Prime 986369 := by norm_num
theorem hc1986369 : (K28Cubic.c1 : ZMod 986369) ≠ 0 := by decide
theorem hpExp986369 : ¬ 986369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986411 : Nat.Prime 986411 := by norm_num
theorem hc1986411 : (K28Cubic.c1 : ZMod 986411) ≠ 0 := by decide
theorem hpExp986411 : ¬ 986411 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986411 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986417 : Nat.Prime 986417 := by norm_num
theorem hc1986417 : (K28Cubic.c1 : ZMod 986417) ≠ 0 := by decide
theorem hpExp986417 : ¬ 986417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986429 : Nat.Prime 986429 := by norm_num
theorem hc1986429 : (K28Cubic.c1 : ZMod 986429) ≠ 0 := by decide
theorem hpExp986429 : ¬ 986429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986437 : Nat.Prime 986437 := by norm_num
theorem hc1986437 : (K28Cubic.c1 : ZMod 986437) ≠ 0 := by decide
theorem hpExp986437 : ¬ 986437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986471 : Nat.Prime 986471 := by norm_num
theorem hc1986471 : (K28Cubic.c1 : ZMod 986471) ≠ 0 := by decide
theorem hpExp986471 : ¬ 986471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986497 : Nat.Prime 986497 := by norm_num
theorem hc1986497 : (K28Cubic.c1 : ZMod 986497) ≠ 0 := by decide
theorem hpExp986497 : ¬ 986497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986507 : Nat.Prime 986507 := by norm_num
theorem hc1986507 : (K28Cubic.c1 : ZMod 986507) ≠ 0 := by decide
theorem hpExp986507 : ¬ 986507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986509 : Nat.Prime 986509 := by norm_num
theorem hc1986509 : (K28Cubic.c1 : ZMod 986509) ≠ 0 := by decide
theorem hpExp986509 : ¬ 986509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986533 : Nat.Prime 986533 := by norm_num
theorem hc1986533 : (K28Cubic.c1 : ZMod 986533) ≠ 0 := by decide
theorem hpExp986533 : ¬ 986533 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986533 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986563 : Nat.Prime 986563 := by norm_num
theorem hc1986563 : (K28Cubic.c1 : ZMod 986563) ≠ 0 := by decide
theorem hpExp986563 : ¬ 986563 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986563 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986567 : Nat.Prime 986567 := by norm_num
theorem hc1986567 : (K28Cubic.c1 : ZMod 986567) ≠ 0 := by decide
theorem hpExp986567 : ¬ 986567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986569 : Nat.Prime 986569 := by norm_num
theorem hc1986569 : (K28Cubic.c1 : ZMod 986569) ≠ 0 := by decide
theorem hpExp986569 : ¬ 986569 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986569 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986599 : Nat.Prime 986599 := by norm_num
theorem hc1986599 : (K28Cubic.c1 : ZMod 986599) ≠ 0 := by decide
theorem hpExp986599 : ¬ 986599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986633 : Nat.Prime 986633 := by norm_num
theorem hc1986633 : (K28Cubic.c1 : ZMod 986633) ≠ 0 := by decide
theorem hpExp986633 : ¬ 986633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986641 : Nat.Prime 986641 := by norm_num
theorem hc1986641 : (K28Cubic.c1 : ZMod 986641) ≠ 0 := by decide
theorem hpExp986641 : ¬ 986641 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986641 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986659 : Nat.Prime 986659 := by norm_num
theorem hc1986659 : (K28Cubic.c1 : ZMod 986659) ≠ 0 := by decide
theorem hpExp986659 : ¬ 986659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986693 : Nat.Prime 986693 := by norm_num
theorem hc1986693 : (K28Cubic.c1 : ZMod 986693) ≠ 0 := by decide
theorem hpExp986693 : ¬ 986693 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986693 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986729 : Nat.Prime 986729 := by norm_num
theorem hc1986729 : (K28Cubic.c1 : ZMod 986729) ≠ 0 := by decide
theorem hpExp986729 : ¬ 986729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986749 : Nat.Prime 986749 := by norm_num
theorem hc1986749 : (K28Cubic.c1 : ZMod 986749) ≠ 0 := by decide
theorem hpExp986749 : ¬ 986749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986759 : Nat.Prime 986759 := by norm_num
theorem hc1986759 : (K28Cubic.c1 : ZMod 986759) ≠ 0 := by decide
theorem hpExp986759 : ¬ 986759 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986759 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986767 : Nat.Prime 986767 := by norm_num
theorem hc1986767 : (K28Cubic.c1 : ZMod 986767) ≠ 0 := by decide
theorem hpExp986767 : ¬ 986767 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986767 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986779 : Nat.Prime 986779 := by norm_num
theorem hc1986779 : (K28Cubic.c1 : ZMod 986779) ≠ 0 := by decide
theorem hpExp986779 : ¬ 986779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986813 : Nat.Prime 986813 := by norm_num
theorem hc1986813 : (K28Cubic.c1 : ZMod 986813) ≠ 0 := by decide
theorem hpExp986813 : ¬ 986813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986819 : Nat.Prime 986819 := by norm_num
theorem hc1986819 : (K28Cubic.c1 : ZMod 986819) ≠ 0 := by decide
theorem hpExp986819 : ¬ 986819 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986819 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986837 : Nat.Prime 986837 := by norm_num
theorem hc1986837 : (K28Cubic.c1 : ZMod 986837) ≠ 0 := by decide
theorem hpExp986837 : ¬ 986837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986851 : Nat.Prime 986851 := by norm_num
theorem hc1986851 : (K28Cubic.c1 : ZMod 986851) ≠ 0 := by decide
theorem hpExp986851 : ¬ 986851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986903 : Nat.Prime 986903 := by norm_num
theorem hc1986903 : (K28Cubic.c1 : ZMod 986903) ≠ 0 := by decide
theorem hpExp986903 : ¬ 986903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986927 : Nat.Prime 986927 := by norm_num
theorem hc1986927 : (K28Cubic.c1 : ZMod 986927) ≠ 0 := by decide
theorem hpExp986927 : ¬ 986927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986929 : Nat.Prime 986929 := by norm_num
theorem hc1986929 : (K28Cubic.c1 : ZMod 986929) ≠ 0 := by decide
theorem hpExp986929 : ¬ 986929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986959 : Nat.Prime 986959 := by norm_num
theorem hc1986959 : (K28Cubic.c1 : ZMod 986959) ≠ 0 := by decide
theorem hpExp986959 : ¬ 986959 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986959 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986981 : Nat.Prime 986981 := by norm_num
theorem hc1986981 : (K28Cubic.c1 : ZMod 986981) ≠ 0 := by decide
theorem hpExp986981 : ¬ 986981 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986981 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986983 : Nat.Prime 986983 := by norm_num
theorem hc1986983 : (K28Cubic.c1 : ZMod 986983) ≠ 0 := by decide
theorem hpExp986983 : ¬ 986983 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986983 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp986989 : Nat.Prime 986989 := by norm_num
theorem hc1986989 : (K28Cubic.c1 : ZMod 986989) ≠ 0 := by decide
theorem hpExp986989 : ¬ 986989 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 986989 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987043 : Nat.Prime 987043 := by norm_num
theorem hc1987043 : (K28Cubic.c1 : ZMod 987043) ≠ 0 := by decide
theorem hpExp987043 : ¬ 987043 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987043 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987053 : Nat.Prime 987053 := by norm_num
theorem hc1987053 : (K28Cubic.c1 : ZMod 987053) ≠ 0 := by decide
theorem hpExp987053 : ¬ 987053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987061 : Nat.Prime 987061 := by norm_num
theorem hc1987061 : (K28Cubic.c1 : ZMod 987061) ≠ 0 := by decide
theorem hpExp987061 : ¬ 987061 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987061 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987067 : Nat.Prime 987067 := by norm_num
theorem hc1987067 : (K28Cubic.c1 : ZMod 987067) ≠ 0 := by decide
theorem hpExp987067 : ¬ 987067 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987067 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987079 : Nat.Prime 987079 := by norm_num
theorem hc1987079 : (K28Cubic.c1 : ZMod 987079) ≠ 0 := by decide
theorem hpExp987079 : ¬ 987079 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987079 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987083 : Nat.Prime 987083 := by norm_num
theorem hc1987083 : (K28Cubic.c1 : ZMod 987083) ≠ 0 := by decide
theorem hpExp987083 : ¬ 987083 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987083 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987089 : Nat.Prime 987089 := by norm_num
theorem hc1987089 : (K28Cubic.c1 : ZMod 987089) ≠ 0 := by decide
theorem hpExp987089 : ¬ 987089 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987089 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987097 : Nat.Prime 987097 := by norm_num
theorem hc1987097 : (K28Cubic.c1 : ZMod 987097) ≠ 0 := by decide
theorem hpExp987097 : ¬ 987097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987101 : Nat.Prime 987101 := by norm_num
theorem hc1987101 : (K28Cubic.c1 : ZMod 987101) ≠ 0 := by decide
theorem hpExp987101 : ¬ 987101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987127 : Nat.Prime 987127 := by norm_num
theorem hc1987127 : (K28Cubic.c1 : ZMod 987127) ≠ 0 := by decide
theorem hpExp987127 : ¬ 987127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987191 : Nat.Prime 987191 := by norm_num
theorem hc1987191 : (K28Cubic.c1 : ZMod 987191) ≠ 0 := by decide
theorem hpExp987191 : ¬ 987191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987199 : Nat.Prime 987199 := by norm_num
theorem hc1987199 : (K28Cubic.c1 : ZMod 987199) ≠ 0 := by decide
theorem hpExp987199 : ¬ 987199 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987199 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987209 : Nat.Prime 987209 := by norm_num
theorem hc1987209 : (K28Cubic.c1 : ZMod 987209) ≠ 0 := by decide
theorem hpExp987209 : ¬ 987209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987211 : Nat.Prime 987211 := by norm_num
theorem hc1987211 : (K28Cubic.c1 : ZMod 987211) ≠ 0 := by decide
theorem hpExp987211 : ¬ 987211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987227 : Nat.Prime 987227 := by norm_num
theorem hc1987227 : (K28Cubic.c1 : ZMod 987227) ≠ 0 := by decide
theorem hpExp987227 : ¬ 987227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987293 : Nat.Prime 987293 := by norm_num
theorem hc1987293 : (K28Cubic.c1 : ZMod 987293) ≠ 0 := by decide
theorem hpExp987293 : ¬ 987293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987353 : Nat.Prime 987353 := by norm_num
theorem hc1987353 : (K28Cubic.c1 : ZMod 987353) ≠ 0 := by decide
theorem hpExp987353 : ¬ 987353 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987353 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp987361 : Nat.Prime 987361 := by norm_num
theorem hc1987361 : (K28Cubic.c1 : ZMod 987361) ≠ 0 := by decide
theorem hpExp987361 : ¬ 987361 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 987361 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block77312

/-- Raw-root certificates 77312 through 77567; original columns are stored explicitly. -/
def cert77312 : Fin 256 → RootCert := ![
  { original := ⟨77329, by norm_num⟩, p := 983813, hp := Block77312.hp983813, r := 695356, t := 610581, hrt := by decide, hc1 := Block77312.hc1983813, hpExp := Block77312.hpExp983813, ht := by decide },
  { original := ⟨77330, by norm_num⟩, p := 983863, hp := Block77312.hp983863, r := 489784, t := 65602, hrt := by decide, hc1 := Block77312.hc1983863, hpExp := Block77312.hpExp983863, ht := by decide },
  { original := ⟨77331, by norm_num⟩, p := 983911, hp := Block77312.hp983911, r := 946158, t := 585973, hrt := by decide, hc1 := Block77312.hc1983911, hpExp := Block77312.hpExp983911, ht := by decide },
  { original := ⟨77332, by norm_num⟩, p := 983923, hp := Block77312.hp983923, r := 328794, t := 697136, hrt := by decide, hc1 := Block77312.hc1983923, hpExp := Block77312.hpExp983923, ht := by decide },
  { original := ⟨77333, by norm_num⟩, p := 983929, hp := Block77312.hp983929, r := 138447, t := 891605, hrt := by decide, hc1 := Block77312.hc1983929, hpExp := Block77312.hpExp983929, ht := by decide },
  { original := ⟨77334, by norm_num⟩, p := 983951, hp := Block77312.hp983951, r := 53025, t := 18969, hrt := by decide, hc1 := Block77312.hc1983951, hpExp := Block77312.hpExp983951, ht := by decide },
  { original := ⟨77335, by norm_num⟩, p := 983987, hp := Block77312.hp983987, r := 75481, t := 838512, hrt := by decide, hc1 := Block77312.hc1983987, hpExp := Block77312.hpExp983987, ht := by decide },
  { original := ⟨77336, by norm_num⟩, p := 983987, hp := Block77312.hp983987, r := 157936, t := 579688, hrt := by decide, hc1 := Block77312.hc1983987, hpExp := Block77312.hpExp983987, ht := by decide },
  { original := ⟨77337, by norm_num⟩, p := 983987, hp := Block77312.hp983987, r := 562811, t := 549774, hrt := by decide, hc1 := Block77312.hc1983987, hpExp := Block77312.hpExp983987, ht := by decide },
  { original := ⟨77338, by norm_num⟩, p := 983993, hp := Block77312.hp983993, r := 887443, t := 640629, hrt := by decide, hc1 := Block77312.hc1983993, hpExp := Block77312.hpExp983993, ht := by decide },
  { original := ⟨77339, by norm_num⟩, p := 984017, hp := Block77312.hp984017, r := 694240, t := 116033, hrt := by decide, hc1 := Block77312.hc1984017, hpExp := Block77312.hpExp984017, ht := by decide },
  { original := ⟨77340, by norm_num⟩, p := 984037, hp := Block77312.hp984037, r := 349679, t := 582224, hrt := by decide, hc1 := Block77312.hc1984037, hpExp := Block77312.hpExp984037, ht := by decide },
  { original := ⟨77341, by norm_num⟩, p := 984037, hp := Block77312.hp984037, r := 922255, t := 827603, hrt := by decide, hc1 := Block77312.hc1984037, hpExp := Block77312.hpExp984037, ht := by decide },
  { original := ⟨77342, by norm_num⟩, p := 984037, hp := Block77312.hp984037, r := 953701, t := 558247, hrt := by decide, hc1 := Block77312.hc1984037, hpExp := Block77312.hpExp984037, ht := by decide },
  { original := ⟨77343, by norm_num⟩, p := 984047, hp := Block77312.hp984047, r := 58359, t := 690808, hrt := by decide, hc1 := Block77312.hc1984047, hpExp := Block77312.hpExp984047, ht := by decide },
  { original := ⟨77344, by norm_num⟩, p := 984059, hp := Block77312.hp984059, r := 849984, t := 617072, hrt := by decide, hc1 := Block77312.hc1984059, hpExp := Block77312.hpExp984059, ht := by decide },
  { original := ⟨77345, by norm_num⟩, p := 984121, hp := Block77312.hp984121, r := 701160, t := 611583, hrt := by decide, hc1 := Block77312.hc1984121, hpExp := Block77312.hpExp984121, ht := by decide },
  { original := ⟨77346, by norm_num⟩, p := 984149, hp := Block77312.hp984149, r := 275793, t := 267408, hrt := by decide, hc1 := Block77312.hc1984149, hpExp := Block77312.hpExp984149, ht := by decide },
  { original := ⟨77347, by norm_num⟩, p := 984149, hp := Block77312.hp984149, r := 431424, t := 827598, hrt := by decide, hc1 := Block77312.hc1984149, hpExp := Block77312.hpExp984149, ht := by decide },
  { original := ⟨77348, by norm_num⟩, p := 984149, hp := Block77312.hp984149, r := 637744, t := 873292, hrt := by decide, hc1 := Block77312.hc1984149, hpExp := Block77312.hpExp984149, ht := by decide },
  { original := ⟨77349, by norm_num⟩, p := 984167, hp := Block77312.hp984167, r := 30224, t := 771302, hrt := by decide, hc1 := Block77312.hc1984167, hpExp := Block77312.hpExp984167, ht := by decide },
  { original := ⟨77350, by norm_num⟩, p := 984199, hp := Block77312.hp984199, r := 248880, t := 636475, hrt := by decide, hc1 := Block77312.hc1984199, hpExp := Block77312.hpExp984199, ht := by decide },
  { original := ⟨77351, by norm_num⟩, p := 984199, hp := Block77312.hp984199, r := 302572, t := 134147, hrt := by decide, hc1 := Block77312.hc1984199, hpExp := Block77312.hpExp984199, ht := by decide },
  { original := ⟨77352, by norm_num⟩, p := 984199, hp := Block77312.hp984199, r := 491577, t := 213577, hrt := by decide, hc1 := Block77312.hc1984199, hpExp := Block77312.hpExp984199, ht := by decide },
  { original := ⟨77353, by norm_num⟩, p := 984301, hp := Block77312.hp984301, r := 545621, t := 127130, hrt := by decide, hc1 := Block77312.hc1984301, hpExp := Block77312.hpExp984301, ht := by decide },
  { original := ⟨77354, by norm_num⟩, p := 984307, hp := Block77312.hp984307, r := 863259, t := 780137, hrt := by decide, hc1 := Block77312.hc1984307, hpExp := Block77312.hpExp984307, ht := by decide },
  { original := ⟨77355, by norm_num⟩, p := 984323, hp := Block77312.hp984323, r := 28270, t := 484310, hrt := by decide, hc1 := Block77312.hc1984323, hpExp := Block77312.hpExp984323, ht := by decide },
  { original := ⟨77356, by norm_num⟩, p := 984323, hp := Block77312.hp984323, r := 225128, t := 561287, hrt := by decide, hc1 := Block77312.hc1984323, hpExp := Block77312.hpExp984323, ht := by decide },
  { original := ⟨77357, by norm_num⟩, p := 984323, hp := Block77312.hp984323, r := 574411, t := 923049, hrt := by decide, hc1 := Block77312.hc1984323, hpExp := Block77312.hpExp984323, ht := by decide },
  { original := ⟨77358, by norm_num⟩, p := 984329, hp := Block77312.hp984329, r := 774200, t := 656172, hrt := by decide, hc1 := Block77312.hc1984329, hpExp := Block77312.hpExp984329, ht := by decide },
  { original := ⟨77359, by norm_num⟩, p := 984341, hp := Block77312.hp984341, r := 34220, t := 514491, hrt := by decide, hc1 := Block77312.hc1984341, hpExp := Block77312.hpExp984341, ht := by decide },
  { original := ⟨77360, by norm_num⟩, p := 984341, hp := Block77312.hp984341, r := 362365, t := 496050, hrt := by decide, hc1 := Block77312.hc1984341, hpExp := Block77312.hpExp984341, ht := by decide },
  { original := ⟨77361, by norm_num⟩, p := 984341, hp := Block77312.hp984341, r := 692398, t := 958141, hrt := by decide, hc1 := Block77312.hc1984341, hpExp := Block77312.hpExp984341, ht := by decide },
  { original := ⟨77362, by norm_num⟩, p := 984349, hp := Block77312.hp984349, r := 101422, t := 667727, hrt := by decide, hc1 := Block77312.hc1984349, hpExp := Block77312.hpExp984349, ht := by decide },
  { original := ⟨77363, by norm_num⟩, p := 984349, hp := Block77312.hp984349, r := 664548, t := 968452, hrt := by decide, hc1 := Block77312.hc1984349, hpExp := Block77312.hpExp984349, ht := by decide },
  { original := ⟨77364, by norm_num⟩, p := 984349, hp := Block77312.hp984349, r := 883652, t := 332519, hrt := by decide, hc1 := Block77312.hc1984349, hpExp := Block77312.hpExp984349, ht := by decide },
  { original := ⟨77365, by norm_num⟩, p := 984391, hp := Block77312.hp984391, r := 461967, t := 62077, hrt := by decide, hc1 := Block77312.hc1984391, hpExp := Block77312.hpExp984391, ht := by decide },
  { original := ⟨77366, by norm_num⟩, p := 984421, hp := Block77312.hp984421, r := 194509, t := 395010, hrt := by decide, hc1 := Block77312.hc1984421, hpExp := Block77312.hpExp984421, ht := by decide },
  { original := ⟨77367, by norm_num⟩, p := 984427, hp := Block77312.hp984427, r := 338164, t := 113043, hrt := by decide, hc1 := Block77312.hc1984427, hpExp := Block77312.hpExp984427, ht := by decide },
  { original := ⟨77368, by norm_num⟩, p := 984437, hp := Block77312.hp984437, r := 177975, t := 565445, hrt := by decide, hc1 := Block77312.hc1984437, hpExp := Block77312.hpExp984437, ht := by decide },
  { original := ⟨77369, by norm_num⟩, p := 984437, hp := Block77312.hp984437, r := 261552, t := 81917, hrt := by decide, hc1 := Block77312.hc1984437, hpExp := Block77312.hpExp984437, ht := by decide },
  { original := ⟨77370, by norm_num⟩, p := 984437, hp := Block77312.hp984437, r := 586032, t := 337075, hrt := by decide, hc1 := Block77312.hc1984437, hpExp := Block77312.hpExp984437, ht := by decide },
  { original := ⟨77371, by norm_num⟩, p := 984457, hp := Block77312.hp984457, r := 199944, t := 134584, hrt := by decide, hc1 := Block77312.hc1984457, hpExp := Block77312.hpExp984457, ht := by decide },
  { original := ⟨77372, by norm_num⟩, p := 984457, hp := Block77312.hp984457, r := 649450, t := 261111, hrt := by decide, hc1 := Block77312.hc1984457, hpExp := Block77312.hpExp984457, ht := by decide },
  { original := ⟨77373, by norm_num⟩, p := 984457, hp := Block77312.hp984457, r := 688971, t := 588762, hrt := by decide, hc1 := Block77312.hc1984457, hpExp := Block77312.hpExp984457, ht := by decide },
  { original := ⟨77374, by norm_num⟩, p := 984461, hp := Block77312.hp984461, r := 534187, t := 46275, hrt := by decide, hc1 := Block77312.hc1984461, hpExp := Block77312.hpExp984461, ht := by decide },
  { original := ⟨77375, by norm_num⟩, p := 984491, hp := Block77312.hp984491, r := 928430, t := 452368, hrt := by decide, hc1 := Block77312.hc1984491, hpExp := Block77312.hpExp984491, ht := by decide },
  { original := ⟨77376, by norm_num⟩, p := 984539, hp := Block77312.hp984539, r := 679334, t := 854787, hrt := by decide, hc1 := Block77312.hc1984539, hpExp := Block77312.hpExp984539, ht := by decide },
  { original := ⟨77377, by norm_num⟩, p := 984563, hp := Block77312.hp984563, r := 457248, t := 715695, hrt := by decide, hc1 := Block77312.hc1984563, hpExp := Block77312.hpExp984563, ht := by decide },
  { original := ⟨77378, by norm_num⟩, p := 984583, hp := Block77312.hp984583, r := 386939, t := 838653, hrt := by decide, hc1 := Block77312.hc1984583, hpExp := Block77312.hpExp984583, ht := by decide },
  { original := ⟨77379, by norm_num⟩, p := 984583, hp := Block77312.hp984583, r := 734665, t := 492458, hrt := by decide, hc1 := Block77312.hc1984583, hpExp := Block77312.hpExp984583, ht := by decide },
  { original := ⟨77380, by norm_num⟩, p := 984583, hp := Block77312.hp984583, r := 817151, t := 638055, hrt := by decide, hc1 := Block77312.hc1984583, hpExp := Block77312.hpExp984583, ht := by decide },
  { original := ⟨77381, by norm_num⟩, p := 984587, hp := Block77312.hp984587, r := 62142, t := 76366, hrt := by decide, hc1 := Block77312.hc1984587, hpExp := Block77312.hpExp984587, ht := by decide },
  { original := ⟨77382, by norm_num⟩, p := 984587, hp := Block77312.hp984587, r := 632186, t := 809991, hrt := by decide, hc1 := Block77312.hc1984587, hpExp := Block77312.hpExp984587, ht := by decide },
  { original := ⟨77383, by norm_num⟩, p := 984587, hp := Block77312.hp984587, r := 731729, t := 98230, hrt := by decide, hc1 := Block77312.hc1984587, hpExp := Block77312.hpExp984587, ht := by decide },
  { original := ⟨77384, by norm_num⟩, p := 984611, hp := Block77312.hp984611, r := 203075, t := 933655, hrt := by decide, hc1 := Block77312.hc1984611, hpExp := Block77312.hpExp984611, ht := by decide },
  { original := ⟨77385, by norm_num⟩, p := 984617, hp := Block77312.hp984617, r := 176582, t := 230081, hrt := by decide, hc1 := Block77312.hc1984617, hpExp := Block77312.hpExp984617, ht := by decide },
  { original := ⟨77386, by norm_num⟩, p := 984617, hp := Block77312.hp984617, r := 200218, t := 653008, hrt := by decide, hc1 := Block77312.hc1984617, hpExp := Block77312.hpExp984617, ht := by decide },
  { original := ⟨77387, by norm_num⟩, p := 984617, hp := Block77312.hp984617, r := 462615, t := 101528, hrt := by decide, hc1 := Block77312.hc1984617, hpExp := Block77312.hpExp984617, ht := by decide },
  { original := ⟨77388, by norm_num⟩, p := 984703, hp := Block77312.hp984703, r := 26581, t := 179516, hrt := by decide, hc1 := Block77312.hc1984703, hpExp := Block77312.hpExp984703, ht := by decide },
  { original := ⟨77389, by norm_num⟩, p := 984707, hp := Block77312.hp984707, r := 359407, t := 830435, hrt := by decide, hc1 := Block77312.hc1984707, hpExp := Block77312.hpExp984707, ht := by decide },
  { original := ⟨77390, by norm_num⟩, p := 984707, hp := Block77312.hp984707, r := 534912, t := 912612, hrt := by decide, hc1 := Block77312.hc1984707, hpExp := Block77312.hpExp984707, ht := by decide },
  { original := ⟨77391, by norm_num⟩, p := 984707, hp := Block77312.hp984707, r := 710053, t := 226367, hrt := by decide, hc1 := Block77312.hc1984707, hpExp := Block77312.hpExp984707, ht := by decide },
  { original := ⟨77392, by norm_num⟩, p := 984733, hp := Block77312.hp984733, r := 294994, t := 167455, hrt := by decide, hc1 := Block77312.hc1984733, hpExp := Block77312.hpExp984733, ht := by decide },
  { original := ⟨77393, by norm_num⟩, p := 984733, hp := Block77312.hp984733, r := 370330, t := 668265, hrt := by decide, hc1 := Block77312.hc1984733, hpExp := Block77312.hpExp984733, ht := by decide },
  { original := ⟨77394, by norm_num⟩, p := 984733, hp := Block77312.hp984733, r := 860994, t := 149013, hrt := by decide, hc1 := Block77312.hc1984733, hpExp := Block77312.hpExp984733, ht := by decide },
  { original := ⟨77395, by norm_num⟩, p := 984749, hp := Block77312.hp984749, r := 717718, t := 70902, hrt := by decide, hc1 := Block77312.hc1984749, hpExp := Block77312.hpExp984749, ht := by decide },
  { original := ⟨77396, by norm_num⟩, p := 984757, hp := Block77312.hp984757, r := 868948, t := 654746, hrt := by decide, hc1 := Block77312.hc1984757, hpExp := Block77312.hpExp984757, ht := by decide },
  { original := ⟨77397, by norm_num⟩, p := 984761, hp := Block77312.hp984761, r := 861147, t := 215093, hrt := by decide, hc1 := Block77312.hc1984761, hpExp := Block77312.hpExp984761, ht := by decide },
  { original := ⟨77398, by norm_num⟩, p := 984817, hp := Block77312.hp984817, r := 258809, t := 656982, hrt := by decide, hc1 := Block77312.hc1984817, hpExp := Block77312.hpExp984817, ht := by decide },
  { original := ⟨77399, by norm_num⟩, p := 984853, hp := Block77312.hp984853, r := 605544, t := 869873, hrt := by decide, hc1 := Block77312.hc1984853, hpExp := Block77312.hpExp984853, ht := by decide },
  { original := ⟨77400, by norm_num⟩, p := 984859, hp := Block77312.hp984859, r := 179521, t := 934166, hrt := by decide, hc1 := Block77312.hc1984859, hpExp := Block77312.hpExp984859, ht := by decide },
  { original := ⟨77401, by norm_num⟩, p := 984877, hp := Block77312.hp984877, r := 679086, t := 341235, hrt := by decide, hc1 := Block77312.hc1984877, hpExp := Block77312.hpExp984877, ht := by decide },
  { original := ⟨77402, by norm_num⟩, p := 984881, hp := Block77312.hp984881, r := 746196, t := 749041, hrt := by decide, hc1 := Block77312.hc1984881, hpExp := Block77312.hpExp984881, ht := by decide },
  { original := ⟨77403, by norm_num⟩, p := 984913, hp := Block77312.hp984913, r := 791155, t := 500013, hrt := by decide, hc1 := Block77312.hc1984913, hpExp := Block77312.hpExp984913, ht := by decide },
  { original := ⟨77404, by norm_num⟩, p := 984917, hp := Block77312.hp984917, r := 544841, t := 295659, hrt := by decide, hc1 := Block77312.hc1984917, hpExp := Block77312.hpExp984917, ht := by decide },
  { original := ⟨77405, by norm_num⟩, p := 984923, hp := Block77312.hp984923, r := 508546, t := 75724, hrt := by decide, hc1 := Block77312.hc1984923, hpExp := Block77312.hpExp984923, ht := by decide },
  { original := ⟨77406, by norm_num⟩, p := 984931, hp := Block77312.hp984931, r := 597, t := 15698, hrt := by decide, hc1 := Block77312.hc1984931, hpExp := Block77312.hpExp984931, ht := by decide },
  { original := ⟨77407, by norm_num⟩, p := 984931, hp := Block77312.hp984931, r := 92151, t := 60202, hrt := by decide, hc1 := Block77312.hc1984931, hpExp := Block77312.hpExp984931, ht := by decide },
  { original := ⟨77408, by norm_num⟩, p := 984931, hp := Block77312.hp984931, r := 394922, t := 909031, hrt := by decide, hc1 := Block77312.hc1984931, hpExp := Block77312.hpExp984931, ht := by decide },
  { original := ⟨77409, by norm_num⟩, p := 984959, hp := Block77312.hp984959, r := 368321, t := 803080, hrt := by decide, hc1 := Block77312.hc1984959, hpExp := Block77312.hpExp984959, ht := by decide },
  { original := ⟨77410, by norm_num⟩, p := 985007, hp := Block77312.hp985007, r := 175336, t := 166089, hrt := by decide, hc1 := Block77312.hc1985007, hpExp := Block77312.hpExp985007, ht := by decide },
  { original := ⟨77411, by norm_num⟩, p := 985013, hp := Block77312.hp985013, r := 282841, t := 769126, hrt := by decide, hc1 := Block77312.hc1985013, hpExp := Block77312.hpExp985013, ht := by decide },
  { original := ⟨77412, by norm_num⟩, p := 985027, hp := Block77312.hp985027, r := 327349, t := 860931, hrt := by decide, hc1 := Block77312.hc1985027, hpExp := Block77312.hpExp985027, ht := by decide },
  { original := ⟨77413, by norm_num⟩, p := 985063, hp := Block77312.hp985063, r := 378242, t := 411689, hrt := by decide, hc1 := Block77312.hc1985063, hpExp := Block77312.hpExp985063, ht := by decide },
  { original := ⟨77414, by norm_num⟩, p := 985079, hp := Block77312.hp985079, r := 966968, t := 71930, hrt := by decide, hc1 := Block77312.hc1985079, hpExp := Block77312.hpExp985079, ht := by decide },
  { original := ⟨77415, by norm_num⟩, p := 985109, hp := Block77312.hp985109, r := 860965, t := 356989, hrt := by decide, hc1 := Block77312.hc1985109, hpExp := Block77312.hpExp985109, ht := by decide },
  { original := ⟨77416, by norm_num⟩, p := 985121, hp := Block77312.hp985121, r := 194672, t := 172725, hrt := by decide, hc1 := Block77312.hc1985121, hpExp := Block77312.hpExp985121, ht := by decide },
  { original := ⟨77417, by norm_num⟩, p := 985129, hp := Block77312.hp985129, r := 34667, t := 198721, hrt := by decide, hc1 := Block77312.hc1985129, hpExp := Block77312.hpExp985129, ht := by decide },
  { original := ⟨77418, by norm_num⟩, p := 985129, hp := Block77312.hp985129, r := 222233, t := 870190, hrt := by decide, hc1 := Block77312.hc1985129, hpExp := Block77312.hpExp985129, ht := by decide },
  { original := ⟨77419, by norm_num⟩, p := 985129, hp := Block77312.hp985129, r := 626215, t := 901347, hrt := by decide, hc1 := Block77312.hc1985129, hpExp := Block77312.hpExp985129, ht := by decide },
  { original := ⟨77420, by norm_num⟩, p := 985177, hp := Block77312.hp985177, r := 158163, t := 377967, hrt := by decide, hc1 := Block77312.hc1985177, hpExp := Block77312.hpExp985177, ht := by decide },
  { original := ⟨77421, by norm_num⟩, p := 985213, hp := Block77312.hp985213, r := 580268, t := 125921, hrt := by decide, hc1 := Block77312.hc1985213, hpExp := Block77312.hpExp985213, ht := by decide },
  { original := ⟨77422, by norm_num⟩, p := 985213, hp := Block77312.hp985213, r := 800833, t := 779045, hrt := by decide, hc1 := Block77312.hc1985213, hpExp := Block77312.hpExp985213, ht := by decide },
  { original := ⟨77423, by norm_num⟩, p := 985213, hp := Block77312.hp985213, r := 925713, t := 80247, hrt := by decide, hc1 := Block77312.hc1985213, hpExp := Block77312.hpExp985213, ht := by decide },
  { original := ⟨77424, by norm_num⟩, p := 985253, hp := Block77312.hp985253, r := 257250, t := 27793, hrt := by decide, hc1 := Block77312.hc1985253, hpExp := Block77312.hpExp985253, ht := by decide },
  { original := ⟨77425, by norm_num⟩, p := 985277, hp := Block77312.hp985277, r := 901637, t := 551154, hrt := by decide, hc1 := Block77312.hc1985277, hpExp := Block77312.hpExp985277, ht := by decide },
  { original := ⟨77426, by norm_num⟩, p := 985279, hp := Block77312.hp985279, r := 765876, t := 145500, hrt := by decide, hc1 := Block77312.hc1985279, hpExp := Block77312.hpExp985279, ht := by decide },
  { original := ⟨77427, by norm_num⟩, p := 985291, hp := Block77312.hp985291, r := 142325, t := 62065, hrt := by decide, hc1 := Block77312.hc1985291, hpExp := Block77312.hpExp985291, ht := by decide },
  { original := ⟨77428, by norm_num⟩, p := 985291, hp := Block77312.hp985291, r := 650085, t := 551082, hrt := by decide, hc1 := Block77312.hc1985291, hpExp := Block77312.hpExp985291, ht := by decide },
  { original := ⟨77429, by norm_num⟩, p := 985291, hp := Block77312.hp985291, r := 839875, t := 372144, hrt := by decide, hc1 := Block77312.hc1985291, hpExp := Block77312.hpExp985291, ht := by decide },
  { original := ⟨77430, by norm_num⟩, p := 985301, hp := Block77312.hp985301, r := 424584, t := 974245, hrt := by decide, hc1 := Block77312.hc1985301, hpExp := Block77312.hpExp985301, ht := by decide },
  { original := ⟨77431, by norm_num⟩, p := 985307, hp := Block77312.hp985307, r := 312293, t := 719804, hrt := by decide, hc1 := Block77312.hc1985307, hpExp := Block77312.hpExp985307, ht := by decide },
  { original := ⟨77432, by norm_num⟩, p := 985331, hp := Block77312.hp985331, r := 736672, t := 459301, hrt := by decide, hc1 := Block77312.hc1985331, hpExp := Block77312.hpExp985331, ht := by decide },
  { original := ⟨77433, by norm_num⟩, p := 985339, hp := Block77312.hp985339, r := 79192, t := 367627, hrt := by decide, hc1 := Block77312.hc1985339, hpExp := Block77312.hpExp985339, ht := by decide },
  { original := ⟨77434, by norm_num⟩, p := 985339, hp := Block77312.hp985339, r := 357123, t := 717076, hrt := by decide, hc1 := Block77312.hc1985339, hpExp := Block77312.hpExp985339, ht := by decide },
  { original := ⟨77435, by norm_num⟩, p := 985339, hp := Block77312.hp985339, r := 714696, t := 885975, hrt := by decide, hc1 := Block77312.hc1985339, hpExp := Block77312.hpExp985339, ht := by decide },
  { original := ⟨77436, by norm_num⟩, p := 985351, hp := Block77312.hp985351, r := 944947, t := 953034, hrt := by decide, hc1 := Block77312.hc1985351, hpExp := Block77312.hpExp985351, ht := by decide },
  { original := ⟨77437, by norm_num⟩, p := 985379, hp := Block77312.hp985379, r := 720366, t := 31264, hrt := by decide, hc1 := Block77312.hc1985379, hpExp := Block77312.hpExp985379, ht := by decide },
  { original := ⟨77438, by norm_num⟩, p := 985399, hp := Block77312.hp985399, r := 7354, t := 230622, hrt := by decide, hc1 := Block77312.hc1985399, hpExp := Block77312.hpExp985399, ht := by decide },
  { original := ⟨77439, by norm_num⟩, p := 985399, hp := Block77312.hp985399, r := 181207, t := 129338, hrt := by decide, hc1 := Block77312.hc1985399, hpExp := Block77312.hpExp985399, ht := by decide },
  { original := ⟨77440, by norm_num⟩, p := 985399, hp := Block77312.hp985399, r := 619836, t := 625439, hrt := by decide, hc1 := Block77312.hc1985399, hpExp := Block77312.hpExp985399, ht := by decide },
  { original := ⟨77441, by norm_num⟩, p := 985417, hp := Block77312.hp985417, r := 850281, t := 595635, hrt := by decide, hc1 := Block77312.hc1985417, hpExp := Block77312.hpExp985417, ht := by decide },
  { original := ⟨77442, by norm_num⟩, p := 985433, hp := Block77312.hp985433, r := 376784, t := 717004, hrt := by decide, hc1 := Block77312.hc1985433, hpExp := Block77312.hpExp985433, ht := by decide },
  { original := ⟨77443, by norm_num⟩, p := 985447, hp := Block77312.hp985447, r := 52380, t := 343803, hrt := by decide, hc1 := Block77312.hc1985447, hpExp := Block77312.hpExp985447, ht := by decide },
  { original := ⟨77444, by norm_num⟩, p := 985463, hp := Block77312.hp985463, r := 593454, t := 778190, hrt := by decide, hc1 := Block77312.hc1985463, hpExp := Block77312.hpExp985463, ht := by decide },
  { original := ⟨77445, by norm_num⟩, p := 985483, hp := Block77312.hp985483, r := 903215, t := 160155, hrt := by decide, hc1 := Block77312.hc1985483, hpExp := Block77312.hpExp985483, ht := by decide },
  { original := ⟨77446, by norm_num⟩, p := 985487, hp := Block77312.hp985487, r := 519225, t := 157371, hrt := by decide, hc1 := Block77312.hc1985487, hpExp := Block77312.hpExp985487, ht := by decide },
  { original := ⟨77447, by norm_num⟩, p := 985499, hp := Block77312.hp985499, r := 747601, t := 913929, hrt := by decide, hc1 := Block77312.hc1985499, hpExp := Block77312.hpExp985499, ht := by decide },
  { original := ⟨77448, by norm_num⟩, p := 985499, hp := Block77312.hp985499, r := 827156, t := 849319, hrt := by decide, hc1 := Block77312.hc1985499, hpExp := Block77312.hpExp985499, ht := by decide },
  { original := ⟨77449, by norm_num⟩, p := 985499, hp := Block77312.hp985499, r := 906564, t := 207750, hrt := by decide, hc1 := Block77312.hc1985499, hpExp := Block77312.hpExp985499, ht := by decide },
  { original := ⟨77450, by norm_num⟩, p := 985519, hp := Block77312.hp985519, r := 888355, t := 136589, hrt := by decide, hc1 := Block77312.hc1985519, hpExp := Block77312.hpExp985519, ht := by decide },
  { original := ⟨77451, by norm_num⟩, p := 985601, hp := Block77312.hp985601, r := 536333, t := 302461, hrt := by decide, hc1 := Block77312.hc1985601, hpExp := Block77312.hpExp985601, ht := by decide },
  { original := ⟨77452, by norm_num⟩, p := 985657, hp := Block77312.hp985657, r := 97959, t := 562775, hrt := by decide, hc1 := Block77312.hc1985657, hpExp := Block77312.hpExp985657, ht := by decide },
  { original := ⟨77453, by norm_num⟩, p := 985667, hp := Block77312.hp985667, r := 190455, t := 786146, hrt := by decide, hc1 := Block77312.hc1985667, hpExp := Block77312.hpExp985667, ht := by decide },
  { original := ⟨77454, by norm_num⟩, p := 985679, hp := Block77312.hp985679, r := 883820, t := 342741, hrt := by decide, hc1 := Block77312.hc1985679, hpExp := Block77312.hpExp985679, ht := by decide },
  { original := ⟨77455, by norm_num⟩, p := 985703, hp := Block77312.hp985703, r := 280263, t := 653285, hrt := by decide, hc1 := Block77312.hc1985703, hpExp := Block77312.hpExp985703, ht := by decide },
  { original := ⟨77456, by norm_num⟩, p := 985703, hp := Block77312.hp985703, r := 753763, t := 967591, hrt := by decide, hc1 := Block77312.hc1985703, hpExp := Block77312.hpExp985703, ht := by decide },
  { original := ⟨77457, by norm_num⟩, p := 985703, hp := Block77312.hp985703, r := 908668, t := 350530, hrt := by decide, hc1 := Block77312.hc1985703, hpExp := Block77312.hpExp985703, ht := by decide },
  { original := ⟨77458, by norm_num⟩, p := 985723, hp := Block77312.hp985723, r := 971198, t := 612658, hrt := by decide, hc1 := Block77312.hc1985723, hpExp := Block77312.hpExp985723, ht := by decide },
  { original := ⟨77459, by norm_num⟩, p := 985729, hp := Block77312.hp985729, r := 326810, t := 576626, hrt := by decide, hc1 := Block77312.hc1985729, hpExp := Block77312.hpExp985729, ht := by decide },
  { original := ⟨77460, by norm_num⟩, p := 985741, hp := Block77312.hp985741, r := 783905, t := 168427, hrt := by decide, hc1 := Block77312.hc1985741, hpExp := Block77312.hpExp985741, ht := by decide },
  { original := ⟨77461, by norm_num⟩, p := 985759, hp := Block77312.hp985759, r := 340833, t := 254619, hrt := by decide, hc1 := Block77312.hc1985759, hpExp := Block77312.hpExp985759, ht := by decide },
  { original := ⟨77462, by norm_num⟩, p := 985781, hp := Block77312.hp985781, r := 581000, t := 770757, hrt := by decide, hc1 := Block77312.hc1985781, hpExp := Block77312.hpExp985781, ht := by decide },
  { original := ⟨77463, by norm_num⟩, p := 985799, hp := Block77312.hp985799, r := 92150, t := 924355, hrt := by decide, hc1 := Block77312.hc1985799, hpExp := Block77312.hpExp985799, ht := by decide },
  { original := ⟨77464, by norm_num⟩, p := 985799, hp := Block77312.hp985799, r := 464990, t := 755307, hrt := by decide, hc1 := Block77312.hc1985799, hpExp := Block77312.hpExp985799, ht := by decide },
  { original := ⟨77465, by norm_num⟩, p := 985799, hp := Block77312.hp985799, r := 714787, t := 291936, hrt := by decide, hc1 := Block77312.hc1985799, hpExp := Block77312.hpExp985799, ht := by decide },
  { original := ⟨77466, by norm_num⟩, p := 985807, hp := Block77312.hp985807, r := 627366, t := 703370, hrt := by decide, hc1 := Block77312.hc1985807, hpExp := Block77312.hpExp985807, ht := by decide },
  { original := ⟨77467, by norm_num⟩, p := 985819, hp := Block77312.hp985819, r := 382057, t := 498426, hrt := by decide, hc1 := Block77312.hc1985819, hpExp := Block77312.hpExp985819, ht := by decide },
  { original := ⟨77468, by norm_num⟩, p := 985871, hp := Block77312.hp985871, r := 443365, t := 213847, hrt := by decide, hc1 := Block77312.hc1985871, hpExp := Block77312.hpExp985871, ht := by decide },
  { original := ⟨77469, by norm_num⟩, p := 985877, hp := Block77312.hp985877, r := 669093, t := 37508, hrt := by decide, hc1 := Block77312.hc1985877, hpExp := Block77312.hpExp985877, ht := by decide },
  { original := ⟨77470, by norm_num⟩, p := 985921, hp := Block77312.hp985921, r := 33159, t := 57467, hrt := by decide, hc1 := Block77312.hc1985921, hpExp := Block77312.hpExp985921, ht := by decide },
  { original := ⟨77471, by norm_num⟩, p := 985921, hp := Block77312.hp985921, r := 72181, t := 887321, hrt := by decide, hc1 := Block77312.hc1985921, hpExp := Block77312.hpExp985921, ht := by decide },
  { original := ⟨77472, by norm_num⟩, p := 985921, hp := Block77312.hp985921, r := 478367, t := 41133, hrt := by decide, hc1 := Block77312.hc1985921, hpExp := Block77312.hpExp985921, ht := by decide },
  { original := ⟨77473, by norm_num⟩, p := 985937, hp := Block77312.hp985937, r := 520602, t := 119084, hrt := by decide, hc1 := Block77312.hc1985937, hpExp := Block77312.hpExp985937, ht := by decide },
  { original := ⟨77474, by norm_num⟩, p := 985951, hp := Block77312.hp985951, r := 952767, t := 60191, hrt := by decide, hc1 := Block77312.hc1985951, hpExp := Block77312.hpExp985951, ht := by decide },
  { original := ⟨77475, by norm_num⟩, p := 985969, hp := Block77312.hp985969, r := 79384, t := 252482, hrt := by decide, hc1 := Block77312.hc1985969, hpExp := Block77312.hpExp985969, ht := by decide },
  { original := ⟨77476, by norm_num⟩, p := 985973, hp := Block77312.hp985973, r := 861690, t := 358172, hrt := by decide, hc1 := Block77312.hc1985973, hpExp := Block77312.hpExp985973, ht := by decide },
  { original := ⟨77477, by norm_num⟩, p := 985979, hp := Block77312.hp985979, r := 68472, t := 834233, hrt := by decide, hc1 := Block77312.hc1985979, hpExp := Block77312.hpExp985979, ht := by decide },
  { original := ⟨77478, by norm_num⟩, p := 985979, hp := Block77312.hp985979, r := 358826, t := 469806, hrt := by decide, hc1 := Block77312.hc1985979, hpExp := Block77312.hpExp985979, ht := by decide },
  { original := ⟨77479, by norm_num⟩, p := 985979, hp := Block77312.hp985979, r := 410424, t := 667919, hrt := by decide, hc1 := Block77312.hc1985979, hpExp := Block77312.hpExp985979, ht := by decide },
  { original := ⟨77480, by norm_num⟩, p := 985981, hp := Block77312.hp985981, r := 167100, t := 837653, hrt := by decide, hc1 := Block77312.hc1985981, hpExp := Block77312.hpExp985981, ht := by decide },
  { original := ⟨77481, by norm_num⟩, p := 985993, hp := Block77312.hp985993, r := 767584, t := 292903, hrt := by decide, hc1 := Block77312.hc1985993, hpExp := Block77312.hpExp985993, ht := by decide },
  { original := ⟨77482, by norm_num⟩, p := 985997, hp := Block77312.hp985997, r := 309010, t := 403907, hrt := by decide, hc1 := Block77312.hc1985997, hpExp := Block77312.hpExp985997, ht := by decide },
  { original := ⟨77483, by norm_num⟩, p := 986023, hp := Block77312.hp986023, r := 70325, t := 11420, hrt := by decide, hc1 := Block77312.hc1986023, hpExp := Block77312.hpExp986023, ht := by decide },
  { original := ⟨77484, by norm_num⟩, p := 986047, hp := Block77312.hp986047, r := 324266, t := 622350, hrt := by decide, hc1 := Block77312.hc1986047, hpExp := Block77312.hpExp986047, ht := by decide },
  { original := ⟨77485, by norm_num⟩, p := 986047, hp := Block77312.hp986047, r := 576427, t := 50079, hrt := by decide, hc1 := Block77312.hc1986047, hpExp := Block77312.hpExp986047, ht := by decide },
  { original := ⟨77486, by norm_num⟩, p := 986047, hp := Block77312.hp986047, r := 893557, t := 313618, hrt := by decide, hc1 := Block77312.hc1986047, hpExp := Block77312.hpExp986047, ht := by decide },
  { original := ⟨77487, by norm_num⟩, p := 986147, hp := Block77312.hp986147, r := 164435, t := 873772, hrt := by decide, hc1 := Block77312.hc1986147, hpExp := Block77312.hpExp986147, ht := by decide },
  { original := ⟨77488, by norm_num⟩, p := 986147, hp := Block77312.hp986147, r := 407631, t := 316919, hrt := by decide, hc1 := Block77312.hc1986147, hpExp := Block77312.hpExp986147, ht := by decide },
  { original := ⟨77489, by norm_num⟩, p := 986147, hp := Block77312.hp986147, r := 561858, t := 781603, hrt := by decide, hc1 := Block77312.hc1986147, hpExp := Block77312.hpExp986147, ht := by decide },
  { original := ⟨77490, by norm_num⟩, p := 986149, hp := Block77312.hp986149, r := 138989, t := 142533, hrt := by decide, hc1 := Block77312.hc1986149, hpExp := Block77312.hpExp986149, ht := by decide },
  { original := ⟨77491, by norm_num⟩, p := 986177, hp := Block77312.hp986177, r := 920968, t := 392409, hrt := by decide, hc1 := Block77312.hc1986177, hpExp := Block77312.hpExp986177, ht := by decide },
  { original := ⟨77492, by norm_num⟩, p := 986189, hp := Block77312.hp986189, r := 82759, t := 182526, hrt := by decide, hc1 := Block77312.hc1986189, hpExp := Block77312.hpExp986189, ht := by decide },
  { original := ⟨77493, by norm_num⟩, p := 986189, hp := Block77312.hp986189, r := 475732, t := 864246, hrt := by decide, hc1 := Block77312.hc1986189, hpExp := Block77312.hpExp986189, ht := by decide },
  { original := ⟨77494, by norm_num⟩, p := 986189, hp := Block77312.hp986189, r := 975988, t := 925606, hrt := by decide, hc1 := Block77312.hc1986189, hpExp := Block77312.hpExp986189, ht := by decide },
  { original := ⟨77495, by norm_num⟩, p := 986191, hp := Block77312.hp986191, r := 157469, t := 320344, hrt := by decide, hc1 := Block77312.hc1986191, hpExp := Block77312.hpExp986191, ht := by decide },
  { original := ⟨77496, by norm_num⟩, p := 986197, hp := Block77312.hp986197, r := 529610, t := 436812, hrt := by decide, hc1 := Block77312.hc1986197, hpExp := Block77312.hpExp986197, ht := by decide },
  { original := ⟨77497, by norm_num⟩, p := 986207, hp := Block77312.hp986207, r := 818141, t := 825061, hrt := by decide, hc1 := Block77312.hc1986207, hpExp := Block77312.hpExp986207, ht := by decide },
  { original := ⟨77498, by norm_num⟩, p := 986213, hp := Block77312.hp986213, r := 109281, t := 177081, hrt := by decide, hc1 := Block77312.hc1986213, hpExp := Block77312.hpExp986213, ht := by decide },
  { original := ⟨77499, by norm_num⟩, p := 986267, hp := Block77312.hp986267, r := 412416, t := 447569, hrt := by decide, hc1 := Block77312.hc1986267, hpExp := Block77312.hpExp986267, ht := by decide },
  { original := ⟨77500, by norm_num⟩, p := 986281, hp := Block77312.hp986281, r := 48293, t := 703845, hrt := by decide, hc1 := Block77312.hc1986281, hpExp := Block77312.hpExp986281, ht := by decide },
  { original := ⟨77501, by norm_num⟩, p := 986287, hp := Block77312.hp986287, r := 303078, t := 255879, hrt := by decide, hc1 := Block77312.hc1986287, hpExp := Block77312.hpExp986287, ht := by decide },
  { original := ⟨77502, by norm_num⟩, p := 986287, hp := Block77312.hp986287, r := 434488, t := 431392, hrt := by decide, hc1 := Block77312.hc1986287, hpExp := Block77312.hpExp986287, ht := by decide },
  { original := ⟨77503, by norm_num⟩, p := 986287, hp := Block77312.hp986287, r := 971048, t := 299016, hrt := by decide, hc1 := Block77312.hc1986287, hpExp := Block77312.hpExp986287, ht := by decide },
  { original := ⟨77504, by norm_num⟩, p := 986339, hp := Block77312.hp986339, r := 144381, t := 215896, hrt := by decide, hc1 := Block77312.hc1986339, hpExp := Block77312.hpExp986339, ht := by decide },
  { original := ⟨77505, by norm_num⟩, p := 986369, hp := Block77312.hp986369, r := 19128, t := 227810, hrt := by decide, hc1 := Block77312.hc1986369, hpExp := Block77312.hpExp986369, ht := by decide },
  { original := ⟨77506, by norm_num⟩, p := 986369, hp := Block77312.hp986369, r := 493034, t := 753726, hrt := by decide, hc1 := Block77312.hc1986369, hpExp := Block77312.hpExp986369, ht := by decide },
  { original := ⟨77507, by norm_num⟩, p := 986369, hp := Block77312.hp986369, r := 856782, t := 4833, hrt := by decide, hc1 := Block77312.hc1986369, hpExp := Block77312.hpExp986369, ht := by decide },
  { original := ⟨77508, by norm_num⟩, p := 986411, hp := Block77312.hp986411, r := 931425, t := 784318, hrt := by decide, hc1 := Block77312.hc1986411, hpExp := Block77312.hpExp986411, ht := by decide },
  { original := ⟨77509, by norm_num⟩, p := 986417, hp := Block77312.hp986417, r := 802182, t := 272159, hrt := by decide, hc1 := Block77312.hc1986417, hpExp := Block77312.hpExp986417, ht := by decide },
  { original := ⟨77510, by norm_num⟩, p := 986429, hp := Block77312.hp986429, r := 62700, t := 673922, hrt := by decide, hc1 := Block77312.hc1986429, hpExp := Block77312.hpExp986429, ht := by decide },
  { original := ⟨77511, by norm_num⟩, p := 986437, hp := Block77312.hp986437, r := 971634, t := 835765, hrt := by decide, hc1 := Block77312.hc1986437, hpExp := Block77312.hpExp986437, ht := by decide },
  { original := ⟨77512, by norm_num⟩, p := 986471, hp := Block77312.hp986471, r := 29718, t := 122209, hrt := by decide, hc1 := Block77312.hc1986471, hpExp := Block77312.hpExp986471, ht := by decide },
  { original := ⟨77513, by norm_num⟩, p := 986471, hp := Block77312.hp986471, r := 169050, t := 76704, hrt := by decide, hc1 := Block77312.hc1986471, hpExp := Block77312.hpExp986471, ht := by decide },
  { original := ⟨77514, by norm_num⟩, p := 986471, hp := Block77312.hp986471, r := 223136, t := 787558, hrt := by decide, hc1 := Block77312.hc1986471, hpExp := Block77312.hpExp986471, ht := by decide },
  { original := ⟨77515, by norm_num⟩, p := 986497, hp := Block77312.hp986497, r := 615825, t := 585500, hrt := by decide, hc1 := Block77312.hc1986497, hpExp := Block77312.hpExp986497, ht := by decide },
  { original := ⟨77516, by norm_num⟩, p := 986507, hp := Block77312.hp986507, r := 403506, t := 402992, hrt := by decide, hc1 := Block77312.hc1986507, hpExp := Block77312.hpExp986507, ht := by decide },
  { original := ⟨77517, by norm_num⟩, p := 986509, hp := Block77312.hp986509, r := 722574, t := 408638, hrt := by decide, hc1 := Block77312.hc1986509, hpExp := Block77312.hpExp986509, ht := by decide },
  { original := ⟨77518, by norm_num⟩, p := 986533, hp := Block77312.hp986533, r := 411718, t := 427529, hrt := by decide, hc1 := Block77312.hc1986533, hpExp := Block77312.hpExp986533, ht := by decide },
  { original := ⟨77519, by norm_num⟩, p := 986563, hp := Block77312.hp986563, r := 450974, t := 570988, hrt := by decide, hc1 := Block77312.hc1986563, hpExp := Block77312.hpExp986563, ht := by decide },
  { original := ⟨77520, by norm_num⟩, p := 986567, hp := Block77312.hp986567, r := 423445, t := 832675, hrt := by decide, hc1 := Block77312.hc1986567, hpExp := Block77312.hpExp986567, ht := by decide },
  { original := ⟨77521, by norm_num⟩, p := 986569, hp := Block77312.hp986569, r := 416703, t := 43125, hrt := by decide, hc1 := Block77312.hc1986569, hpExp := Block77312.hpExp986569, ht := by decide },
  { original := ⟨77522, by norm_num⟩, p := 986599, hp := Block77312.hp986599, r := 56155, t := 126417, hrt := by decide, hc1 := Block77312.hc1986599, hpExp := Block77312.hpExp986599, ht := by decide },
  { original := ⟨77523, by norm_num⟩, p := 986599, hp := Block77312.hp986599, r := 453215, t := 691869, hrt := by decide, hc1 := Block77312.hc1986599, hpExp := Block77312.hpExp986599, ht := by decide },
  { original := ⟨77524, by norm_num⟩, p := 986599, hp := Block77312.hp986599, r := 894888, t := 168313, hrt := by decide, hc1 := Block77312.hc1986599, hpExp := Block77312.hpExp986599, ht := by decide },
  { original := ⟨77525, by norm_num⟩, p := 986633, hp := Block77312.hp986633, r := 140938, t := 198206, hrt := by decide, hc1 := Block77312.hc1986633, hpExp := Block77312.hpExp986633, ht := by decide },
  { original := ⟨77526, by norm_num⟩, p := 986633, hp := Block77312.hp986633, r := 458036, t := 603091, hrt := by decide, hc1 := Block77312.hc1986633, hpExp := Block77312.hpExp986633, ht := by decide },
  { original := ⟨77527, by norm_num⟩, p := 986633, hp := Block77312.hp986633, r := 817811, t := 185336, hrt := by decide, hc1 := Block77312.hc1986633, hpExp := Block77312.hpExp986633, ht := by decide },
  { original := ⟨77528, by norm_num⟩, p := 986641, hp := Block77312.hp986641, r := 635430, t := 64625, hrt := by decide, hc1 := Block77312.hc1986641, hpExp := Block77312.hpExp986641, ht := by decide },
  { original := ⟨77529, by norm_num⟩, p := 986659, hp := Block77312.hp986659, r := 725995, t := 137144, hrt := by decide, hc1 := Block77312.hc1986659, hpExp := Block77312.hpExp986659, ht := by decide },
  { original := ⟨77530, by norm_num⟩, p := 986693, hp := Block77312.hp986693, r := 135440, t := 733825, hrt := by decide, hc1 := Block77312.hc1986693, hpExp := Block77312.hpExp986693, ht := by decide },
  { original := ⟨77531, by norm_num⟩, p := 986693, hp := Block77312.hp986693, r := 198377, t := 502392, hrt := by decide, hc1 := Block77312.hc1986693, hpExp := Block77312.hpExp986693, ht := by decide },
  { original := ⟨77532, by norm_num⟩, p := 986693, hp := Block77312.hp986693, r := 719227, t := 737169, hrt := by decide, hc1 := Block77312.hc1986693, hpExp := Block77312.hpExp986693, ht := by decide },
  { original := ⟨77533, by norm_num⟩, p := 986729, hp := Block77312.hp986729, r := 674047, t := 759693, hrt := by decide, hc1 := Block77312.hc1986729, hpExp := Block77312.hpExp986729, ht := by decide },
  { original := ⟨77534, by norm_num⟩, p := 986749, hp := Block77312.hp986749, r := 115965, t := 93381, hrt := by decide, hc1 := Block77312.hc1986749, hpExp := Block77312.hpExp986749, ht := by decide },
  { original := ⟨77535, by norm_num⟩, p := 986759, hp := Block77312.hp986759, r := 479557, t := 335219, hrt := by decide, hc1 := Block77312.hc1986759, hpExp := Block77312.hpExp986759, ht := by decide },
  { original := ⟨77536, by norm_num⟩, p := 986759, hp := Block77312.hp986759, r := 633230, t := 496917, hrt := by decide, hc1 := Block77312.hc1986759, hpExp := Block77312.hpExp986759, ht := by decide },
  { original := ⟨77537, by norm_num⟩, p := 986759, hp := Block77312.hp986759, r := 913705, t := 154623, hrt := by decide, hc1 := Block77312.hc1986759, hpExp := Block77312.hpExp986759, ht := by decide },
  { original := ⟨77538, by norm_num⟩, p := 986767, hp := Block77312.hp986767, r := 979608, t := 403907, hrt := by decide, hc1 := Block77312.hc1986767, hpExp := Block77312.hpExp986767, ht := by decide },
  { original := ⟨77539, by norm_num⟩, p := 986779, hp := Block77312.hp986779, r := 938068, t := 644551, hrt := by decide, hc1 := Block77312.hc1986779, hpExp := Block77312.hpExp986779, ht := by decide },
  { original := ⟨77540, by norm_num⟩, p := 986813, hp := Block77312.hp986813, r := 707746, t := 377526, hrt := by decide, hc1 := Block77312.hc1986813, hpExp := Block77312.hpExp986813, ht := by decide },
  { original := ⟨77541, by norm_num⟩, p := 986819, hp := Block77312.hp986819, r := 100073, t := 29749, hrt := by decide, hc1 := Block77312.hc1986819, hpExp := Block77312.hpExp986819, ht := by decide },
  { original := ⟨77542, by norm_num⟩, p := 986837, hp := Block77312.hp986837, r := 53451, t := 511845, hrt := by decide, hc1 := Block77312.hc1986837, hpExp := Block77312.hpExp986837, ht := by decide },
  { original := ⟨77543, by norm_num⟩, p := 986851, hp := Block77312.hp986851, r := 943957, t := 812460, hrt := by decide, hc1 := Block77312.hc1986851, hpExp := Block77312.hpExp986851, ht := by decide },
  { original := ⟨77544, by norm_num⟩, p := 986903, hp := Block77312.hp986903, r := 821672, t := 87683, hrt := by decide, hc1 := Block77312.hc1986903, hpExp := Block77312.hpExp986903, ht := by decide },
  { original := ⟨77545, by norm_num⟩, p := 986927, hp := Block77312.hp986927, r := 2177, t := 803724, hrt := by decide, hc1 := Block77312.hc1986927, hpExp := Block77312.hpExp986927, ht := by decide },
  { original := ⟨77546, by norm_num⟩, p := 986927, hp := Block77312.hp986927, r := 19033, t := 946735, hrt := by decide, hc1 := Block77312.hc1986927, hpExp := Block77312.hpExp986927, ht := by decide },
  { original := ⟨77547, by norm_num⟩, p := 986927, hp := Block77312.hp986927, r := 455731, t := 223395, hrt := by decide, hc1 := Block77312.hc1986927, hpExp := Block77312.hpExp986927, ht := by decide },
  { original := ⟨77548, by norm_num⟩, p := 986929, hp := Block77312.hp986929, r := 799123, t := 862256, hrt := by decide, hc1 := Block77312.hc1986929, hpExp := Block77312.hpExp986929, ht := by decide },
  { original := ⟨77549, by norm_num⟩, p := 986959, hp := Block77312.hp986959, r := 300584, t := 392667, hrt := by decide, hc1 := Block77312.hc1986959, hpExp := Block77312.hpExp986959, ht := by decide },
  { original := ⟨77550, by norm_num⟩, p := 986981, hp := Block77312.hp986981, r := 429768, t := 108347, hrt := by decide, hc1 := Block77312.hc1986981, hpExp := Block77312.hpExp986981, ht := by decide },
  { original := ⟨77551, by norm_num⟩, p := 986983, hp := Block77312.hp986983, r := 25756, t := 174822, hrt := by decide, hc1 := Block77312.hc1986983, hpExp := Block77312.hpExp986983, ht := by decide },
  { original := ⟨77552, by norm_num⟩, p := 986983, hp := Block77312.hp986983, r := 44986, t := 400645, hrt := by decide, hc1 := Block77312.hc1986983, hpExp := Block77312.hpExp986983, ht := by decide },
  { original := ⟨77553, by norm_num⟩, p := 986983, hp := Block77312.hp986983, r := 558081, t := 411516, hrt := by decide, hc1 := Block77312.hc1986983, hpExp := Block77312.hpExp986983, ht := by decide },
  { original := ⟨77554, by norm_num⟩, p := 986989, hp := Block77312.hp986989, r := 150157, t := 49716, hrt := by decide, hc1 := Block77312.hc1986989, hpExp := Block77312.hpExp986989, ht := by decide },
  { original := ⟨77555, by norm_num⟩, p := 986989, hp := Block77312.hp986989, r := 154498, t := 288372, hrt := by decide, hc1 := Block77312.hc1986989, hpExp := Block77312.hpExp986989, ht := by decide },
  { original := ⟨77556, by norm_num⟩, p := 986989, hp := Block77312.hp986989, r := 894511, t := 648901, hrt := by decide, hc1 := Block77312.hc1986989, hpExp := Block77312.hpExp986989, ht := by decide },
  { original := ⟨77557, by norm_num⟩, p := 987043, hp := Block77312.hp987043, r := 656395, t := 118166, hrt := by decide, hc1 := Block77312.hc1987043, hpExp := Block77312.hpExp987043, ht := by decide },
  { original := ⟨77558, by norm_num⟩, p := 987053, hp := Block77312.hp987053, r := 915276, t := 108587, hrt := by decide, hc1 := Block77312.hc1987053, hpExp := Block77312.hpExp987053, ht := by decide },
  { original := ⟨77559, by norm_num⟩, p := 987061, hp := Block77312.hp987061, r := 797210, t := 634727, hrt := by decide, hc1 := Block77312.hc1987061, hpExp := Block77312.hpExp987061, ht := by decide },
  { original := ⟨77560, by norm_num⟩, p := 987067, hp := Block77312.hp987067, r := 955903, t := 796974, hrt := by decide, hc1 := Block77312.hc1987067, hpExp := Block77312.hpExp987067, ht := by decide },
  { original := ⟨77561, by norm_num⟩, p := 987079, hp := Block77312.hp987079, r := 803800, t := 28808, hrt := by decide, hc1 := Block77312.hc1987079, hpExp := Block77312.hpExp987079, ht := by decide },
  { original := ⟨77562, by norm_num⟩, p := 987083, hp := Block77312.hp987083, r := 232756, t := 45571, hrt := by decide, hc1 := Block77312.hc1987083, hpExp := Block77312.hpExp987083, ht := by decide },
  { original := ⟨77563, by norm_num⟩, p := 987089, hp := Block77312.hp987089, r := 536027, t := 745196, hrt := by decide, hc1 := Block77312.hc1987089, hpExp := Block77312.hpExp987089, ht := by decide },
  { original := ⟨77564, by norm_num⟩, p := 987097, hp := Block77312.hp987097, r := 126585, t := 574892, hrt := by decide, hc1 := Block77312.hc1987097, hpExp := Block77312.hpExp987097, ht := by decide },
  { original := ⟨77565, by norm_num⟩, p := 987101, hp := Block77312.hp987101, r := 183375, t := 206101, hrt := by decide, hc1 := Block77312.hc1987101, hpExp := Block77312.hpExp987101, ht := by decide },
  { original := ⟨77566, by norm_num⟩, p := 987101, hp := Block77312.hp987101, r := 211656, t := 353888, hrt := by decide, hc1 := Block77312.hc1987101, hpExp := Block77312.hpExp987101, ht := by decide },
  { original := ⟨77567, by norm_num⟩, p := 987101, hp := Block77312.hp987101, r := 488609, t := 427112, hrt := by decide, hc1 := Block77312.hc1987101, hpExp := Block77312.hpExp987101, ht := by decide },
  { original := ⟨77568, by norm_num⟩, p := 987127, hp := Block77312.hp987127, r := 136846, t := 707586, hrt := by decide, hc1 := Block77312.hc1987127, hpExp := Block77312.hpExp987127, ht := by decide },
  { original := ⟨77569, by norm_num⟩, p := 987127, hp := Block77312.hp987127, r := 386415, t := 29702, hrt := by decide, hc1 := Block77312.hc1987127, hpExp := Block77312.hpExp987127, ht := by decide },
  { original := ⟨77570, by norm_num⟩, p := 987127, hp := Block77312.hp987127, r := 788118, t := 249839, hrt := by decide, hc1 := Block77312.hc1987127, hpExp := Block77312.hpExp987127, ht := by decide },
  { original := ⟨77571, by norm_num⟩, p := 987191, hp := Block77312.hp987191, r := 79531, t := 862701, hrt := by decide, hc1 := Block77312.hc1987191, hpExp := Block77312.hpExp987191, ht := by decide },
  { original := ⟨77572, by norm_num⟩, p := 987191, hp := Block77312.hp987191, r := 364699, t := 627168, hrt := by decide, hc1 := Block77312.hc1987191, hpExp := Block77312.hpExp987191, ht := by decide },
  { original := ⟨77573, by norm_num⟩, p := 987191, hp := Block77312.hp987191, r := 723020, t := 484513, hrt := by decide, hc1 := Block77312.hc1987191, hpExp := Block77312.hpExp987191, ht := by decide },
  { original := ⟨77574, by norm_num⟩, p := 987199, hp := Block77312.hp987199, r := 578297, t := 765142, hrt := by decide, hc1 := Block77312.hc1987199, hpExp := Block77312.hpExp987199, ht := by decide },
  { original := ⟨77575, by norm_num⟩, p := 987209, hp := Block77312.hp987209, r := 332936, t := 111387, hrt := by decide, hc1 := Block77312.hc1987209, hpExp := Block77312.hpExp987209, ht := by decide },
  { original := ⟨77576, by norm_num⟩, p := 987211, hp := Block77312.hp987211, r := 91113, t := 258708, hrt := by decide, hc1 := Block77312.hc1987211, hpExp := Block77312.hpExp987211, ht := by decide },
  { original := ⟨77577, by norm_num⟩, p := 987227, hp := Block77312.hp987227, r := 477596, t := 250218, hrt := by decide, hc1 := Block77312.hc1987227, hpExp := Block77312.hpExp987227, ht := by decide },
  { original := ⟨77578, by norm_num⟩, p := 987293, hp := Block77312.hp987293, r := 306462, t := 619524, hrt := by decide, hc1 := Block77312.hc1987293, hpExp := Block77312.hpExp987293, ht := by decide },
  { original := ⟨77579, by norm_num⟩, p := 987353, hp := Block77312.hp987353, r := 39225, t := 714601, hrt := by decide, hc1 := Block77312.hc1987353, hpExp := Block77312.hpExp987353, ht := by decide },
  { original := ⟨77580, by norm_num⟩, p := 987353, hp := Block77312.hp987353, r := 702791, t := 759172, hrt := by decide, hc1 := Block77312.hc1987353, hpExp := Block77312.hpExp987353, ht := by decide },
  { original := ⟨77581, by norm_num⟩, p := 987353, hp := Block77312.hp987353, r := 836136, t := 500933, hrt := by decide, hc1 := Block77312.hc1987353, hpExp := Block77312.hpExp987353, ht := by decide },
  { original := ⟨77582, by norm_num⟩, p := 987361, hp := Block77312.hp987361, r := 66786, t := 280107, hrt := by decide, hc1 := Block77312.hc1987361, hpExp := Block77312.hpExp987361, ht := by decide },
  { original := ⟨77583, by norm_num⟩, p := 987361, hp := Block77312.hp987361, r := 640285, t := 724200, hrt := by decide, hc1 := Block77312.hc1987361, hpExp := Block77312.hpExp987361, ht := by decide },
  { original := ⟨77584, by norm_num⟩, p := 987361, hp := Block77312.hp987361, r := 926979, t := 970415, hrt := by decide, hc1 := Block77312.hc1987361, hpExp := Block77312.hpExp987361, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime77312 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert77312 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert77312_original : CertSeq 77312 cert77312 := by intro i; fin_cases i <;> rfl

theorem cert77312_rawRoot (i : Fin 256) : rawEval (cert77312 i).p (cert77312 i).r = 0 := by
  exact cert_rawRoot (cert77312 i)

@[simp] theorem prime77312_absNorm (i : Fin 256) :
    (prime77312 i).asIdeal.absNorm = (cert77312 i).p := by
  simp [prime77312]

@[simp] theorem prime77312_inertiaDeg (i : Fin 256) :
    (prime77312 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime77312]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert77312_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert77312_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime77312_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime77312_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
