import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block46848
theorem hp571331 : Nat.Prime 571331 := by norm_num
theorem hc1571331 : (K28Cubic.c1 : ZMod 571331) ≠ 0 := by decide
theorem hpExp571331 : ¬ 571331 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571331 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571339 : Nat.Prime 571339 := by norm_num
theorem hc1571339 : (K28Cubic.c1 : ZMod 571339) ≠ 0 := by decide
theorem hpExp571339 : ¬ 571339 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571339 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571369 : Nat.Prime 571369 := by norm_num
theorem hc1571369 : (K28Cubic.c1 : ZMod 571369) ≠ 0 := by decide
theorem hpExp571369 : ¬ 571369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571381 : Nat.Prime 571381 := by norm_num
theorem hc1571381 : (K28Cubic.c1 : ZMod 571381) ≠ 0 := by decide
theorem hpExp571381 : ¬ 571381 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571381 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571399 : Nat.Prime 571399 := by norm_num
theorem hc1571399 : (K28Cubic.c1 : ZMod 571399) ≠ 0 := by decide
theorem hpExp571399 : ¬ 571399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571409 : Nat.Prime 571409 := by norm_num
theorem hc1571409 : (K28Cubic.c1 : ZMod 571409) ≠ 0 := by decide
theorem hpExp571409 : ¬ 571409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571471 : Nat.Prime 571471 := by norm_num
theorem hc1571471 : (K28Cubic.c1 : ZMod 571471) ≠ 0 := by decide
theorem hpExp571471 : ¬ 571471 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571471 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571477 : Nat.Prime 571477 := by norm_num
theorem hc1571477 : (K28Cubic.c1 : ZMod 571477) ≠ 0 := by decide
theorem hpExp571477 : ¬ 571477 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571477 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571541 : Nat.Prime 571541 := by norm_num
theorem hc1571541 : (K28Cubic.c1 : ZMod 571541) ≠ 0 := by decide
theorem hpExp571541 : ¬ 571541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571583 : Nat.Prime 571583 := by norm_num
theorem hc1571583 : (K28Cubic.c1 : ZMod 571583) ≠ 0 := by decide
theorem hpExp571583 : ¬ 571583 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571583 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571589 : Nat.Prime 571589 := by norm_num
theorem hc1571589 : (K28Cubic.c1 : ZMod 571589) ≠ 0 := by decide
theorem hpExp571589 : ¬ 571589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571601 : Nat.Prime 571601 := by norm_num
theorem hc1571601 : (K28Cubic.c1 : ZMod 571601) ≠ 0 := by decide
theorem hpExp571601 : ¬ 571601 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571601 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571657 : Nat.Prime 571657 := by norm_num
theorem hc1571657 : (K28Cubic.c1 : ZMod 571657) ≠ 0 := by decide
theorem hpExp571657 : ¬ 571657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571673 : Nat.Prime 571673 := by norm_num
theorem hc1571673 : (K28Cubic.c1 : ZMod 571673) ≠ 0 := by decide
theorem hpExp571673 : ¬ 571673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571679 : Nat.Prime 571679 := by norm_num
theorem hc1571679 : (K28Cubic.c1 : ZMod 571679) ≠ 0 := by decide
theorem hpExp571679 : ¬ 571679 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571679 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571699 : Nat.Prime 571699 := by norm_num
theorem hc1571699 : (K28Cubic.c1 : ZMod 571699) ≠ 0 := by decide
theorem hpExp571699 : ¬ 571699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571709 : Nat.Prime 571709 := by norm_num
theorem hc1571709 : (K28Cubic.c1 : ZMod 571709) ≠ 0 := by decide
theorem hpExp571709 : ¬ 571709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571721 : Nat.Prime 571721 := by norm_num
theorem hc1571721 : (K28Cubic.c1 : ZMod 571721) ≠ 0 := by decide
theorem hpExp571721 : ¬ 571721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571741 : Nat.Prime 571741 := by norm_num
theorem hc1571741 : (K28Cubic.c1 : ZMod 571741) ≠ 0 := by decide
theorem hpExp571741 : ¬ 571741 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571741 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571783 : Nat.Prime 571783 := by norm_num
theorem hc1571783 : (K28Cubic.c1 : ZMod 571783) ≠ 0 := by decide
theorem hpExp571783 : ¬ 571783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571789 : Nat.Prime 571789 := by norm_num
theorem hc1571789 : (K28Cubic.c1 : ZMod 571789) ≠ 0 := by decide
theorem hpExp571789 : ¬ 571789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571799 : Nat.Prime 571799 := by norm_num
theorem hc1571799 : (K28Cubic.c1 : ZMod 571799) ≠ 0 := by decide
theorem hpExp571799 : ¬ 571799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571801 : Nat.Prime 571801 := by norm_num
theorem hc1571801 : (K28Cubic.c1 : ZMod 571801) ≠ 0 := by decide
theorem hpExp571801 : ¬ 571801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571811 : Nat.Prime 571811 := by norm_num
theorem hc1571811 : (K28Cubic.c1 : ZMod 571811) ≠ 0 := by decide
theorem hpExp571811 : ¬ 571811 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571811 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571841 : Nat.Prime 571841 := by norm_num
theorem hc1571841 : (K28Cubic.c1 : ZMod 571841) ≠ 0 := by decide
theorem hpExp571841 : ¬ 571841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571853 : Nat.Prime 571853 := by norm_num
theorem hc1571853 : (K28Cubic.c1 : ZMod 571853) ≠ 0 := by decide
theorem hpExp571853 : ¬ 571853 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571853 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571861 : Nat.Prime 571861 := by norm_num
theorem hc1571861 : (K28Cubic.c1 : ZMod 571861) ≠ 0 := by decide
theorem hpExp571861 : ¬ 571861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571871 : Nat.Prime 571871 := by norm_num
theorem hc1571871 : (K28Cubic.c1 : ZMod 571871) ≠ 0 := by decide
theorem hpExp571871 : ¬ 571871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571873 : Nat.Prime 571873 := by norm_num
theorem hc1571873 : (K28Cubic.c1 : ZMod 571873) ≠ 0 := by decide
theorem hpExp571873 : ¬ 571873 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571873 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571877 : Nat.Prime 571877 := by norm_num
theorem hc1571877 : (K28Cubic.c1 : ZMod 571877) ≠ 0 := by decide
theorem hpExp571877 : ¬ 571877 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571877 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571903 : Nat.Prime 571903 := by norm_num
theorem hc1571903 : (K28Cubic.c1 : ZMod 571903) ≠ 0 := by decide
theorem hpExp571903 : ¬ 571903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571933 : Nat.Prime 571933 := by norm_num
theorem hc1571933 : (K28Cubic.c1 : ZMod 571933) ≠ 0 := by decide
theorem hpExp571933 : ¬ 571933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571939 : Nat.Prime 571939 := by norm_num
theorem hc1571939 : (K28Cubic.c1 : ZMod 571939) ≠ 0 := by decide
theorem hpExp571939 : ¬ 571939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp571973 : Nat.Prime 571973 := by norm_num
theorem hc1571973 : (K28Cubic.c1 : ZMod 571973) ≠ 0 := by decide
theorem hpExp571973 : ¬ 571973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 571973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572027 : Nat.Prime 572027 := by norm_num
theorem hc1572027 : (K28Cubic.c1 : ZMod 572027) ≠ 0 := by decide
theorem hpExp572027 : ¬ 572027 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572027 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572041 : Nat.Prime 572041 := by norm_num
theorem hc1572041 : (K28Cubic.c1 : ZMod 572041) ≠ 0 := by decide
theorem hpExp572041 : ¬ 572041 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572041 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572051 : Nat.Prime 572051 := by norm_num
theorem hc1572051 : (K28Cubic.c1 : ZMod 572051) ≠ 0 := by decide
theorem hpExp572051 : ¬ 572051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572053 : Nat.Prime 572053 := by norm_num
theorem hc1572053 : (K28Cubic.c1 : ZMod 572053) ≠ 0 := by decide
theorem hpExp572053 : ¬ 572053 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572053 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572059 : Nat.Prime 572059 := by norm_num
theorem hc1572059 : (K28Cubic.c1 : ZMod 572059) ≠ 0 := by decide
theorem hpExp572059 : ¬ 572059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572063 : Nat.Prime 572063 := by norm_num
theorem hc1572063 : (K28Cubic.c1 : ZMod 572063) ≠ 0 := by decide
theorem hpExp572063 : ¬ 572063 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572063 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572069 : Nat.Prime 572069 := by norm_num
theorem hc1572069 : (K28Cubic.c1 : ZMod 572069) ≠ 0 := by decide
theorem hpExp572069 : ¬ 572069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572087 : Nat.Prime 572087 := by norm_num
theorem hc1572087 : (K28Cubic.c1 : ZMod 572087) ≠ 0 := by decide
theorem hpExp572087 : ¬ 572087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572107 : Nat.Prime 572107 := by norm_num
theorem hc1572107 : (K28Cubic.c1 : ZMod 572107) ≠ 0 := by decide
theorem hpExp572107 : ¬ 572107 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572107 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572161 : Nat.Prime 572161 := by norm_num
theorem hc1572161 : (K28Cubic.c1 : ZMod 572161) ≠ 0 := by decide
theorem hpExp572161 : ¬ 572161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572177 : Nat.Prime 572177 := by norm_num
theorem hc1572177 : (K28Cubic.c1 : ZMod 572177) ≠ 0 := by decide
theorem hpExp572177 : ¬ 572177 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572177 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572207 : Nat.Prime 572207 := by norm_num
theorem hc1572207 : (K28Cubic.c1 : ZMod 572207) ≠ 0 := by decide
theorem hpExp572207 : ¬ 572207 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572207 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572239 : Nat.Prime 572239 := by norm_num
theorem hc1572239 : (K28Cubic.c1 : ZMod 572239) ≠ 0 := by decide
theorem hpExp572239 : ¬ 572239 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572239 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572251 : Nat.Prime 572251 := by norm_num
theorem hc1572251 : (K28Cubic.c1 : ZMod 572251) ≠ 0 := by decide
theorem hpExp572251 : ¬ 572251 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572251 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572269 : Nat.Prime 572269 := by norm_num
theorem hc1572269 : (K28Cubic.c1 : ZMod 572269) ≠ 0 := by decide
theorem hpExp572269 : ¬ 572269 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572269 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572281 : Nat.Prime 572281 := by norm_num
theorem hc1572281 : (K28Cubic.c1 : ZMod 572281) ≠ 0 := by decide
theorem hpExp572281 : ¬ 572281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572311 : Nat.Prime 572311 := by norm_num
theorem hc1572311 : (K28Cubic.c1 : ZMod 572311) ≠ 0 := by decide
theorem hpExp572311 : ¬ 572311 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572311 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572323 : Nat.Prime 572323 := by norm_num
theorem hc1572323 : (K28Cubic.c1 : ZMod 572323) ≠ 0 := by decide
theorem hpExp572323 : ¬ 572323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572329 : Nat.Prime 572329 := by norm_num
theorem hc1572329 : (K28Cubic.c1 : ZMod 572329) ≠ 0 := by decide
theorem hpExp572329 : ¬ 572329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572387 : Nat.Prime 572387 := by norm_num
theorem hc1572387 : (K28Cubic.c1 : ZMod 572387) ≠ 0 := by decide
theorem hpExp572387 : ¬ 572387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572399 : Nat.Prime 572399 := by norm_num
theorem hc1572399 : (K28Cubic.c1 : ZMod 572399) ≠ 0 := by decide
theorem hpExp572399 : ¬ 572399 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572399 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572417 : Nat.Prime 572417 := by norm_num
theorem hc1572417 : (K28Cubic.c1 : ZMod 572417) ≠ 0 := by decide
theorem hpExp572417 : ¬ 572417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572419 : Nat.Prime 572419 := by norm_num
theorem hc1572419 : (K28Cubic.c1 : ZMod 572419) ≠ 0 := by decide
theorem hpExp572419 : ¬ 572419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572423 : Nat.Prime 572423 := by norm_num
theorem hc1572423 : (K28Cubic.c1 : ZMod 572423) ≠ 0 := by decide
theorem hpExp572423 : ¬ 572423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572437 : Nat.Prime 572437 := by norm_num
theorem hc1572437 : (K28Cubic.c1 : ZMod 572437) ≠ 0 := by decide
theorem hpExp572437 : ¬ 572437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572497 : Nat.Prime 572497 := by norm_num
theorem hc1572497 : (K28Cubic.c1 : ZMod 572497) ≠ 0 := by decide
theorem hpExp572497 : ¬ 572497 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572497 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572521 : Nat.Prime 572521 := by norm_num
theorem hc1572521 : (K28Cubic.c1 : ZMod 572521) ≠ 0 := by decide
theorem hpExp572521 : ¬ 572521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572549 : Nat.Prime 572549 := by norm_num
theorem hc1572549 : (K28Cubic.c1 : ZMod 572549) ≠ 0 := by decide
theorem hpExp572549 : ¬ 572549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572567 : Nat.Prime 572567 := by norm_num
theorem hc1572567 : (K28Cubic.c1 : ZMod 572567) ≠ 0 := by decide
theorem hpExp572567 : ¬ 572567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572581 : Nat.Prime 572581 := by norm_num
theorem hc1572581 : (K28Cubic.c1 : ZMod 572581) ≠ 0 := by decide
theorem hpExp572581 : ¬ 572581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572587 : Nat.Prime 572587 := by norm_num
theorem hc1572587 : (K28Cubic.c1 : ZMod 572587) ≠ 0 := by decide
theorem hpExp572587 : ¬ 572587 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572587 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572597 : Nat.Prime 572597 := by norm_num
theorem hc1572597 : (K28Cubic.c1 : ZMod 572597) ≠ 0 := by decide
theorem hpExp572597 : ¬ 572597 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572597 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572599 : Nat.Prime 572599 := by norm_num
theorem hc1572599 : (K28Cubic.c1 : ZMod 572599) ≠ 0 := by decide
theorem hpExp572599 : ¬ 572599 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572599 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572609 : Nat.Prime 572609 := by norm_num
theorem hc1572609 : (K28Cubic.c1 : ZMod 572609) ≠ 0 := by decide
theorem hpExp572609 : ¬ 572609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572629 : Nat.Prime 572629 := by norm_num
theorem hc1572629 : (K28Cubic.c1 : ZMod 572629) ≠ 0 := by decide
theorem hpExp572629 : ¬ 572629 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572629 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572633 : Nat.Prime 572633 := by norm_num
theorem hc1572633 : (K28Cubic.c1 : ZMod 572633) ≠ 0 := by decide
theorem hpExp572633 : ¬ 572633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572651 : Nat.Prime 572651 := by norm_num
theorem hc1572651 : (K28Cubic.c1 : ZMod 572651) ≠ 0 := by decide
theorem hpExp572651 : ¬ 572651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572653 : Nat.Prime 572653 := by norm_num
theorem hc1572653 : (K28Cubic.c1 : ZMod 572653) ≠ 0 := by decide
theorem hpExp572653 : ¬ 572653 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572653 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572657 : Nat.Prime 572657 := by norm_num
theorem hc1572657 : (K28Cubic.c1 : ZMod 572657) ≠ 0 := by decide
theorem hpExp572657 : ¬ 572657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572659 : Nat.Prime 572659 := by norm_num
theorem hc1572659 : (K28Cubic.c1 : ZMod 572659) ≠ 0 := by decide
theorem hpExp572659 : ¬ 572659 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572659 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572683 : Nat.Prime 572683 := by norm_num
theorem hc1572683 : (K28Cubic.c1 : ZMod 572683) ≠ 0 := by decide
theorem hpExp572683 : ¬ 572683 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572683 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572699 : Nat.Prime 572699 := by norm_num
theorem hc1572699 : (K28Cubic.c1 : ZMod 572699) ≠ 0 := by decide
theorem hpExp572699 : ¬ 572699 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572699 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572749 : Nat.Prime 572749 := by norm_num
theorem hc1572749 : (K28Cubic.c1 : ZMod 572749) ≠ 0 := by decide
theorem hpExp572749 : ¬ 572749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572791 : Nat.Prime 572791 := by norm_num
theorem hc1572791 : (K28Cubic.c1 : ZMod 572791) ≠ 0 := by decide
theorem hpExp572791 : ¬ 572791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572801 : Nat.Prime 572801 := by norm_num
theorem hc1572801 : (K28Cubic.c1 : ZMod 572801) ≠ 0 := by decide
theorem hpExp572801 : ¬ 572801 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572801 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572807 : Nat.Prime 572807 := by norm_num
theorem hc1572807 : (K28Cubic.c1 : ZMod 572807) ≠ 0 := by decide
theorem hpExp572807 : ¬ 572807 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572807 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572813 : Nat.Prime 572813 := by norm_num
theorem hc1572813 : (K28Cubic.c1 : ZMod 572813) ≠ 0 := by decide
theorem hpExp572813 : ¬ 572813 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572813 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572821 : Nat.Prime 572821 := by norm_num
theorem hc1572821 : (K28Cubic.c1 : ZMod 572821) ≠ 0 := by decide
theorem hpExp572821 : ¬ 572821 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572821 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572827 : Nat.Prime 572827 := by norm_num
theorem hc1572827 : (K28Cubic.c1 : ZMod 572827) ≠ 0 := by decide
theorem hpExp572827 : ¬ 572827 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572827 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572833 : Nat.Prime 572833 := by norm_num
theorem hc1572833 : (K28Cubic.c1 : ZMod 572833) ≠ 0 := by decide
theorem hpExp572833 : ¬ 572833 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572833 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572843 : Nat.Prime 572843 := by norm_num
theorem hc1572843 : (K28Cubic.c1 : ZMod 572843) ≠ 0 := by decide
theorem hpExp572843 : ¬ 572843 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572843 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572867 : Nat.Prime 572867 := by norm_num
theorem hc1572867 : (K28Cubic.c1 : ZMod 572867) ≠ 0 := by decide
theorem hpExp572867 : ¬ 572867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572879 : Nat.Prime 572879 := by norm_num
theorem hc1572879 : (K28Cubic.c1 : ZMod 572879) ≠ 0 := by decide
theorem hpExp572879 : ¬ 572879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572903 : Nat.Prime 572903 := by norm_num
theorem hc1572903 : (K28Cubic.c1 : ZMod 572903) ≠ 0 := by decide
theorem hpExp572903 : ¬ 572903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572927 : Nat.Prime 572927 := by norm_num
theorem hc1572927 : (K28Cubic.c1 : ZMod 572927) ≠ 0 := by decide
theorem hpExp572927 : ¬ 572927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572933 : Nat.Prime 572933 := by norm_num
theorem hc1572933 : (K28Cubic.c1 : ZMod 572933) ≠ 0 := by decide
theorem hpExp572933 : ¬ 572933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572939 : Nat.Prime 572939 := by norm_num
theorem hc1572939 : (K28Cubic.c1 : ZMod 572939) ≠ 0 := by decide
theorem hpExp572939 : ¬ 572939 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572939 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572963 : Nat.Prime 572963 := by norm_num
theorem hc1572963 : (K28Cubic.c1 : ZMod 572963) ≠ 0 := by decide
theorem hpExp572963 : ¬ 572963 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572963 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572969 : Nat.Prime 572969 := by norm_num
theorem hc1572969 : (K28Cubic.c1 : ZMod 572969) ≠ 0 := by decide
theorem hpExp572969 : ¬ 572969 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572969 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp572993 : Nat.Prime 572993 := by norm_num
theorem hc1572993 : (K28Cubic.c1 : ZMod 572993) ≠ 0 := by decide
theorem hpExp572993 : ¬ 572993 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 572993 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573007 : Nat.Prime 573007 := by norm_num
theorem hc1573007 : (K28Cubic.c1 : ZMod 573007) ≠ 0 := by decide
theorem hpExp573007 : ¬ 573007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573031 : Nat.Prime 573031 := by norm_num
theorem hc1573031 : (K28Cubic.c1 : ZMod 573031) ≠ 0 := by decide
theorem hpExp573031 : ¬ 573031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573047 : Nat.Prime 573047 := by norm_num
theorem hc1573047 : (K28Cubic.c1 : ZMod 573047) ≠ 0 := by decide
theorem hpExp573047 : ¬ 573047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573101 : Nat.Prime 573101 := by norm_num
theorem hc1573101 : (K28Cubic.c1 : ZMod 573101) ≠ 0 := by decide
theorem hpExp573101 : ¬ 573101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573109 : Nat.Prime 573109 := by norm_num
theorem hc1573109 : (K28Cubic.c1 : ZMod 573109) ≠ 0 := by decide
theorem hpExp573109 : ¬ 573109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573143 : Nat.Prime 573143 := by norm_num
theorem hc1573143 : (K28Cubic.c1 : ZMod 573143) ≠ 0 := by decide
theorem hpExp573143 : ¬ 573143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573161 : Nat.Prime 573161 := by norm_num
theorem hc1573161 : (K28Cubic.c1 : ZMod 573161) ≠ 0 := by decide
theorem hpExp573161 : ¬ 573161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573163 : Nat.Prime 573163 := by norm_num
theorem hc1573163 : (K28Cubic.c1 : ZMod 573163) ≠ 0 := by decide
theorem hpExp573163 : ¬ 573163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573179 : Nat.Prime 573179 := by norm_num
theorem hc1573179 : (K28Cubic.c1 : ZMod 573179) ≠ 0 := by decide
theorem hpExp573179 : ¬ 573179 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573179 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573197 : Nat.Prime 573197 := by norm_num
theorem hc1573197 : (K28Cubic.c1 : ZMod 573197) ≠ 0 := by decide
theorem hpExp573197 : ¬ 573197 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573197 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573253 : Nat.Prime 573253 := by norm_num
theorem hc1573253 : (K28Cubic.c1 : ZMod 573253) ≠ 0 := by decide
theorem hpExp573253 : ¬ 573253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573277 : Nat.Prime 573277 := by norm_num
theorem hc1573277 : (K28Cubic.c1 : ZMod 573277) ≠ 0 := by decide
theorem hpExp573277 : ¬ 573277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573317 : Nat.Prime 573317 := by norm_num
theorem hc1573317 : (K28Cubic.c1 : ZMod 573317) ≠ 0 := by decide
theorem hpExp573317 : ¬ 573317 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573317 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573343 : Nat.Prime 573343 := by norm_num
theorem hc1573343 : (K28Cubic.c1 : ZMod 573343) ≠ 0 := by decide
theorem hpExp573343 : ¬ 573343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573379 : Nat.Prime 573379 := by norm_num
theorem hc1573379 : (K28Cubic.c1 : ZMod 573379) ≠ 0 := by decide
theorem hpExp573379 : ¬ 573379 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573379 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573383 : Nat.Prime 573383 := by norm_num
theorem hc1573383 : (K28Cubic.c1 : ZMod 573383) ≠ 0 := by decide
theorem hpExp573383 : ¬ 573383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573409 : Nat.Prime 573409 := by norm_num
theorem hc1573409 : (K28Cubic.c1 : ZMod 573409) ≠ 0 := by decide
theorem hpExp573409 : ¬ 573409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573437 : Nat.Prime 573437 := by norm_num
theorem hc1573437 : (K28Cubic.c1 : ZMod 573437) ≠ 0 := by decide
theorem hpExp573437 : ¬ 573437 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573437 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573451 : Nat.Prime 573451 := by norm_num
theorem hc1573451 : (K28Cubic.c1 : ZMod 573451) ≠ 0 := by decide
theorem hpExp573451 : ¬ 573451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573479 : Nat.Prime 573479 := by norm_num
theorem hc1573479 : (K28Cubic.c1 : ZMod 573479) ≠ 0 := by decide
theorem hpExp573479 : ¬ 573479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573481 : Nat.Prime 573481 := by norm_num
theorem hc1573481 : (K28Cubic.c1 : ZMod 573481) ≠ 0 := by decide
theorem hpExp573481 : ¬ 573481 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573481 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573493 : Nat.Prime 573493 := by norm_num
theorem hc1573493 : (K28Cubic.c1 : ZMod 573493) ≠ 0 := by decide
theorem hpExp573493 : ¬ 573493 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573493 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573523 : Nat.Prime 573523 := by norm_num
theorem hc1573523 : (K28Cubic.c1 : ZMod 573523) ≠ 0 := by decide
theorem hpExp573523 : ¬ 573523 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573523 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573527 : Nat.Prime 573527 := by norm_num
theorem hc1573527 : (K28Cubic.c1 : ZMod 573527) ≠ 0 := by decide
theorem hpExp573527 : ¬ 573527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573557 : Nat.Prime 573557 := by norm_num
theorem hc1573557 : (K28Cubic.c1 : ZMod 573557) ≠ 0 := by decide
theorem hpExp573557 : ¬ 573557 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573557 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573637 : Nat.Prime 573637 := by norm_num
theorem hc1573637 : (K28Cubic.c1 : ZMod 573637) ≠ 0 := by decide
theorem hpExp573637 : ¬ 573637 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573637 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573647 : Nat.Prime 573647 := by norm_num
theorem hc1573647 : (K28Cubic.c1 : ZMod 573647) ≠ 0 := by decide
theorem hpExp573647 : ¬ 573647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573673 : Nat.Prime 573673 := by norm_num
theorem hc1573673 : (K28Cubic.c1 : ZMod 573673) ≠ 0 := by decide
theorem hpExp573673 : ¬ 573673 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573673 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573719 : Nat.Prime 573719 := by norm_num
theorem hc1573719 : (K28Cubic.c1 : ZMod 573719) ≠ 0 := by decide
theorem hpExp573719 : ¬ 573719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573737 : Nat.Prime 573737 := by norm_num
theorem hc1573737 : (K28Cubic.c1 : ZMod 573737) ≠ 0 := by decide
theorem hpExp573737 : ¬ 573737 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573737 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573739 : Nat.Prime 573739 := by norm_num
theorem hc1573739 : (K28Cubic.c1 : ZMod 573739) ≠ 0 := by decide
theorem hpExp573739 : ¬ 573739 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573739 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573757 : Nat.Prime 573757 := by norm_num
theorem hc1573757 : (K28Cubic.c1 : ZMod 573757) ≠ 0 := by decide
theorem hpExp573757 : ¬ 573757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573761 : Nat.Prime 573761 := by norm_num
theorem hc1573761 : (K28Cubic.c1 : ZMod 573761) ≠ 0 := by decide
theorem hpExp573761 : ¬ 573761 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573761 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573763 : Nat.Prime 573763 := by norm_num
theorem hc1573763 : (K28Cubic.c1 : ZMod 573763) ≠ 0 := by decide
theorem hpExp573763 : ¬ 573763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573787 : Nat.Prime 573787 := by norm_num
theorem hc1573787 : (K28Cubic.c1 : ZMod 573787) ≠ 0 := by decide
theorem hpExp573787 : ¬ 573787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573791 : Nat.Prime 573791 := by norm_num
theorem hc1573791 : (K28Cubic.c1 : ZMod 573791) ≠ 0 := by decide
theorem hpExp573791 : ¬ 573791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573809 : Nat.Prime 573809 := by norm_num
theorem hc1573809 : (K28Cubic.c1 : ZMod 573809) ≠ 0 := by decide
theorem hpExp573809 : ¬ 573809 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573809 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573817 : Nat.Prime 573817 := by norm_num
theorem hc1573817 : (K28Cubic.c1 : ZMod 573817) ≠ 0 := by decide
theorem hpExp573817 : ¬ 573817 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573817 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573829 : Nat.Prime 573829 := by norm_num
theorem hc1573829 : (K28Cubic.c1 : ZMod 573829) ≠ 0 := by decide
theorem hpExp573829 : ¬ 573829 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573829 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573847 : Nat.Prime 573847 := by norm_num
theorem hc1573847 : (K28Cubic.c1 : ZMod 573847) ≠ 0 := by decide
theorem hpExp573847 : ¬ 573847 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573847 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573851 : Nat.Prime 573851 := by norm_num
theorem hc1573851 : (K28Cubic.c1 : ZMod 573851) ≠ 0 := by decide
theorem hpExp573851 : ¬ 573851 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573851 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573863 : Nat.Prime 573863 := by norm_num
theorem hc1573863 : (K28Cubic.c1 : ZMod 573863) ≠ 0 := by decide
theorem hpExp573863 : ¬ 573863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573871 : Nat.Prime 573871 := by norm_num
theorem hc1573871 : (K28Cubic.c1 : ZMod 573871) ≠ 0 := by decide
theorem hpExp573871 : ¬ 573871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573929 : Nat.Prime 573929 := by norm_num
theorem hc1573929 : (K28Cubic.c1 : ZMod 573929) ≠ 0 := by decide
theorem hpExp573929 : ¬ 573929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573941 : Nat.Prime 573941 := by norm_num
theorem hc1573941 : (K28Cubic.c1 : ZMod 573941) ≠ 0 := by decide
theorem hpExp573941 : ¬ 573941 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573941 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573953 : Nat.Prime 573953 := by norm_num
theorem hc1573953 : (K28Cubic.c1 : ZMod 573953) ≠ 0 := by decide
theorem hpExp573953 : ¬ 573953 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573953 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573967 : Nat.Prime 573967 := by norm_num
theorem hc1573967 : (K28Cubic.c1 : ZMod 573967) ≠ 0 := by decide
theorem hpExp573967 : ¬ 573967 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573967 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573973 : Nat.Prime 573973 := by norm_num
theorem hc1573973 : (K28Cubic.c1 : ZMod 573973) ≠ 0 := by decide
theorem hpExp573973 : ¬ 573973 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573973 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp573977 : Nat.Prime 573977 := by norm_num
theorem hc1573977 : (K28Cubic.c1 : ZMod 573977) ≠ 0 := by decide
theorem hpExp573977 : ¬ 573977 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 573977 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574003 : Nat.Prime 574003 := by norm_num
theorem hc1574003 : (K28Cubic.c1 : ZMod 574003) ≠ 0 := by decide
theorem hpExp574003 : ¬ 574003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574031 : Nat.Prime 574031 := by norm_num
theorem hc1574031 : (K28Cubic.c1 : ZMod 574031) ≠ 0 := by decide
theorem hpExp574031 : ¬ 574031 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574031 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574033 : Nat.Prime 574033 := by norm_num
theorem hc1574033 : (K28Cubic.c1 : ZMod 574033) ≠ 0 := by decide
theorem hpExp574033 : ¬ 574033 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574033 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574081 : Nat.Prime 574081 := by norm_num
theorem hc1574081 : (K28Cubic.c1 : ZMod 574081) ≠ 0 := by decide
theorem hpExp574081 : ¬ 574081 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574081 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574099 : Nat.Prime 574099 := by norm_num
theorem hc1574099 : (K28Cubic.c1 : ZMod 574099) ≠ 0 := by decide
theorem hpExp574099 : ¬ 574099 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574099 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574109 : Nat.Prime 574109 := by norm_num
theorem hc1574109 : (K28Cubic.c1 : ZMod 574109) ≠ 0 := by decide
theorem hpExp574109 : ¬ 574109 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574109 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574157 : Nat.Prime 574157 := by norm_num
theorem hc1574157 : (K28Cubic.c1 : ZMod 574157) ≠ 0 := by decide
theorem hpExp574157 : ¬ 574157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574159 : Nat.Prime 574159 := by norm_num
theorem hc1574159 : (K28Cubic.c1 : ZMod 574159) ≠ 0 := by decide
theorem hpExp574159 : ¬ 574159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574163 : Nat.Prime 574163 := by norm_num
theorem hc1574163 : (K28Cubic.c1 : ZMod 574163) ≠ 0 := by decide
theorem hpExp574163 : ¬ 574163 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574163 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574169 : Nat.Prime 574169 := by norm_num
theorem hc1574169 : (K28Cubic.c1 : ZMod 574169) ≠ 0 := by decide
theorem hpExp574169 : ¬ 574169 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574169 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574183 : Nat.Prime 574183 := by norm_num
theorem hc1574183 : (K28Cubic.c1 : ZMod 574183) ≠ 0 := by decide
theorem hpExp574183 : ¬ 574183 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574183 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574201 : Nat.Prime 574201 := by norm_num
theorem hc1574201 : (K28Cubic.c1 : ZMod 574201) ≠ 0 := by decide
theorem hpExp574201 : ¬ 574201 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574201 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574261 : Nat.Prime 574261 := by norm_num
theorem hc1574261 : (K28Cubic.c1 : ZMod 574261) ≠ 0 := by decide
theorem hpExp574261 : ¬ 574261 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574261 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574279 : Nat.Prime 574279 := by norm_num
theorem hc1574279 : (K28Cubic.c1 : ZMod 574279) ≠ 0 := by decide
theorem hpExp574279 : ¬ 574279 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574279 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574283 : Nat.Prime 574283 := by norm_num
theorem hc1574283 : (K28Cubic.c1 : ZMod 574283) ≠ 0 := by decide
theorem hpExp574283 : ¬ 574283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574289 : Nat.Prime 574289 := by norm_num
theorem hc1574289 : (K28Cubic.c1 : ZMod 574289) ≠ 0 := by decide
theorem hpExp574289 : ¬ 574289 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574289 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574297 : Nat.Prime 574297 := by norm_num
theorem hc1574297 : (K28Cubic.c1 : ZMod 574297) ≠ 0 := by decide
theorem hpExp574297 : ¬ 574297 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574297 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574307 : Nat.Prime 574307 := by norm_num
theorem hc1574307 : (K28Cubic.c1 : ZMod 574307) ≠ 0 := by decide
theorem hpExp574307 : ¬ 574307 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574307 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574309 : Nat.Prime 574309 := by norm_num
theorem hc1574309 : (K28Cubic.c1 : ZMod 574309) ≠ 0 := by decide
theorem hpExp574309 : ¬ 574309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574363 : Nat.Prime 574363 := by norm_num
theorem hc1574363 : (K28Cubic.c1 : ZMod 574363) ≠ 0 := by decide
theorem hpExp574363 : ¬ 574363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574367 : Nat.Prime 574367 := by norm_num
theorem hc1574367 : (K28Cubic.c1 : ZMod 574367) ≠ 0 := by decide
theorem hpExp574367 : ¬ 574367 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574367 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574373 : Nat.Prime 574373 := by norm_num
theorem hc1574373 : (K28Cubic.c1 : ZMod 574373) ≠ 0 := by decide
theorem hpExp574373 : ¬ 574373 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574373 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574423 : Nat.Prime 574423 := by norm_num
theorem hc1574423 : (K28Cubic.c1 : ZMod 574423) ≠ 0 := by decide
theorem hpExp574423 : ¬ 574423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574429 : Nat.Prime 574429 := by norm_num
theorem hc1574429 : (K28Cubic.c1 : ZMod 574429) ≠ 0 := by decide
theorem hpExp574429 : ¬ 574429 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574429 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp574439 : Nat.Prime 574439 := by norm_num
theorem hc1574439 : (K28Cubic.c1 : ZMod 574439) ≠ 0 := by decide
theorem hpExp574439 : ¬ 574439 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 574439 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block46848

/-- Raw-root certificates 46848 through 47103; original columns are stored explicitly. -/
def cert46848 : Fin 256 → RootCert := ![
  { original := ⟨46865, by norm_num⟩, p := 571331, hp := Block46848.hp571331, r := 179213, t := 272834, hrt := by decide, hc1 := Block46848.hc1571331, hpExp := Block46848.hpExp571331, ht := by decide },
  { original := ⟨46866, by norm_num⟩, p := 571331, hp := Block46848.hp571331, r := 199445, t := 30710, hrt := by decide, hc1 := Block46848.hc1571331, hpExp := Block46848.hpExp571331, ht := by decide },
  { original := ⟨46867, by norm_num⟩, p := 571331, hp := Block46848.hp571331, r := 452912, t := 267787, hrt := by decide, hc1 := Block46848.hc1571331, hpExp := Block46848.hpExp571331, ht := by decide },
  { original := ⟨46868, by norm_num⟩, p := 571339, hp := Block46848.hp571339, r := 186316, t := 376101, hrt := by decide, hc1 := Block46848.hc1571339, hpExp := Block46848.hpExp571339, ht := by decide },
  { original := ⟨46869, by norm_num⟩, p := 571369, hp := Block46848.hp571369, r := 362058, t := 296930, hrt := by decide, hc1 := Block46848.hc1571369, hpExp := Block46848.hpExp571369, ht := by decide },
  { original := ⟨46870, by norm_num⟩, p := 571381, hp := Block46848.hp571381, r := 287826, t := 154507, hrt := by decide, hc1 := Block46848.hc1571381, hpExp := Block46848.hpExp571381, ht := by decide },
  { original := ⟨46871, by norm_num⟩, p := 571399, hp := Block46848.hp571399, r := 8942, t := 299410, hrt := by decide, hc1 := Block46848.hc1571399, hpExp := Block46848.hpExp571399, ht := by decide },
  { original := ⟨46872, by norm_num⟩, p := 571399, hp := Block46848.hp571399, r := 14471, t := 251991, hrt := by decide, hc1 := Block46848.hc1571399, hpExp := Block46848.hpExp571399, ht := by decide },
  { original := ⟨46873, by norm_num⟩, p := 571399, hp := Block46848.hp571399, r := 467091, t := 19998, hrt := by decide, hc1 := Block46848.hc1571399, hpExp := Block46848.hpExp571399, ht := by decide },
  { original := ⟨46874, by norm_num⟩, p := 571409, hp := Block46848.hp571409, r := 274093, t := 430066, hrt := by decide, hc1 := Block46848.hc1571409, hpExp := Block46848.hpExp571409, ht := by decide },
  { original := ⟨46875, by norm_num⟩, p := 571471, hp := Block46848.hp571471, r := 172971, t := 553865, hrt := by decide, hc1 := Block46848.hc1571471, hpExp := Block46848.hpExp571471, ht := by decide },
  { original := ⟨46876, by norm_num⟩, p := 571477, hp := Block46848.hp571477, r := 387361, t := 176046, hrt := by decide, hc1 := Block46848.hc1571477, hpExp := Block46848.hpExp571477, ht := by decide },
  { original := ⟨46877, by norm_num⟩, p := 571541, hp := Block46848.hp571541, r := 408019, t := 515987, hrt := by decide, hc1 := Block46848.hc1571541, hpExp := Block46848.hpExp571541, ht := by decide },
  { original := ⟨46878, by norm_num⟩, p := 571583, hp := Block46848.hp571583, r := 158161, t := 22518, hrt := by decide, hc1 := Block46848.hc1571583, hpExp := Block46848.hpExp571583, ht := by decide },
  { original := ⟨46879, by norm_num⟩, p := 571589, hp := Block46848.hp571589, r := 286025, t := 565113, hrt := by decide, hc1 := Block46848.hc1571589, hpExp := Block46848.hpExp571589, ht := by decide },
  { original := ⟨46880, by norm_num⟩, p := 571601, hp := Block46848.hp571601, r := 265465, t := 529657, hrt := by decide, hc1 := Block46848.hc1571601, hpExp := Block46848.hpExp571601, ht := by decide },
  { original := ⟨46881, by norm_num⟩, p := 571657, hp := Block46848.hp571657, r := 203194, t := 409609, hrt := by decide, hc1 := Block46848.hc1571657, hpExp := Block46848.hpExp571657, ht := by decide },
  { original := ⟨46882, by norm_num⟩, p := 571673, hp := Block46848.hp571673, r := 292995, t := 12873, hrt := by decide, hc1 := Block46848.hc1571673, hpExp := Block46848.hpExp571673, ht := by decide },
  { original := ⟨46883, by norm_num⟩, p := 571679, hp := Block46848.hp571679, r := 2867, t := 406906, hrt := by decide, hc1 := Block46848.hc1571679, hpExp := Block46848.hpExp571679, ht := by decide },
  { original := ⟨46884, by norm_num⟩, p := 571699, hp := Block46848.hp571699, r := 131061, t := 380608, hrt := by decide, hc1 := Block46848.hc1571699, hpExp := Block46848.hpExp571699, ht := by decide },
  { original := ⟨46885, by norm_num⟩, p := 571709, hp := Block46848.hp571709, r := 200104, t := 505279, hrt := by decide, hc1 := Block46848.hc1571709, hpExp := Block46848.hpExp571709, ht := by decide },
  { original := ⟨46886, by norm_num⟩, p := 571721, hp := Block46848.hp571721, r := 102691, t := 99854, hrt := by decide, hc1 := Block46848.hc1571721, hpExp := Block46848.hpExp571721, ht := by decide },
  { original := ⟨46887, by norm_num⟩, p := 571741, hp := Block46848.hp571741, r := 251188, t := 109774, hrt := by decide, hc1 := Block46848.hc1571741, hpExp := Block46848.hpExp571741, ht := by decide },
  { original := ⟨46888, by norm_num⟩, p := 571741, hp := Block46848.hp571741, r := 313646, t := 45481, hrt := by decide, hc1 := Block46848.hc1571741, hpExp := Block46848.hpExp571741, ht := by decide },
  { original := ⟨46889, by norm_num⟩, p := 571741, hp := Block46848.hp571741, r := 413038, t := 416486, hrt := by decide, hc1 := Block46848.hc1571741, hpExp := Block46848.hpExp571741, ht := by decide },
  { original := ⟨46890, by norm_num⟩, p := 571783, hp := Block46848.hp571783, r := 88324, t := 535419, hrt := by decide, hc1 := Block46848.hc1571783, hpExp := Block46848.hpExp571783, ht := by decide },
  { original := ⟨46891, by norm_num⟩, p := 571783, hp := Block46848.hp571783, r := 136577, t := 256277, hrt := by decide, hc1 := Block46848.hc1571783, hpExp := Block46848.hpExp571783, ht := by decide },
  { original := ⟨46892, by norm_num⟩, p := 571783, hp := Block46848.hp571783, r := 388742, t := 351870, hrt := by decide, hc1 := Block46848.hc1571783, hpExp := Block46848.hpExp571783, ht := by decide },
  { original := ⟨46893, by norm_num⟩, p := 571789, hp := Block46848.hp571789, r := 213958, t := 99509, hrt := by decide, hc1 := Block46848.hc1571789, hpExp := Block46848.hpExp571789, ht := by decide },
  { original := ⟨46894, by norm_num⟩, p := 571799, hp := Block46848.hp571799, r := 459712, t := 208498, hrt := by decide, hc1 := Block46848.hc1571799, hpExp := Block46848.hpExp571799, ht := by decide },
  { original := ⟨46895, by norm_num⟩, p := 571801, hp := Block46848.hp571801, r := 377583, t := 378790, hrt := by decide, hc1 := Block46848.hc1571801, hpExp := Block46848.hpExp571801, ht := by decide },
  { original := ⟨46896, by norm_num⟩, p := 571811, hp := Block46848.hp571811, r := 464912, t := 333629, hrt := by decide, hc1 := Block46848.hc1571811, hpExp := Block46848.hpExp571811, ht := by decide },
  { original := ⟨46897, by norm_num⟩, p := 571841, hp := Block46848.hp571841, r := 513013, t := 63292, hrt := by decide, hc1 := Block46848.hc1571841, hpExp := Block46848.hpExp571841, ht := by decide },
  { original := ⟨46898, by norm_num⟩, p := 571853, hp := Block46848.hp571853, r := 398348, t := 491992, hrt := by decide, hc1 := Block46848.hc1571853, hpExp := Block46848.hpExp571853, ht := by decide },
  { original := ⟨46899, by norm_num⟩, p := 571861, hp := Block46848.hp571861, r := 217530, t := 209294, hrt := by decide, hc1 := Block46848.hc1571861, hpExp := Block46848.hpExp571861, ht := by decide },
  { original := ⟨46900, by norm_num⟩, p := 571871, hp := Block46848.hp571871, r := 316370, t := 49555, hrt := by decide, hc1 := Block46848.hc1571871, hpExp := Block46848.hpExp571871, ht := by decide },
  { original := ⟨46901, by norm_num⟩, p := 571871, hp := Block46848.hp571871, r := 361958, t := 247113, hrt := by decide, hc1 := Block46848.hc1571871, hpExp := Block46848.hpExp571871, ht := by decide },
  { original := ⟨46902, by norm_num⟩, p := 571871, hp := Block46848.hp571871, r := 496652, t := 275203, hrt := by decide, hc1 := Block46848.hc1571871, hpExp := Block46848.hpExp571871, ht := by decide },
  { original := ⟨46903, by norm_num⟩, p := 571873, hp := Block46848.hp571873, r := 55100, t := 265, hrt := by decide, hc1 := Block46848.hc1571873, hpExp := Block46848.hpExp571873, ht := by decide },
  { original := ⟨46904, by norm_num⟩, p := 571873, hp := Block46848.hp571873, r := 405068, t := 443337, hrt := by decide, hc1 := Block46848.hc1571873, hpExp := Block46848.hpExp571873, ht := by decide },
  { original := ⟨46905, by norm_num⟩, p := 571873, hp := Block46848.hp571873, r := 510541, t := 128271, hrt := by decide, hc1 := Block46848.hc1571873, hpExp := Block46848.hpExp571873, ht := by decide },
  { original := ⟨46906, by norm_num⟩, p := 571877, hp := Block46848.hp571877, r := 192308, t := 503297, hrt := by decide, hc1 := Block46848.hc1571877, hpExp := Block46848.hpExp571877, ht := by decide },
  { original := ⟨46907, by norm_num⟩, p := 571903, hp := Block46848.hp571903, r := 344862, t := 257277, hrt := by decide, hc1 := Block46848.hc1571903, hpExp := Block46848.hpExp571903, ht := by decide },
  { original := ⟨46908, by norm_num⟩, p := 571933, hp := Block46848.hp571933, r := 240110, t := 430351, hrt := by decide, hc1 := Block46848.hc1571933, hpExp := Block46848.hpExp571933, ht := by decide },
  { original := ⟨46909, by norm_num⟩, p := 571933, hp := Block46848.hp571933, r := 254291, t := 275283, hrt := by decide, hc1 := Block46848.hc1571933, hpExp := Block46848.hpExp571933, ht := by decide },
  { original := ⟨46910, by norm_num⟩, p := 571933, hp := Block46848.hp571933, r := 489089, t := 438232, hrt := by decide, hc1 := Block46848.hc1571933, hpExp := Block46848.hpExp571933, ht := by decide },
  { original := ⟨46911, by norm_num⟩, p := 571939, hp := Block46848.hp571939, r := 163679, t := 357258, hrt := by decide, hc1 := Block46848.hc1571939, hpExp := Block46848.hpExp571939, ht := by decide },
  { original := ⟨46912, by norm_num⟩, p := 571973, hp := Block46848.hp571973, r := 229327, t := 145422, hrt := by decide, hc1 := Block46848.hc1571973, hpExp := Block46848.hpExp571973, ht := by decide },
  { original := ⟨46913, by norm_num⟩, p := 571973, hp := Block46848.hp571973, r := 375692, t := 267670, hrt := by decide, hc1 := Block46848.hc1571973, hpExp := Block46848.hpExp571973, ht := by decide },
  { original := ⟨46914, by norm_num⟩, p := 571973, hp := Block46848.hp571973, r := 457208, t := 158881, hrt := by decide, hc1 := Block46848.hc1571973, hpExp := Block46848.hpExp571973, ht := by decide },
  { original := ⟨46915, by norm_num⟩, p := 572027, hp := Block46848.hp572027, r := 524233, t := 502415, hrt := by decide, hc1 := Block46848.hc1572027, hpExp := Block46848.hpExp572027, ht := by decide },
  { original := ⟨46916, by norm_num⟩, p := 572041, hp := Block46848.hp572041, r := 329652, t := 228910, hrt := by decide, hc1 := Block46848.hc1572041, hpExp := Block46848.hpExp572041, ht := by decide },
  { original := ⟨46917, by norm_num⟩, p := 572051, hp := Block46848.hp572051, r := 248780, t := 147808, hrt := by decide, hc1 := Block46848.hc1572051, hpExp := Block46848.hpExp572051, ht := by decide },
  { original := ⟨46918, by norm_num⟩, p := 572053, hp := Block46848.hp572053, r := 237072, t := 336851, hrt := by decide, hc1 := Block46848.hc1572053, hpExp := Block46848.hpExp572053, ht := by decide },
  { original := ⟨46919, by norm_num⟩, p := 572059, hp := Block46848.hp572059, r := 362556, t := 252667, hrt := by decide, hc1 := Block46848.hc1572059, hpExp := Block46848.hpExp572059, ht := by decide },
  { original := ⟨46920, by norm_num⟩, p := 572063, hp := Block46848.hp572063, r := 5487, t := 68298, hrt := by decide, hc1 := Block46848.hc1572063, hpExp := Block46848.hpExp572063, ht := by decide },
  { original := ⟨46921, by norm_num⟩, p := 572063, hp := Block46848.hp572063, r := 43062, t := 273959, hrt := by decide, hc1 := Block46848.hc1572063, hpExp := Block46848.hpExp572063, ht := by decide },
  { original := ⟨46922, by norm_num⟩, p := 572063, hp := Block46848.hp572063, r := 144111, t := 229806, hrt := by decide, hc1 := Block46848.hc1572063, hpExp := Block46848.hpExp572063, ht := by decide },
  { original := ⟨46923, by norm_num⟩, p := 572069, hp := Block46848.hp572069, r := 350574, t := 198268, hrt := by decide, hc1 := Block46848.hc1572069, hpExp := Block46848.hpExp572069, ht := by decide },
  { original := ⟨46924, by norm_num⟩, p := 572087, hp := Block46848.hp572087, r := 165943, t := 310273, hrt := by decide, hc1 := Block46848.hc1572087, hpExp := Block46848.hpExp572087, ht := by decide },
  { original := ⟨46925, by norm_num⟩, p := 572107, hp := Block46848.hp572107, r := 127514, t := 415565, hrt := by decide, hc1 := Block46848.hc1572107, hpExp := Block46848.hpExp572107, ht := by decide },
  { original := ⟨46926, by norm_num⟩, p := 572107, hp := Block46848.hp572107, r := 171798, t := 195802, hrt := by decide, hc1 := Block46848.hc1572107, hpExp := Block46848.hpExp572107, ht := by decide },
  { original := ⟨46927, by norm_num⟩, p := 572107, hp := Block46848.hp572107, r := 445357, t := 532847, hrt := by decide, hc1 := Block46848.hc1572107, hpExp := Block46848.hpExp572107, ht := by decide },
  { original := ⟨46928, by norm_num⟩, p := 572161, hp := Block46848.hp572161, r := 204352, t := 307078, hrt := by decide, hc1 := Block46848.hc1572161, hpExp := Block46848.hpExp572161, ht := by decide },
  { original := ⟨46929, by norm_num⟩, p := 572177, hp := Block46848.hp572177, r := 443031, t := 416855, hrt := by decide, hc1 := Block46848.hc1572177, hpExp := Block46848.hpExp572177, ht := by decide },
  { original := ⟨46930, by norm_num⟩, p := 572207, hp := Block46848.hp572207, r := 84341, t := 367092, hrt := by decide, hc1 := Block46848.hc1572207, hpExp := Block46848.hpExp572207, ht := by decide },
  { original := ⟨46931, by norm_num⟩, p := 572207, hp := Block46848.hp572207, r := 339726, t := 460324, hrt := by decide, hc1 := Block46848.hc1572207, hpExp := Block46848.hpExp572207, ht := by decide },
  { original := ⟨46932, by norm_num⟩, p := 572207, hp := Block46848.hp572207, r := 401207, t := 316998, hrt := by decide, hc1 := Block46848.hc1572207, hpExp := Block46848.hpExp572207, ht := by decide },
  { original := ⟨46933, by norm_num⟩, p := 572239, hp := Block46848.hp572239, r := 19524, t := 336824, hrt := by decide, hc1 := Block46848.hc1572239, hpExp := Block46848.hpExp572239, ht := by decide },
  { original := ⟨46934, by norm_num⟩, p := 572251, hp := Block46848.hp572251, r := 28554, t := 565279, hrt := by decide, hc1 := Block46848.hc1572251, hpExp := Block46848.hpExp572251, ht := by decide },
  { original := ⟨46935, by norm_num⟩, p := 572269, hp := Block46848.hp572269, r := 231352, t := 462849, hrt := by decide, hc1 := Block46848.hc1572269, hpExp := Block46848.hpExp572269, ht := by decide },
  { original := ⟨46936, by norm_num⟩, p := 572281, hp := Block46848.hp572281, r := 287828, t := 144292, hrt := by decide, hc1 := Block46848.hc1572281, hpExp := Block46848.hpExp572281, ht := by decide },
  { original := ⟨46937, by norm_num⟩, p := 572311, hp := Block46848.hp572311, r := 126376, t := 204474, hrt := by decide, hc1 := Block46848.hc1572311, hpExp := Block46848.hpExp572311, ht := by decide },
  { original := ⟨46938, by norm_num⟩, p := 572323, hp := Block46848.hp572323, r := 361934, t := 4329, hrt := by decide, hc1 := Block46848.hc1572323, hpExp := Block46848.hpExp572323, ht := by decide },
  { original := ⟨46939, by norm_num⟩, p := 572329, hp := Block46848.hp572329, r := 3955, t := 229371, hrt := by decide, hc1 := Block46848.hc1572329, hpExp := Block46848.hpExp572329, ht := by decide },
  { original := ⟨46940, by norm_num⟩, p := 572387, hp := Block46848.hp572387, r := 106524, t := 236107, hrt := by decide, hc1 := Block46848.hc1572387, hpExp := Block46848.hpExp572387, ht := by decide },
  { original := ⟨46941, by norm_num⟩, p := 572399, hp := Block46848.hp572399, r := 282728, t := 106048, hrt := by decide, hc1 := Block46848.hc1572399, hpExp := Block46848.hpExp572399, ht := by decide },
  { original := ⟨46942, by norm_num⟩, p := 572399, hp := Block46848.hp572399, r := 347414, t := 378847, hrt := by decide, hc1 := Block46848.hc1572399, hpExp := Block46848.hpExp572399, ht := by decide },
  { original := ⟨46943, by norm_num⟩, p := 572399, hp := Block46848.hp572399, r := 398277, t := 87504, hrt := by decide, hc1 := Block46848.hc1572399, hpExp := Block46848.hpExp572399, ht := by decide },
  { original := ⟨46944, by norm_num⟩, p := 572417, hp := Block46848.hp572417, r := 102496, t := 44139, hrt := by decide, hc1 := Block46848.hc1572417, hpExp := Block46848.hpExp572417, ht := by decide },
  { original := ⟨46945, by norm_num⟩, p := 572419, hp := Block46848.hp572419, r := 435716, t := 77253, hrt := by decide, hc1 := Block46848.hc1572419, hpExp := Block46848.hpExp572419, ht := by decide },
  { original := ⟨46946, by norm_num⟩, p := 572423, hp := Block46848.hp572423, r := 496750, t := 548378, hrt := by decide, hc1 := Block46848.hc1572423, hpExp := Block46848.hpExp572423, ht := by decide },
  { original := ⟨46947, by norm_num⟩, p := 572437, hp := Block46848.hp572437, r := 53384, t := 259525, hrt := by decide, hc1 := Block46848.hc1572437, hpExp := Block46848.hpExp572437, ht := by decide },
  { original := ⟨46948, by norm_num⟩, p := 572437, hp := Block46848.hp572437, r := 480233, t := 224287, hrt := by decide, hc1 := Block46848.hc1572437, hpExp := Block46848.hpExp572437, ht := by decide },
  { original := ⟨46949, by norm_num⟩, p := 572437, hp := Block46848.hp572437, r := 530122, t := 88625, hrt := by decide, hc1 := Block46848.hc1572437, hpExp := Block46848.hpExp572437, ht := by decide },
  { original := ⟨46950, by norm_num⟩, p := 572497, hp := Block46848.hp572497, r := 198793, t := 290668, hrt := by decide, hc1 := Block46848.hc1572497, hpExp := Block46848.hpExp572497, ht := by decide },
  { original := ⟨46951, by norm_num⟩, p := 572497, hp := Block46848.hp572497, r := 211646, t := 463575, hrt := by decide, hc1 := Block46848.hc1572497, hpExp := Block46848.hpExp572497, ht := by decide },
  { original := ⟨46952, by norm_num⟩, p := 572497, hp := Block46848.hp572497, r := 393914, t := 390751, hrt := by decide, hc1 := Block46848.hc1572497, hpExp := Block46848.hpExp572497, ht := by decide },
  { original := ⟨46953, by norm_num⟩, p := 572521, hp := Block46848.hp572521, r := 105672, t := 115927, hrt := by decide, hc1 := Block46848.hc1572521, hpExp := Block46848.hpExp572521, ht := by decide },
  { original := ⟨46954, by norm_num⟩, p := 572549, hp := Block46848.hp572549, r := 166140, t := 136630, hrt := by decide, hc1 := Block46848.hc1572549, hpExp := Block46848.hpExp572549, ht := by decide },
  { original := ⟨46955, by norm_num⟩, p := 572567, hp := Block46848.hp572567, r := 352411, t := 276916, hrt := by decide, hc1 := Block46848.hc1572567, hpExp := Block46848.hpExp572567, ht := by decide },
  { original := ⟨46956, by norm_num⟩, p := 572581, hp := Block46848.hp572581, r := 36121, t := 163918, hrt := by decide, hc1 := Block46848.hc1572581, hpExp := Block46848.hpExp572581, ht := by decide },
  { original := ⟨46957, by norm_num⟩, p := 572587, hp := Block46848.hp572587, r := 91185, t := 76091, hrt := by decide, hc1 := Block46848.hc1572587, hpExp := Block46848.hpExp572587, ht := by decide },
  { original := ⟨46958, by norm_num⟩, p := 572587, hp := Block46848.hp572587, r := 224542, t := 352496, hrt := by decide, hc1 := Block46848.hc1572587, hpExp := Block46848.hpExp572587, ht := by decide },
  { original := ⟨46959, by norm_num⟩, p := 572587, hp := Block46848.hp572587, r := 245779, t := 144000, hrt := by decide, hc1 := Block46848.hc1572587, hpExp := Block46848.hpExp572587, ht := by decide },
  { original := ⟨46960, by norm_num⟩, p := 572597, hp := Block46848.hp572597, r := 112252, t := 355879, hrt := by decide, hc1 := Block46848.hc1572597, hpExp := Block46848.hpExp572597, ht := by decide },
  { original := ⟨46961, by norm_num⟩, p := 572597, hp := Block46848.hp572597, r := 144982, t := 563285, hrt := by decide, hc1 := Block46848.hc1572597, hpExp := Block46848.hpExp572597, ht := by decide },
  { original := ⟨46962, by norm_num⟩, p := 572597, hp := Block46848.hp572597, r := 291485, t := 226030, hrt := by decide, hc1 := Block46848.hc1572597, hpExp := Block46848.hpExp572597, ht := by decide },
  { original := ⟨46963, by norm_num⟩, p := 572599, hp := Block46848.hp572599, r := 230381, t := 507775, hrt := by decide, hc1 := Block46848.hc1572599, hpExp := Block46848.hpExp572599, ht := by decide },
  { original := ⟨46964, by norm_num⟩, p := 572609, hp := Block46848.hp572609, r := 161759, t := 226570, hrt := by decide, hc1 := Block46848.hc1572609, hpExp := Block46848.hpExp572609, ht := by decide },
  { original := ⟨46965, by norm_num⟩, p := 572609, hp := Block46848.hp572609, r := 209699, t := 40179, hrt := by decide, hc1 := Block46848.hc1572609, hpExp := Block46848.hpExp572609, ht := by decide },
  { original := ⟨46966, by norm_num⟩, p := 572609, hp := Block46848.hp572609, r := 391679, t := 305860, hrt := by decide, hc1 := Block46848.hc1572609, hpExp := Block46848.hpExp572609, ht := by decide },
  { original := ⟨46967, by norm_num⟩, p := 572629, hp := Block46848.hp572629, r := 87613, t := 16929, hrt := by decide, hc1 := Block46848.hc1572629, hpExp := Block46848.hpExp572629, ht := by decide },
  { original := ⟨46968, by norm_num⟩, p := 572633, hp := Block46848.hp572633, r := 160756, t := 127666, hrt := by decide, hc1 := Block46848.hc1572633, hpExp := Block46848.hpExp572633, ht := by decide },
  { original := ⟨46969, by norm_num⟩, p := 572651, hp := Block46848.hp572651, r := 371887, t := 327730, hrt := by decide, hc1 := Block46848.hc1572651, hpExp := Block46848.hpExp572651, ht := by decide },
  { original := ⟨46970, by norm_num⟩, p := 572653, hp := Block46848.hp572653, r := 49692, t := 359640, hrt := by decide, hc1 := Block46848.hc1572653, hpExp := Block46848.hpExp572653, ht := by decide },
  { original := ⟨46971, by norm_num⟩, p := 572653, hp := Block46848.hp572653, r := 248394, t := 140844, hrt := by decide, hc1 := Block46848.hc1572653, hpExp := Block46848.hpExp572653, ht := by decide },
  { original := ⟨46972, by norm_num⟩, p := 572653, hp := Block46848.hp572653, r := 531541, t := 72169, hrt := by decide, hc1 := Block46848.hc1572653, hpExp := Block46848.hpExp572653, ht := by decide },
  { original := ⟨46973, by norm_num⟩, p := 572657, hp := Block46848.hp572657, r := 2776, t := 553127, hrt := by decide, hc1 := Block46848.hc1572657, hpExp := Block46848.hpExp572657, ht := by decide },
  { original := ⟨46974, by norm_num⟩, p := 572657, hp := Block46848.hp572657, r := 22080, t := 294491, hrt := by decide, hc1 := Block46848.hc1572657, hpExp := Block46848.hpExp572657, ht := by decide },
  { original := ⟨46975, by norm_num⟩, p := 572657, hp := Block46848.hp572657, r := 334708, t := 297696, hrt := by decide, hc1 := Block46848.hc1572657, hpExp := Block46848.hpExp572657, ht := by decide },
  { original := ⟨46976, by norm_num⟩, p := 572659, hp := Block46848.hp572659, r := 543725, t := 157470, hrt := by decide, hc1 := Block46848.hc1572659, hpExp := Block46848.hpExp572659, ht := by decide },
  { original := ⟨46977, by norm_num⟩, p := 572683, hp := Block46848.hp572683, r := 68718, t := 199664, hrt := by decide, hc1 := Block46848.hc1572683, hpExp := Block46848.hpExp572683, ht := by decide },
  { original := ⟨46978, by norm_num⟩, p := 572683, hp := Block46848.hp572683, r := 238020, t := 27709, hrt := by decide, hc1 := Block46848.hc1572683, hpExp := Block46848.hpExp572683, ht := by decide },
  { original := ⟨46979, by norm_num⟩, p := 572683, hp := Block46848.hp572683, r := 283686, t := 345310, hrt := by decide, hc1 := Block46848.hc1572683, hpExp := Block46848.hpExp572683, ht := by decide },
  { original := ⟨46980, by norm_num⟩, p := 572699, hp := Block46848.hp572699, r := 36264, t := 488646, hrt := by decide, hc1 := Block46848.hc1572699, hpExp := Block46848.hpExp572699, ht := by decide },
  { original := ⟨46981, by norm_num⟩, p := 572699, hp := Block46848.hp572699, r := 329275, t := 373503, hrt := by decide, hc1 := Block46848.hc1572699, hpExp := Block46848.hpExp572699, ht := by decide },
  { original := ⟨46982, by norm_num⟩, p := 572699, hp := Block46848.hp572699, r := 410939, t := 283249, hrt := by decide, hc1 := Block46848.hc1572699, hpExp := Block46848.hpExp572699, ht := by decide },
  { original := ⟨46983, by norm_num⟩, p := 572749, hp := Block46848.hp572749, r := 122031, t := 327690, hrt := by decide, hc1 := Block46848.hc1572749, hpExp := Block46848.hpExp572749, ht := by decide },
  { original := ⟨46984, by norm_num⟩, p := 572791, hp := Block46848.hp572791, r := 207202, t := 159749, hrt := by decide, hc1 := Block46848.hc1572791, hpExp := Block46848.hpExp572791, ht := by decide },
  { original := ⟨46985, by norm_num⟩, p := 572801, hp := Block46848.hp572801, r := 166202, t := 449751, hrt := by decide, hc1 := Block46848.hc1572801, hpExp := Block46848.hpExp572801, ht := by decide },
  { original := ⟨46986, by norm_num⟩, p := 572807, hp := Block46848.hp572807, r := 187080, t := 538050, hrt := by decide, hc1 := Block46848.hc1572807, hpExp := Block46848.hpExp572807, ht := by decide },
  { original := ⟨46987, by norm_num⟩, p := 572807, hp := Block46848.hp572807, r := 254761, t := 289306, hrt := by decide, hc1 := Block46848.hc1572807, hpExp := Block46848.hpExp572807, ht := by decide },
  { original := ⟨46988, by norm_num⟩, p := 572807, hp := Block46848.hp572807, r := 273209, t := 318258, hrt := by decide, hc1 := Block46848.hc1572807, hpExp := Block46848.hpExp572807, ht := by decide },
  { original := ⟨46989, by norm_num⟩, p := 572813, hp := Block46848.hp572813, r := 21607, t := 560709, hrt := by decide, hc1 := Block46848.hc1572813, hpExp := Block46848.hpExp572813, ht := by decide },
  { original := ⟨46990, by norm_num⟩, p := 572813, hp := Block46848.hp572813, r := 58795, t := 422087, hrt := by decide, hc1 := Block46848.hc1572813, hpExp := Block46848.hpExp572813, ht := by decide },
  { original := ⟨46991, by norm_num⟩, p := 572813, hp := Block46848.hp572813, r := 156552, t := 162830, hrt := by decide, hc1 := Block46848.hc1572813, hpExp := Block46848.hpExp572813, ht := by decide },
  { original := ⟨46992, by norm_num⟩, p := 572821, hp := Block46848.hp572821, r := 108042, t := 250055, hrt := by decide, hc1 := Block46848.hc1572821, hpExp := Block46848.hpExp572821, ht := by decide },
  { original := ⟨46993, by norm_num⟩, p := 572821, hp := Block46848.hp572821, r := 119708, t := 5114, hrt := by decide, hc1 := Block46848.hc1572821, hpExp := Block46848.hpExp572821, ht := by decide },
  { original := ⟨46994, by norm_num⟩, p := 572821, hp := Block46848.hp572821, r := 178788, t := 317652, hrt := by decide, hc1 := Block46848.hc1572821, hpExp := Block46848.hpExp572821, ht := by decide },
  { original := ⟨46995, by norm_num⟩, p := 572827, hp := Block46848.hp572827, r := 376708, t := 321378, hrt := by decide, hc1 := Block46848.hc1572827, hpExp := Block46848.hpExp572827, ht := by decide },
  { original := ⟨46996, by norm_num⟩, p := 572833, hp := Block46848.hp572833, r := 307376, t := 337752, hrt := by decide, hc1 := Block46848.hc1572833, hpExp := Block46848.hpExp572833, ht := by decide },
  { original := ⟨46997, by norm_num⟩, p := 572843, hp := Block46848.hp572843, r := 347436, t := 19146, hrt := by decide, hc1 := Block46848.hc1572843, hpExp := Block46848.hpExp572843, ht := by decide },
  { original := ⟨46998, by norm_num⟩, p := 572867, hp := Block46848.hp572867, r := 426203, t := 279724, hrt := by decide, hc1 := Block46848.hc1572867, hpExp := Block46848.hpExp572867, ht := by decide },
  { original := ⟨46999, by norm_num⟩, p := 572879, hp := Block46848.hp572879, r := 488058, t := 34173, hrt := by decide, hc1 := Block46848.hc1572879, hpExp := Block46848.hpExp572879, ht := by decide },
  { original := ⟨47000, by norm_num⟩, p := 572903, hp := Block46848.hp572903, r := 297823, t := 495830, hrt := by decide, hc1 := Block46848.hc1572903, hpExp := Block46848.hpExp572903, ht := by decide },
  { original := ⟨47001, by norm_num⟩, p := 572927, hp := Block46848.hp572927, r := 163858, t := 128486, hrt := by decide, hc1 := Block46848.hc1572927, hpExp := Block46848.hpExp572927, ht := by decide },
  { original := ⟨47002, by norm_num⟩, p := 572927, hp := Block46848.hp572927, r := 344171, t := 320838, hrt := by decide, hc1 := Block46848.hc1572927, hpExp := Block46848.hpExp572927, ht := by decide },
  { original := ⟨47003, by norm_num⟩, p := 572927, hp := Block46848.hp572927, r := 549412, t := 123603, hrt := by decide, hc1 := Block46848.hc1572927, hpExp := Block46848.hpExp572927, ht := by decide },
  { original := ⟨47004, by norm_num⟩, p := 572933, hp := Block46848.hp572933, r := 303332, t := 309071, hrt := by decide, hc1 := Block46848.hc1572933, hpExp := Block46848.hpExp572933, ht := by decide },
  { original := ⟨47005, by norm_num⟩, p := 572939, hp := Block46848.hp572939, r := 317667, t := 545513, hrt := by decide, hc1 := Block46848.hc1572939, hpExp := Block46848.hpExp572939, ht := by decide },
  { original := ⟨47006, by norm_num⟩, p := 572963, hp := Block46848.hp572963, r := 561143, t := 367363, hrt := by decide, hc1 := Block46848.hc1572963, hpExp := Block46848.hpExp572963, ht := by decide },
  { original := ⟨47007, by norm_num⟩, p := 572969, hp := Block46848.hp572969, r := 94450, t := 499080, hrt := by decide, hc1 := Block46848.hc1572969, hpExp := Block46848.hpExp572969, ht := by decide },
  { original := ⟨47008, by norm_num⟩, p := 572993, hp := Block46848.hp572993, r := 529889, t := 162597, hrt := by decide, hc1 := Block46848.hc1572993, hpExp := Block46848.hpExp572993, ht := by decide },
  { original := ⟨47009, by norm_num⟩, p := 573007, hp := Block46848.hp573007, r := 40652, t := 556433, hrt := by decide, hc1 := Block46848.hc1573007, hpExp := Block46848.hpExp573007, ht := by decide },
  { original := ⟨47010, by norm_num⟩, p := 573007, hp := Block46848.hp573007, r := 121442, t := 55285, hrt := by decide, hc1 := Block46848.hc1573007, hpExp := Block46848.hpExp573007, ht := by decide },
  { original := ⟨47011, by norm_num⟩, p := 573007, hp := Block46848.hp573007, r := 208313, t := 534296, hrt := by decide, hc1 := Block46848.hc1573007, hpExp := Block46848.hpExp573007, ht := by decide },
  { original := ⟨47012, by norm_num⟩, p := 573031, hp := Block46848.hp573031, r := 307713, t := 251858, hrt := by decide, hc1 := Block46848.hc1573031, hpExp := Block46848.hpExp573031, ht := by decide },
  { original := ⟨47013, by norm_num⟩, p := 573047, hp := Block46848.hp573047, r := 375136, t := 96594, hrt := by decide, hc1 := Block46848.hc1573047, hpExp := Block46848.hpExp573047, ht := by decide },
  { original := ⟨47014, by norm_num⟩, p := 573101, hp := Block46848.hp573101, r := 39943, t := 417669, hrt := by decide, hc1 := Block46848.hc1573101, hpExp := Block46848.hpExp573101, ht := by decide },
  { original := ⟨47015, by norm_num⟩, p := 573109, hp := Block46848.hp573109, r := 316590, t := 214979, hrt := by decide, hc1 := Block46848.hc1573109, hpExp := Block46848.hpExp573109, ht := by decide },
  { original := ⟨47016, by norm_num⟩, p := 573143, hp := Block46848.hp573143, r := 37062, t := 475667, hrt := by decide, hc1 := Block46848.hc1573143, hpExp := Block46848.hpExp573143, ht := by decide },
  { original := ⟨47017, by norm_num⟩, p := 573161, hp := Block46848.hp573161, r := 67913, t := 405375, hrt := by decide, hc1 := Block46848.hc1573161, hpExp := Block46848.hpExp573161, ht := by decide },
  { original := ⟨47018, by norm_num⟩, p := 573163, hp := Block46848.hp573163, r := 436724, t := 454937, hrt := by decide, hc1 := Block46848.hc1573163, hpExp := Block46848.hpExp573163, ht := by decide },
  { original := ⟨47019, by norm_num⟩, p := 573179, hp := Block46848.hp573179, r := 168354, t := 130218, hrt := by decide, hc1 := Block46848.hc1573179, hpExp := Block46848.hpExp573179, ht := by decide },
  { original := ⟨47020, by norm_num⟩, p := 573179, hp := Block46848.hp573179, r := 232536, t := 494898, hrt := by decide, hc1 := Block46848.hc1573179, hpExp := Block46848.hpExp573179, ht := by decide },
  { original := ⟨47021, by norm_num⟩, p := 573179, hp := Block46848.hp573179, r := 483381, t := 521242, hrt := by decide, hc1 := Block46848.hc1573179, hpExp := Block46848.hpExp573179, ht := by decide },
  { original := ⟨47022, by norm_num⟩, p := 573197, hp := Block46848.hp573197, r := 183462, t := 245399, hrt := by decide, hc1 := Block46848.hc1573197, hpExp := Block46848.hpExp573197, ht := by decide },
  { original := ⟨47023, by norm_num⟩, p := 573197, hp := Block46848.hp573197, r := 205013, t := 160355, hrt := by decide, hc1 := Block46848.hc1573197, hpExp := Block46848.hpExp573197, ht := by decide },
  { original := ⟨47024, by norm_num⟩, p := 573197, hp := Block46848.hp573197, r := 476888, t := 167443, hrt := by decide, hc1 := Block46848.hc1573197, hpExp := Block46848.hpExp573197, ht := by decide },
  { original := ⟨47025, by norm_num⟩, p := 573253, hp := Block46848.hp573253, r := 335508, t := 42915, hrt := by decide, hc1 := Block46848.hc1573253, hpExp := Block46848.hpExp573253, ht := by decide },
  { original := ⟨47026, by norm_num⟩, p := 573277, hp := Block46848.hp573277, r := 207299, t := 219690, hrt := by decide, hc1 := Block46848.hc1573277, hpExp := Block46848.hpExp573277, ht := by decide },
  { original := ⟨47027, by norm_num⟩, p := 573277, hp := Block46848.hp573277, r := 242700, t := 428663, hrt := by decide, hc1 := Block46848.hc1573277, hpExp := Block46848.hpExp573277, ht := by decide },
  { original := ⟨47028, by norm_num⟩, p := 573277, hp := Block46848.hp573277, r := 253583, t := 498201, hrt := by decide, hc1 := Block46848.hc1573277, hpExp := Block46848.hpExp573277, ht := by decide },
  { original := ⟨47029, by norm_num⟩, p := 573317, hp := Block46848.hp573317, r := 224558, t := 100805, hrt := by decide, hc1 := Block46848.hc1573317, hpExp := Block46848.hpExp573317, ht := by decide },
  { original := ⟨47030, by norm_num⟩, p := 573343, hp := Block46848.hp573343, r := 218730, t := 338341, hrt := by decide, hc1 := Block46848.hc1573343, hpExp := Block46848.hpExp573343, ht := by decide },
  { original := ⟨47031, by norm_num⟩, p := 573379, hp := Block46848.hp573379, r := 162233, t := 218586, hrt := by decide, hc1 := Block46848.hc1573379, hpExp := Block46848.hpExp573379, ht := by decide },
  { original := ⟨47032, by norm_num⟩, p := 573379, hp := Block46848.hp573379, r := 446502, t := 114779, hrt := by decide, hc1 := Block46848.hc1573379, hpExp := Block46848.hpExp573379, ht := by decide },
  { original := ⟨47033, by norm_num⟩, p := 573379, hp := Block46848.hp573379, r := 479285, t := 240014, hrt := by decide, hc1 := Block46848.hc1573379, hpExp := Block46848.hpExp573379, ht := by decide },
  { original := ⟨47034, by norm_num⟩, p := 573383, hp := Block46848.hp573383, r := 242698, t := 21199, hrt := by decide, hc1 := Block46848.hc1573383, hpExp := Block46848.hpExp573383, ht := by decide },
  { original := ⟨47035, by norm_num⟩, p := 573383, hp := Block46848.hp573383, r := 381504, t := 381100, hrt := by decide, hc1 := Block46848.hc1573383, hpExp := Block46848.hpExp573383, ht := by decide },
  { original := ⟨47036, by norm_num⟩, p := 573383, hp := Block46848.hp573383, r := 450507, t := 171084, hrt := by decide, hc1 := Block46848.hc1573383, hpExp := Block46848.hpExp573383, ht := by decide },
  { original := ⟨47037, by norm_num⟩, p := 573409, hp := Block46848.hp573409, r := 244168, t := 299211, hrt := by decide, hc1 := Block46848.hc1573409, hpExp := Block46848.hpExp573409, ht := by decide },
  { original := ⟨47038, by norm_num⟩, p := 573437, hp := Block46848.hp573437, r := 386505, t := 111244, hrt := by decide, hc1 := Block46848.hc1573437, hpExp := Block46848.hpExp573437, ht := by decide },
  { original := ⟨47039, by norm_num⟩, p := 573451, hp := Block46848.hp573451, r := 379122, t := 45777, hrt := by decide, hc1 := Block46848.hc1573451, hpExp := Block46848.hpExp573451, ht := by decide },
  { original := ⟨47040, by norm_num⟩, p := 573479, hp := Block46848.hp573479, r := 497340, t := 226076, hrt := by decide, hc1 := Block46848.hc1573479, hpExp := Block46848.hpExp573479, ht := by decide },
  { original := ⟨47041, by norm_num⟩, p := 573481, hp := Block46848.hp573481, r := 179538, t := 42993, hrt := by decide, hc1 := Block46848.hc1573481, hpExp := Block46848.hpExp573481, ht := by decide },
  { original := ⟨47042, by norm_num⟩, p := 573493, hp := Block46848.hp573493, r := 536323, t := 443749, hrt := by decide, hc1 := Block46848.hc1573493, hpExp := Block46848.hpExp573493, ht := by decide },
  { original := ⟨47043, by norm_num⟩, p := 573523, hp := Block46848.hp573523, r := 74154, t := 554312, hrt := by decide, hc1 := Block46848.hc1573523, hpExp := Block46848.hpExp573523, ht := by decide },
  { original := ⟨47044, by norm_num⟩, p := 573527, hp := Block46848.hp573527, r := 392469, t := 247655, hrt := by decide, hc1 := Block46848.hc1573527, hpExp := Block46848.hpExp573527, ht := by decide },
  { original := ⟨47045, by norm_num⟩, p := 573557, hp := Block46848.hp573557, r := 104896, t := 133691, hrt := by decide, hc1 := Block46848.hc1573557, hpExp := Block46848.hpExp573557, ht := by decide },
  { original := ⟨47046, by norm_num⟩, p := 573637, hp := Block46848.hp573637, r := 237548, t := 287494, hrt := by decide, hc1 := Block46848.hc1573637, hpExp := Block46848.hpExp573637, ht := by decide },
  { original := ⟨47047, by norm_num⟩, p := 573647, hp := Block46848.hp573647, r := 170859, t := 35213, hrt := by decide, hc1 := Block46848.hc1573647, hpExp := Block46848.hpExp573647, ht := by decide },
  { original := ⟨47048, by norm_num⟩, p := 573673, hp := Block46848.hp573673, r := 123067, t := 498619, hrt := by decide, hc1 := Block46848.hc1573673, hpExp := Block46848.hpExp573673, ht := by decide },
  { original := ⟨47049, by norm_num⟩, p := 573673, hp := Block46848.hp573673, r := 340196, t := 539501, hrt := by decide, hc1 := Block46848.hc1573673, hpExp := Block46848.hpExp573673, ht := by decide },
  { original := ⟨47050, by norm_num⟩, p := 573673, hp := Block46848.hp573673, r := 540138, t := 109226, hrt := by decide, hc1 := Block46848.hc1573673, hpExp := Block46848.hpExp573673, ht := by decide },
  { original := ⟨47051, by norm_num⟩, p := 573719, hp := Block46848.hp573719, r := 544251, t := 160981, hrt := by decide, hc1 := Block46848.hc1573719, hpExp := Block46848.hpExp573719, ht := by decide },
  { original := ⟨47052, by norm_num⟩, p := 573737, hp := Block46848.hp573737, r := 407205, t := 70348, hrt := by decide, hc1 := Block46848.hc1573737, hpExp := Block46848.hpExp573737, ht := by decide },
  { original := ⟨47053, by norm_num⟩, p := 573739, hp := Block46848.hp573739, r := 508039, t := 147585, hrt := by decide, hc1 := Block46848.hc1573739, hpExp := Block46848.hpExp573739, ht := by decide },
  { original := ⟨47054, by norm_num⟩, p := 573757, hp := Block46848.hp573757, r := 379226, t := 117037, hrt := by decide, hc1 := Block46848.hc1573757, hpExp := Block46848.hpExp573757, ht := by decide },
  { original := ⟨47055, by norm_num⟩, p := 573761, hp := Block46848.hp573761, r := 343890, t := 343280, hrt := by decide, hc1 := Block46848.hc1573761, hpExp := Block46848.hpExp573761, ht := by decide },
  { original := ⟨47056, by norm_num⟩, p := 573763, hp := Block46848.hp573763, r := 324333, t := 496774, hrt := by decide, hc1 := Block46848.hc1573763, hpExp := Block46848.hpExp573763, ht := by decide },
  { original := ⟨47057, by norm_num⟩, p := 573787, hp := Block46848.hp573787, r := 20718, t := 296861, hrt := by decide, hc1 := Block46848.hc1573787, hpExp := Block46848.hpExp573787, ht := by decide },
  { original := ⟨47058, by norm_num⟩, p := 573787, hp := Block46848.hp573787, r := 156322, t := 548051, hrt := by decide, hc1 := Block46848.hc1573787, hpExp := Block46848.hpExp573787, ht := by decide },
  { original := ⟨47059, by norm_num⟩, p := 573787, hp := Block46848.hp573787, r := 235940, t := 302662, hrt := by decide, hc1 := Block46848.hc1573787, hpExp := Block46848.hpExp573787, ht := by decide },
  { original := ⟨47060, by norm_num⟩, p := 573791, hp := Block46848.hp573791, r := 343913, t := 305693, hrt := by decide, hc1 := Block46848.hc1573791, hpExp := Block46848.hpExp573791, ht := by decide },
  { original := ⟨47061, by norm_num⟩, p := 573809, hp := Block46848.hp573809, r := 179865, t := 494586, hrt := by decide, hc1 := Block46848.hc1573809, hpExp := Block46848.hpExp573809, ht := by decide },
  { original := ⟨47062, by norm_num⟩, p := 573817, hp := Block46848.hp573817, r := 425284, t := 156008, hrt := by decide, hc1 := Block46848.hc1573817, hpExp := Block46848.hpExp573817, ht := by decide },
  { original := ⟨47063, by norm_num⟩, p := 573829, hp := Block46848.hp573829, r := 422388, t := 568523, hrt := by decide, hc1 := Block46848.hc1573829, hpExp := Block46848.hpExp573829, ht := by decide },
  { original := ⟨47064, by norm_num⟩, p := 573847, hp := Block46848.hp573847, r := 297411, t := 73278, hrt := by decide, hc1 := Block46848.hc1573847, hpExp := Block46848.hpExp573847, ht := by decide },
  { original := ⟨47065, by norm_num⟩, p := 573851, hp := Block46848.hp573851, r := 478017, t := 523426, hrt := by decide, hc1 := Block46848.hc1573851, hpExp := Block46848.hpExp573851, ht := by decide },
  { original := ⟨47066, by norm_num⟩, p := 573863, hp := Block46848.hp573863, r := 526289, t := 166033, hrt := by decide, hc1 := Block46848.hc1573863, hpExp := Block46848.hpExp573863, ht := by decide },
  { original := ⟨47067, by norm_num⟩, p := 573871, hp := Block46848.hp573871, r := 421588, t := 26750, hrt := by decide, hc1 := Block46848.hc1573871, hpExp := Block46848.hpExp573871, ht := by decide },
  { original := ⟨47068, by norm_num⟩, p := 573929, hp := Block46848.hp573929, r := 202208, t := 477483, hrt := by decide, hc1 := Block46848.hc1573929, hpExp := Block46848.hpExp573929, ht := by decide },
  { original := ⟨47069, by norm_num⟩, p := 573929, hp := Block46848.hp573929, r := 333635, t := 542835, hrt := by decide, hc1 := Block46848.hc1573929, hpExp := Block46848.hpExp573929, ht := by decide },
  { original := ⟨47070, by norm_num⟩, p := 573929, hp := Block46848.hp573929, r := 381554, t := 127540, hrt := by decide, hc1 := Block46848.hc1573929, hpExp := Block46848.hpExp573929, ht := by decide },
  { original := ⟨47071, by norm_num⟩, p := 573941, hp := Block46848.hp573941, r := 572014, t := 98143, hrt := by decide, hc1 := Block46848.hc1573941, hpExp := Block46848.hpExp573941, ht := by decide },
  { original := ⟨47072, by norm_num⟩, p := 573953, hp := Block46848.hp573953, r := 498994, t := 402919, hrt := by decide, hc1 := Block46848.hc1573953, hpExp := Block46848.hpExp573953, ht := by decide },
  { original := ⟨47073, by norm_num⟩, p := 573967, hp := Block46848.hp573967, r := 2978, t := 189475, hrt := by decide, hc1 := Block46848.hc1573967, hpExp := Block46848.hpExp573967, ht := by decide },
  { original := ⟨47074, by norm_num⟩, p := 573973, hp := Block46848.hp573973, r := 192925, t := 404514, hrt := by decide, hc1 := Block46848.hc1573973, hpExp := Block46848.hpExp573973, ht := by decide },
  { original := ⟨47075, by norm_num⟩, p := 573973, hp := Block46848.hp573973, r := 324914, t := 134161, hrt := by decide, hc1 := Block46848.hc1573973, hpExp := Block46848.hpExp573973, ht := by decide },
  { original := ⟨47076, by norm_num⟩, p := 573973, hp := Block46848.hp573973, r := 412261, t := 35298, hrt := by decide, hc1 := Block46848.hc1573973, hpExp := Block46848.hpExp573973, ht := by decide },
  { original := ⟨47077, by norm_num⟩, p := 573977, hp := Block46848.hp573977, r := 90339, t := 342850, hrt := by decide, hc1 := Block46848.hc1573977, hpExp := Block46848.hpExp573977, ht := by decide },
  { original := ⟨47078, by norm_num⟩, p := 573977, hp := Block46848.hp573977, r := 138739, t := 234130, hrt := by decide, hc1 := Block46848.hc1573977, hpExp := Block46848.hpExp573977, ht := by decide },
  { original := ⟨47079, by norm_num⟩, p := 573977, hp := Block46848.hp573977, r := 186866, t := 570974, hrt := by decide, hc1 := Block46848.hc1573977, hpExp := Block46848.hpExp573977, ht := by decide },
  { original := ⟨47080, by norm_num⟩, p := 574003, hp := Block46848.hp574003, r := 65917, t := 11675, hrt := by decide, hc1 := Block46848.hc1574003, hpExp := Block46848.hpExp574003, ht := by decide },
  { original := ⟨47081, by norm_num⟩, p := 574003, hp := Block46848.hp574003, r := 73200, t := 321479, hrt := by decide, hc1 := Block46848.hc1574003, hpExp := Block46848.hpExp574003, ht := by decide },
  { original := ⟨47082, by norm_num⟩, p := 574003, hp := Block46848.hp574003, r := 457764, t := 240849, hrt := by decide, hc1 := Block46848.hc1574003, hpExp := Block46848.hpExp574003, ht := by decide },
  { original := ⟨47083, by norm_num⟩, p := 574031, hp := Block46848.hp574031, r := 53552, t := 94677, hrt := by decide, hc1 := Block46848.hc1574031, hpExp := Block46848.hpExp574031, ht := by decide },
  { original := ⟨47084, by norm_num⟩, p := 574031, hp := Block46848.hp574031, r := 143718, t := 38477, hrt := by decide, hc1 := Block46848.hc1574031, hpExp := Block46848.hpExp574031, ht := by decide },
  { original := ⟨47085, by norm_num⟩, p := 574031, hp := Block46848.hp574031, r := 454154, t := 440877, hrt := by decide, hc1 := Block46848.hc1574031, hpExp := Block46848.hpExp574031, ht := by decide },
  { original := ⟨47086, by norm_num⟩, p := 574033, hp := Block46848.hp574033, r := 92204, t := 194026, hrt := by decide, hc1 := Block46848.hc1574033, hpExp := Block46848.hpExp574033, ht := by decide },
  { original := ⟨47087, by norm_num⟩, p := 574081, hp := Block46848.hp574081, r := 419894, t := 354599, hrt := by decide, hc1 := Block46848.hc1574081, hpExp := Block46848.hpExp574081, ht := by decide },
  { original := ⟨47088, by norm_num⟩, p := 574099, hp := Block46848.hp574099, r := 86925, t := 110089, hrt := by decide, hc1 := Block46848.hc1574099, hpExp := Block46848.hpExp574099, ht := by decide },
  { original := ⟨47089, by norm_num⟩, p := 574099, hp := Block46848.hp574099, r := 90429, t := 521659, hrt := by decide, hc1 := Block46848.hc1574099, hpExp := Block46848.hpExp574099, ht := by decide },
  { original := ⟨47090, by norm_num⟩, p := 574099, hp := Block46848.hp574099, r := 293125, t := 516450, hrt := by decide, hc1 := Block46848.hc1574099, hpExp := Block46848.hpExp574099, ht := by decide },
  { original := ⟨47091, by norm_num⟩, p := 574109, hp := Block46848.hp574109, r := 537673, t := 461258, hrt := by decide, hc1 := Block46848.hc1574109, hpExp := Block46848.hpExp574109, ht := by decide },
  { original := ⟨47092, by norm_num⟩, p := 574157, hp := Block46848.hp574157, r := 87777, t := 460035, hrt := by decide, hc1 := Block46848.hc1574157, hpExp := Block46848.hpExp574157, ht := by decide },
  { original := ⟨47093, by norm_num⟩, p := 574159, hp := Block46848.hp574159, r := 171395, t := 374172, hrt := by decide, hc1 := Block46848.hc1574159, hpExp := Block46848.hpExp574159, ht := by decide },
  { original := ⟨47094, by norm_num⟩, p := 574159, hp := Block46848.hp574159, r := 203536, t := 539721, hrt := by decide, hc1 := Block46848.hc1574159, hpExp := Block46848.hpExp574159, ht := by decide },
  { original := ⟨47095, by norm_num⟩, p := 574159, hp := Block46848.hp574159, r := 229245, t := 234425, hrt := by decide, hc1 := Block46848.hc1574159, hpExp := Block46848.hpExp574159, ht := by decide },
  { original := ⟨47096, by norm_num⟩, p := 574163, hp := Block46848.hp574163, r := 22378, t := 60709, hrt := by decide, hc1 := Block46848.hc1574163, hpExp := Block46848.hpExp574163, ht := by decide },
  { original := ⟨47097, by norm_num⟩, p := 574169, hp := Block46848.hp574169, r := 139696, t := 196978, hrt := by decide, hc1 := Block46848.hc1574169, hpExp := Block46848.hpExp574169, ht := by decide },
  { original := ⟨47098, by norm_num⟩, p := 574183, hp := Block46848.hp574183, r := 436796, t := 51548, hrt := by decide, hc1 := Block46848.hc1574183, hpExp := Block46848.hpExp574183, ht := by decide },
  { original := ⟨47099, by norm_num⟩, p := 574201, hp := Block46848.hp574201, r := 275272, t := 173271, hrt := by decide, hc1 := Block46848.hc1574201, hpExp := Block46848.hpExp574201, ht := by decide },
  { original := ⟨47100, by norm_num⟩, p := 574261, hp := Block46848.hp574261, r := 270393, t := 58353, hrt := by decide, hc1 := Block46848.hc1574261, hpExp := Block46848.hpExp574261, ht := by decide },
  { original := ⟨47101, by norm_num⟩, p := 574261, hp := Block46848.hp574261, r := 311569, t := 252398, hrt := by decide, hc1 := Block46848.hc1574261, hpExp := Block46848.hpExp574261, ht := by decide },
  { original := ⟨47102, by norm_num⟩, p := 574261, hp := Block46848.hp574261, r := 546428, t := 263510, hrt := by decide, hc1 := Block46848.hc1574261, hpExp := Block46848.hpExp574261, ht := by decide },
  { original := ⟨47103, by norm_num⟩, p := 574279, hp := Block46848.hp574279, r := 178316, t := 69327, hrt := by decide, hc1 := Block46848.hc1574279, hpExp := Block46848.hpExp574279, ht := by decide },
  { original := ⟨47104, by norm_num⟩, p := 574279, hp := Block46848.hp574279, r := 507703, t := 319101, hrt := by decide, hc1 := Block46848.hc1574279, hpExp := Block46848.hpExp574279, ht := by decide },
  { original := ⟨47105, by norm_num⟩, p := 574279, hp := Block46848.hp574279, r := 571957, t := 185851, hrt := by decide, hc1 := Block46848.hc1574279, hpExp := Block46848.hpExp574279, ht := by decide },
  { original := ⟨47106, by norm_num⟩, p := 574283, hp := Block46848.hp574283, r := 432897, t := 201259, hrt := by decide, hc1 := Block46848.hc1574283, hpExp := Block46848.hpExp574283, ht := by decide },
  { original := ⟨47107, by norm_num⟩, p := 574289, hp := Block46848.hp574289, r := 203439, t := 395223, hrt := by decide, hc1 := Block46848.hc1574289, hpExp := Block46848.hpExp574289, ht := by decide },
  { original := ⟨47108, by norm_num⟩, p := 574289, hp := Block46848.hp574289, r := 390503, t := 334594, hrt := by decide, hc1 := Block46848.hc1574289, hpExp := Block46848.hpExp574289, ht := by decide },
  { original := ⟨47109, by norm_num⟩, p := 574289, hp := Block46848.hp574289, r := 561790, t := 418761, hrt := by decide, hc1 := Block46848.hc1574289, hpExp := Block46848.hpExp574289, ht := by decide },
  { original := ⟨47110, by norm_num⟩, p := 574297, hp := Block46848.hp574297, r := 236157, t := 102022, hrt := by decide, hc1 := Block46848.hc1574297, hpExp := Block46848.hpExp574297, ht := by decide },
  { original := ⟨47111, by norm_num⟩, p := 574297, hp := Block46848.hp574297, r := 349162, t := 37938, hrt := by decide, hc1 := Block46848.hc1574297, hpExp := Block46848.hpExp574297, ht := by decide },
  { original := ⟨47112, by norm_num⟩, p := 574297, hp := Block46848.hp574297, r := 370770, t := 434337, hrt := by decide, hc1 := Block46848.hc1574297, hpExp := Block46848.hpExp574297, ht := by decide },
  { original := ⟨47113, by norm_num⟩, p := 574307, hp := Block46848.hp574307, r := 151293, t := 479584, hrt := by decide, hc1 := Block46848.hc1574307, hpExp := Block46848.hpExp574307, ht := by decide },
  { original := ⟨47114, by norm_num⟩, p := 574309, hp := Block46848.hp574309, r := 34745, t := 151595, hrt := by decide, hc1 := Block46848.hc1574309, hpExp := Block46848.hpExp574309, ht := by decide },
  { original := ⟨47115, by norm_num⟩, p := 574363, hp := Block46848.hp574363, r := 477404, t := 163764, hrt := by decide, hc1 := Block46848.hc1574363, hpExp := Block46848.hpExp574363, ht := by decide },
  { original := ⟨47116, by norm_num⟩, p := 574367, hp := Block46848.hp574367, r := 259850, t := 75648, hrt := by decide, hc1 := Block46848.hc1574367, hpExp := Block46848.hpExp574367, ht := by decide },
  { original := ⟨47117, by norm_num⟩, p := 574373, hp := Block46848.hp574373, r := 87018, t := 558584, hrt := by decide, hc1 := Block46848.hc1574373, hpExp := Block46848.hpExp574373, ht := by decide },
  { original := ⟨47118, by norm_num⟩, p := 574423, hp := Block46848.hp574423, r := 93811, t := 519020, hrt := by decide, hc1 := Block46848.hc1574423, hpExp := Block46848.hpExp574423, ht := by decide },
  { original := ⟨47119, by norm_num⟩, p := 574429, hp := Block46848.hp574429, r := 59755, t := 307750, hrt := by decide, hc1 := Block46848.hc1574429, hpExp := Block46848.hpExp574429, ht := by decide },
  { original := ⟨47120, by norm_num⟩, p := 574439, hp := Block46848.hp574439, r := 75741, t := 232348, hrt := by decide, hc1 := Block46848.hc1574439, hpExp := Block46848.hpExp574439, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime46848 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert46848 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert46848_original : CertSeq 46848 cert46848 := by intro i; fin_cases i <;> rfl

theorem cert46848_rawRoot (i : Fin 256) : rawEval (cert46848 i).p (cert46848 i).r = 0 := by
  exact cert_rawRoot (cert46848 i)

@[simp] theorem prime46848_absNorm (i : Fin 256) :
    (prime46848 i).asIdeal.absNorm = (cert46848 i).p := by
  simp [prime46848]

@[simp] theorem prime46848_inertiaDeg (i : Fin 256) :
    (prime46848 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime46848]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert46848_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert46848_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime46848_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime46848_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
