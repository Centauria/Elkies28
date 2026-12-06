import K28CompactRoot

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

open Polynomial NumberField IsDedekindDomain
open scoped BigOperators

namespace Elkies28.K28CompactRoot.RawRoot
noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28RawSegment

namespace Block70656
theorem hp893363 : Nat.Prime 893363 := by norm_num
theorem hc1893363 : (K28Cubic.c1 : ZMod 893363) ≠ 0 := by decide
theorem hpExp893363 : ¬ 893363 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893363 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893383 : Nat.Prime 893383 := by norm_num
theorem hc1893383 : (K28Cubic.c1 : ZMod 893383) ≠ 0 := by decide
theorem hpExp893383 : ¬ 893383 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893383 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893449 : Nat.Prime 893449 := by norm_num
theorem hc1893449 : (K28Cubic.c1 : ZMod 893449) ≠ 0 := by decide
theorem hpExp893449 : ¬ 893449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893479 : Nat.Prime 893479 := by norm_num
theorem hc1893479 : (K28Cubic.c1 : ZMod 893479) ≠ 0 := by decide
theorem hpExp893479 : ¬ 893479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893489 : Nat.Prime 893489 := by norm_num
theorem hc1893489 : (K28Cubic.c1 : ZMod 893489) ≠ 0 := by decide
theorem hpExp893489 : ¬ 893489 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893489 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893509 : Nat.Prime 893509 := by norm_num
theorem hc1893509 : (K28Cubic.c1 : ZMod 893509) ≠ 0 := by decide
theorem hpExp893509 : ¬ 893509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893521 : Nat.Prime 893521 := by norm_num
theorem hc1893521 : (K28Cubic.c1 : ZMod 893521) ≠ 0 := by decide
theorem hpExp893521 : ¬ 893521 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893521 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893549 : Nat.Prime 893549 := by norm_num
theorem hc1893549 : (K28Cubic.c1 : ZMod 893549) ≠ 0 := by decide
theorem hpExp893549 : ¬ 893549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893567 : Nat.Prime 893567 := by norm_num
theorem hc1893567 : (K28Cubic.c1 : ZMod 893567) ≠ 0 := by decide
theorem hpExp893567 : ¬ 893567 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893567 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893603 : Nat.Prime 893603 := by norm_num
theorem hc1893603 : (K28Cubic.c1 : ZMod 893603) ≠ 0 := by decide
theorem hpExp893603 : ¬ 893603 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893603 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893609 : Nat.Prime 893609 := by norm_num
theorem hc1893609 : (K28Cubic.c1 : ZMod 893609) ≠ 0 := by decide
theorem hpExp893609 : ¬ 893609 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893609 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893657 : Nat.Prime 893657 := by norm_num
theorem hc1893657 : (K28Cubic.c1 : ZMod 893657) ≠ 0 := by decide
theorem hpExp893657 : ¬ 893657 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893657 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893671 : Nat.Prime 893671 := by norm_num
theorem hc1893671 : (K28Cubic.c1 : ZMod 893671) ≠ 0 := by decide
theorem hpExp893671 : ¬ 893671 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893671 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893681 : Nat.Prime 893681 := by norm_num
theorem hc1893681 : (K28Cubic.c1 : ZMod 893681) ≠ 0 := by decide
theorem hpExp893681 : ¬ 893681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893701 : Nat.Prime 893701 := by norm_num
theorem hc1893701 : (K28Cubic.c1 : ZMod 893701) ≠ 0 := by decide
theorem hpExp893701 : ¬ 893701 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893701 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893719 : Nat.Prime 893719 := by norm_num
theorem hc1893719 : (K28Cubic.c1 : ZMod 893719) ≠ 0 := by decide
theorem hpExp893719 : ¬ 893719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893797 : Nat.Prime 893797 := by norm_num
theorem hc1893797 : (K28Cubic.c1 : ZMod 893797) ≠ 0 := by decide
theorem hpExp893797 : ¬ 893797 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893797 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893839 : Nat.Prime 893839 := by norm_num
theorem hc1893839 : (K28Cubic.c1 : ZMod 893839) ≠ 0 := by decide
theorem hpExp893839 : ¬ 893839 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893839 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893857 : Nat.Prime 893857 := by norm_num
theorem hc1893857 : (K28Cubic.c1 : ZMod 893857) ≠ 0 := by decide
theorem hpExp893857 : ¬ 893857 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893857 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893863 : Nat.Prime 893863 := by norm_num
theorem hc1893863 : (K28Cubic.c1 : ZMod 893863) ≠ 0 := by decide
theorem hpExp893863 : ¬ 893863 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893863 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893903 : Nat.Prime 893903 := by norm_num
theorem hc1893903 : (K28Cubic.c1 : ZMod 893903) ≠ 0 := by decide
theorem hpExp893903 : ¬ 893903 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893903 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893917 : Nat.Prime 893917 := by norm_num
theorem hc1893917 : (K28Cubic.c1 : ZMod 893917) ≠ 0 := by decide
theorem hpExp893917 : ¬ 893917 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893917 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893929 : Nat.Prime 893929 := by norm_num
theorem hc1893929 : (K28Cubic.c1 : ZMod 893929) ≠ 0 := by decide
theorem hpExp893929 : ¬ 893929 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893929 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893933 : Nat.Prime 893933 := by norm_num
theorem hc1893933 : (K28Cubic.c1 : ZMod 893933) ≠ 0 := by decide
theorem hpExp893933 : ¬ 893933 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893933 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp893999 : Nat.Prime 893999 := by norm_num
theorem hc1893999 : (K28Cubic.c1 : ZMod 893999) ≠ 0 := by decide
theorem hpExp893999 : ¬ 893999 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 893999 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894037 : Nat.Prime 894037 := by norm_num
theorem hc1894037 : (K28Cubic.c1 : ZMod 894037) ≠ 0 := by decide
theorem hpExp894037 : ¬ 894037 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894037 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894059 : Nat.Prime 894059 := by norm_num
theorem hc1894059 : (K28Cubic.c1 : ZMod 894059) ≠ 0 := by decide
theorem hpExp894059 : ¬ 894059 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894059 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894073 : Nat.Prime 894073 := by norm_num
theorem hc1894073 : (K28Cubic.c1 : ZMod 894073) ≠ 0 := by decide
theorem hpExp894073 : ¬ 894073 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894073 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894097 : Nat.Prime 894097 := by norm_num
theorem hc1894097 : (K28Cubic.c1 : ZMod 894097) ≠ 0 := by decide
theorem hpExp894097 : ¬ 894097 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894097 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894119 : Nat.Prime 894119 := by norm_num
theorem hc1894119 : (K28Cubic.c1 : ZMod 894119) ≠ 0 := by decide
theorem hpExp894119 : ¬ 894119 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894119 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894137 : Nat.Prime 894137 := by norm_num
theorem hc1894137 : (K28Cubic.c1 : ZMod 894137) ≠ 0 := by decide
theorem hpExp894137 : ¬ 894137 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894137 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894139 : Nat.Prime 894139 := by norm_num
theorem hc1894139 : (K28Cubic.c1 : ZMod 894139) ≠ 0 := by decide
theorem hpExp894139 : ¬ 894139 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894139 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894151 : Nat.Prime 894151 := by norm_num
theorem hc1894151 : (K28Cubic.c1 : ZMod 894151) ≠ 0 := by decide
theorem hpExp894151 : ¬ 894151 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894151 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894161 : Nat.Prime 894161 := by norm_num
theorem hc1894161 : (K28Cubic.c1 : ZMod 894161) ≠ 0 := by decide
theorem hpExp894161 : ¬ 894161 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894161 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894167 : Nat.Prime 894167 := by norm_num
theorem hc1894167 : (K28Cubic.c1 : ZMod 894167) ≠ 0 := by decide
theorem hpExp894167 : ¬ 894167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894181 : Nat.Prime 894181 := by norm_num
theorem hc1894181 : (K28Cubic.c1 : ZMod 894181) ≠ 0 := by decide
theorem hpExp894181 : ¬ 894181 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894181 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894193 : Nat.Prime 894193 := by norm_num
theorem hc1894193 : (K28Cubic.c1 : ZMod 894193) ≠ 0 := by decide
theorem hpExp894193 : ¬ 894193 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894193 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894203 : Nat.Prime 894203 := by norm_num
theorem hc1894203 : (K28Cubic.c1 : ZMod 894203) ≠ 0 := by decide
theorem hpExp894203 : ¬ 894203 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894203 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894209 : Nat.Prime 894209 := by norm_num
theorem hc1894209 : (K28Cubic.c1 : ZMod 894209) ≠ 0 := by decide
theorem hpExp894209 : ¬ 894209 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894209 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894211 : Nat.Prime 894211 := by norm_num
theorem hc1894211 : (K28Cubic.c1 : ZMod 894211) ≠ 0 := by decide
theorem hpExp894211 : ¬ 894211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894221 : Nat.Prime 894221 := by norm_num
theorem hc1894221 : (K28Cubic.c1 : ZMod 894221) ≠ 0 := by decide
theorem hpExp894221 : ¬ 894221 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894221 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894227 : Nat.Prime 894227 := by norm_num
theorem hc1894227 : (K28Cubic.c1 : ZMod 894227) ≠ 0 := by decide
theorem hpExp894227 : ¬ 894227 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894227 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894277 : Nat.Prime 894277 := by norm_num
theorem hc1894277 : (K28Cubic.c1 : ZMod 894277) ≠ 0 := by decide
theorem hpExp894277 : ¬ 894277 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894277 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894287 : Nat.Prime 894287 := by norm_num
theorem hc1894287 : (K28Cubic.c1 : ZMod 894287) ≠ 0 := by decide
theorem hpExp894287 : ¬ 894287 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894287 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894301 : Nat.Prime 894301 := by norm_num
theorem hc1894301 : (K28Cubic.c1 : ZMod 894301) ≠ 0 := by decide
theorem hpExp894301 : ¬ 894301 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894301 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894329 : Nat.Prime 894329 := by norm_num
theorem hc1894329 : (K28Cubic.c1 : ZMod 894329) ≠ 0 := by decide
theorem hpExp894329 : ¬ 894329 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894329 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894343 : Nat.Prime 894343 := by norm_num
theorem hc1894343 : (K28Cubic.c1 : ZMod 894343) ≠ 0 := by decide
theorem hpExp894343 : ¬ 894343 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894343 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894371 : Nat.Prime 894371 := by norm_num
theorem hc1894371 : (K28Cubic.c1 : ZMod 894371) ≠ 0 := by decide
theorem hpExp894371 : ¬ 894371 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894371 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894407 : Nat.Prime 894407 := by norm_num
theorem hc1894407 : (K28Cubic.c1 : ZMod 894407) ≠ 0 := by decide
theorem hpExp894407 : ¬ 894407 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894407 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894409 : Nat.Prime 894409 := by norm_num
theorem hc1894409 : (K28Cubic.c1 : ZMod 894409) ≠ 0 := by decide
theorem hpExp894409 : ¬ 894409 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894409 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894419 : Nat.Prime 894419 := by norm_num
theorem hc1894419 : (K28Cubic.c1 : ZMod 894419) ≠ 0 := by decide
theorem hpExp894419 : ¬ 894419 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894419 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894427 : Nat.Prime 894427 := by norm_num
theorem hc1894427 : (K28Cubic.c1 : ZMod 894427) ≠ 0 := by decide
theorem hpExp894427 : ¬ 894427 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894427 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894449 : Nat.Prime 894449 := by norm_num
theorem hc1894449 : (K28Cubic.c1 : ZMod 894449) ≠ 0 := by decide
theorem hpExp894449 : ¬ 894449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894451 : Nat.Prime 894451 := by norm_num
theorem hc1894451 : (K28Cubic.c1 : ZMod 894451) ≠ 0 := by decide
theorem hpExp894451 : ¬ 894451 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894451 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894503 : Nat.Prime 894503 := by norm_num
theorem hc1894503 : (K28Cubic.c1 : ZMod 894503) ≠ 0 := by decide
theorem hpExp894503 : ¬ 894503 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894503 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894511 : Nat.Prime 894511 := by norm_num
theorem hc1894511 : (K28Cubic.c1 : ZMod 894511) ≠ 0 := by decide
theorem hpExp894511 : ¬ 894511 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894511 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894527 : Nat.Prime 894527 := by norm_num
theorem hc1894527 : (K28Cubic.c1 : ZMod 894527) ≠ 0 := by decide
theorem hpExp894527 : ¬ 894527 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894527 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894541 : Nat.Prime 894541 := by norm_num
theorem hc1894541 : (K28Cubic.c1 : ZMod 894541) ≠ 0 := by decide
theorem hpExp894541 : ¬ 894541 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894541 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894547 : Nat.Prime 894547 := by norm_num
theorem hc1894547 : (K28Cubic.c1 : ZMod 894547) ≠ 0 := by decide
theorem hpExp894547 : ¬ 894547 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894547 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894559 : Nat.Prime 894559 := by norm_num
theorem hc1894559 : (K28Cubic.c1 : ZMod 894559) ≠ 0 := by decide
theorem hpExp894559 : ¬ 894559 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894559 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894581 : Nat.Prime 894581 := by norm_num
theorem hc1894581 : (K28Cubic.c1 : ZMod 894581) ≠ 0 := by decide
theorem hpExp894581 : ¬ 894581 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894581 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894589 : Nat.Prime 894589 := by norm_num
theorem hc1894589 : (K28Cubic.c1 : ZMod 894589) ≠ 0 := by decide
theorem hpExp894589 : ¬ 894589 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894589 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894611 : Nat.Prime 894611 := by norm_num
theorem hc1894611 : (K28Cubic.c1 : ZMod 894611) ≠ 0 := by decide
theorem hpExp894611 : ¬ 894611 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894611 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894613 : Nat.Prime 894613 := by norm_num
theorem hc1894613 : (K28Cubic.c1 : ZMod 894613) ≠ 0 := by decide
theorem hpExp894613 : ¬ 894613 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894613 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894643 : Nat.Prime 894643 := by norm_num
theorem hc1894643 : (K28Cubic.c1 : ZMod 894643) ≠ 0 := by decide
theorem hpExp894643 : ¬ 894643 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894643 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894667 : Nat.Prime 894667 := by norm_num
theorem hc1894667 : (K28Cubic.c1 : ZMod 894667) ≠ 0 := by decide
theorem hpExp894667 : ¬ 894667 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894667 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894721 : Nat.Prime 894721 := by norm_num
theorem hc1894721 : (K28Cubic.c1 : ZMod 894721) ≠ 0 := by decide
theorem hpExp894721 : ¬ 894721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894749 : Nat.Prime 894749 := by norm_num
theorem hc1894749 : (K28Cubic.c1 : ZMod 894749) ≠ 0 := by decide
theorem hpExp894749 : ¬ 894749 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894749 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894763 : Nat.Prime 894763 := by norm_num
theorem hc1894763 : (K28Cubic.c1 : ZMod 894763) ≠ 0 := by decide
theorem hpExp894763 : ¬ 894763 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894763 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894779 : Nat.Prime 894779 := by norm_num
theorem hc1894779 : (K28Cubic.c1 : ZMod 894779) ≠ 0 := by decide
theorem hpExp894779 : ¬ 894779 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894779 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894791 : Nat.Prime 894791 := by norm_num
theorem hc1894791 : (K28Cubic.c1 : ZMod 894791) ≠ 0 := by decide
theorem hpExp894791 : ¬ 894791 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894791 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894869 : Nat.Prime 894869 := by norm_num
theorem hc1894869 : (K28Cubic.c1 : ZMod 894869) ≠ 0 := by decide
theorem hpExp894869 : ¬ 894869 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894869 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894871 : Nat.Prime 894871 := by norm_num
theorem hc1894871 : (K28Cubic.c1 : ZMod 894871) ≠ 0 := by decide
theorem hpExp894871 : ¬ 894871 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894871 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894923 : Nat.Prime 894923 := by norm_num
theorem hc1894923 : (K28Cubic.c1 : ZMod 894923) ≠ 0 := by decide
theorem hpExp894923 : ¬ 894923 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894923 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp894997 : Nat.Prime 894997 := by norm_num
theorem hc1894997 : (K28Cubic.c1 : ZMod 894997) ≠ 0 := by decide
theorem hpExp894997 : ¬ 894997 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 894997 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895003 : Nat.Prime 895003 := by norm_num
theorem hc1895003 : (K28Cubic.c1 : ZMod 895003) ≠ 0 := by decide
theorem hpExp895003 : ¬ 895003 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895003 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895007 : Nat.Prime 895007 := by norm_num
theorem hc1895007 : (K28Cubic.c1 : ZMod 895007) ≠ 0 := by decide
theorem hpExp895007 : ¬ 895007 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895007 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895009 : Nat.Prime 895009 := by norm_num
theorem hc1895009 : (K28Cubic.c1 : ZMod 895009) ≠ 0 := by decide
theorem hpExp895009 : ¬ 895009 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895009 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895049 : Nat.Prime 895049 := by norm_num
theorem hc1895049 : (K28Cubic.c1 : ZMod 895049) ≠ 0 := by decide
theorem hpExp895049 : ¬ 895049 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895049 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895051 : Nat.Prime 895051 := by norm_num
theorem hc1895051 : (K28Cubic.c1 : ZMod 895051) ≠ 0 := by decide
theorem hpExp895051 : ¬ 895051 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895051 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895087 : Nat.Prime 895087 := by norm_num
theorem hc1895087 : (K28Cubic.c1 : ZMod 895087) ≠ 0 := by decide
theorem hpExp895087 : ¬ 895087 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895087 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895127 : Nat.Prime 895127 := by norm_num
theorem hc1895127 : (K28Cubic.c1 : ZMod 895127) ≠ 0 := by decide
theorem hpExp895127 : ¬ 895127 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895127 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895157 : Nat.Prime 895157 := by norm_num
theorem hc1895157 : (K28Cubic.c1 : ZMod 895157) ≠ 0 := by decide
theorem hpExp895157 : ¬ 895157 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895157 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895159 : Nat.Prime 895159 := by norm_num
theorem hc1895159 : (K28Cubic.c1 : ZMod 895159) ≠ 0 := by decide
theorem hpExp895159 : ¬ 895159 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895159 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895211 : Nat.Prime 895211 := by norm_num
theorem hc1895211 : (K28Cubic.c1 : ZMod 895211) ≠ 0 := by decide
theorem hpExp895211 : ¬ 895211 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895211 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895243 : Nat.Prime 895243 := by norm_num
theorem hc1895243 : (K28Cubic.c1 : ZMod 895243) ≠ 0 := by decide
theorem hpExp895243 : ¬ 895243 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895243 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895253 : Nat.Prime 895253 := by norm_num
theorem hc1895253 : (K28Cubic.c1 : ZMod 895253) ≠ 0 := by decide
theorem hpExp895253 : ¬ 895253 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895253 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895283 : Nat.Prime 895283 := by norm_num
theorem hc1895283 : (K28Cubic.c1 : ZMod 895283) ≠ 0 := by decide
theorem hpExp895283 : ¬ 895283 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895283 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895309 : Nat.Prime 895309 := by norm_num
theorem hc1895309 : (K28Cubic.c1 : ZMod 895309) ≠ 0 := by decide
theorem hpExp895309 : ¬ 895309 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895309 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895313 : Nat.Prime 895313 := by norm_num
theorem hc1895313 : (K28Cubic.c1 : ZMod 895313) ≠ 0 := by decide
theorem hpExp895313 : ¬ 895313 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895313 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895333 : Nat.Prime 895333 := by norm_num
theorem hc1895333 : (K28Cubic.c1 : ZMod 895333) ≠ 0 := by decide
theorem hpExp895333 : ¬ 895333 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895333 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895351 : Nat.Prime 895351 := by norm_num
theorem hc1895351 : (K28Cubic.c1 : ZMod 895351) ≠ 0 := by decide
theorem hpExp895351 : ¬ 895351 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895351 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895357 : Nat.Prime 895357 := by norm_num
theorem hc1895357 : (K28Cubic.c1 : ZMod 895357) ≠ 0 := by decide
theorem hpExp895357 : ¬ 895357 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895357 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895387 : Nat.Prime 895387 := by norm_num
theorem hc1895387 : (K28Cubic.c1 : ZMod 895387) ≠ 0 := by decide
theorem hpExp895387 : ¬ 895387 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895387 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895393 : Nat.Prime 895393 := by norm_num
theorem hc1895393 : (K28Cubic.c1 : ZMod 895393) ≠ 0 := by decide
theorem hpExp895393 : ¬ 895393 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895393 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895421 : Nat.Prime 895421 := by norm_num
theorem hc1895421 : (K28Cubic.c1 : ZMod 895421) ≠ 0 := by decide
theorem hpExp895421 : ¬ 895421 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895421 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895423 : Nat.Prime 895423 := by norm_num
theorem hc1895423 : (K28Cubic.c1 : ZMod 895423) ≠ 0 := by decide
theorem hpExp895423 : ¬ 895423 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895423 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895457 : Nat.Prime 895457 := by norm_num
theorem hc1895457 : (K28Cubic.c1 : ZMod 895457) ≠ 0 := by decide
theorem hpExp895457 : ¬ 895457 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895457 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895463 : Nat.Prime 895463 := by norm_num
theorem hc1895463 : (K28Cubic.c1 : ZMod 895463) ≠ 0 := by decide
theorem hpExp895463 : ¬ 895463 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895463 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895469 : Nat.Prime 895469 := by norm_num
theorem hc1895469 : (K28Cubic.c1 : ZMod 895469) ≠ 0 := by decide
theorem hpExp895469 : ¬ 895469 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895469 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895507 : Nat.Prime 895507 := by norm_num
theorem hc1895507 : (K28Cubic.c1 : ZMod 895507) ≠ 0 := by decide
theorem hpExp895507 : ¬ 895507 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895507 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895529 : Nat.Prime 895529 := by norm_num
theorem hc1895529 : (K28Cubic.c1 : ZMod 895529) ≠ 0 := by decide
theorem hpExp895529 : ¬ 895529 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895529 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895553 : Nat.Prime 895553 := by norm_num
theorem hc1895553 : (K28Cubic.c1 : ZMod 895553) ≠ 0 := by decide
theorem hpExp895553 : ¬ 895553 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895553 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895571 : Nat.Prime 895571 := by norm_num
theorem hc1895571 : (K28Cubic.c1 : ZMod 895571) ≠ 0 := by decide
theorem hpExp895571 : ¬ 895571 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895571 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895579 : Nat.Prime 895579 := by norm_num
theorem hc1895579 : (K28Cubic.c1 : ZMod 895579) ≠ 0 := by decide
theorem hpExp895579 : ¬ 895579 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895579 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895627 : Nat.Prime 895627 := by norm_num
theorem hc1895627 : (K28Cubic.c1 : ZMod 895627) ≠ 0 := by decide
theorem hpExp895627 : ¬ 895627 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895627 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895633 : Nat.Prime 895633 := by norm_num
theorem hc1895633 : (K28Cubic.c1 : ZMod 895633) ≠ 0 := by decide
theorem hpExp895633 : ¬ 895633 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895633 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895649 : Nat.Prime 895649 := by norm_num
theorem hc1895649 : (K28Cubic.c1 : ZMod 895649) ≠ 0 := by decide
theorem hpExp895649 : ¬ 895649 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895649 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895651 : Nat.Prime 895651 := by norm_num
theorem hc1895651 : (K28Cubic.c1 : ZMod 895651) ≠ 0 := by decide
theorem hpExp895651 : ¬ 895651 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895651 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895681 : Nat.Prime 895681 := by norm_num
theorem hc1895681 : (K28Cubic.c1 : ZMod 895681) ≠ 0 := by decide
theorem hpExp895681 : ¬ 895681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895691 : Nat.Prime 895691 := by norm_num
theorem hc1895691 : (K28Cubic.c1 : ZMod 895691) ≠ 0 := by decide
theorem hpExp895691 : ¬ 895691 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895691 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895709 : Nat.Prime 895709 := by norm_num
theorem hc1895709 : (K28Cubic.c1 : ZMod 895709) ≠ 0 := by decide
theorem hpExp895709 : ¬ 895709 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895709 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895721 : Nat.Prime 895721 := by norm_num
theorem hc1895721 : (K28Cubic.c1 : ZMod 895721) ≠ 0 := by decide
theorem hpExp895721 : ¬ 895721 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895721 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895729 : Nat.Prime 895729 := by norm_num
theorem hc1895729 : (K28Cubic.c1 : ZMod 895729) ≠ 0 := by decide
theorem hpExp895729 : ¬ 895729 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895729 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895757 : Nat.Prime 895757 := by norm_num
theorem hc1895757 : (K28Cubic.c1 : ZMod 895757) ≠ 0 := by decide
theorem hpExp895757 : ¬ 895757 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895757 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895771 : Nat.Prime 895771 := by norm_num
theorem hc1895771 : (K28Cubic.c1 : ZMod 895771) ≠ 0 := by decide
theorem hpExp895771 : ¬ 895771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895777 : Nat.Prime 895777 := by norm_num
theorem hc1895777 : (K28Cubic.c1 : ZMod 895777) ≠ 0 := by decide
theorem hpExp895777 : ¬ 895777 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895777 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895787 : Nat.Prime 895787 := by norm_num
theorem hc1895787 : (K28Cubic.c1 : ZMod 895787) ≠ 0 := by decide
theorem hpExp895787 : ¬ 895787 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895787 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895789 : Nat.Prime 895789 := by norm_num
theorem hc1895789 : (K28Cubic.c1 : ZMod 895789) ≠ 0 := by decide
theorem hpExp895789 : ¬ 895789 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895789 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895799 : Nat.Prime 895799 := by norm_num
theorem hc1895799 : (K28Cubic.c1 : ZMod 895799) ≠ 0 := by decide
theorem hpExp895799 : ¬ 895799 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895799 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895841 : Nat.Prime 895841 := by norm_num
theorem hc1895841 : (K28Cubic.c1 : ZMod 895841) ≠ 0 := by decide
theorem hpExp895841 : ¬ 895841 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895841 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895861 : Nat.Prime 895861 := by norm_num
theorem hc1895861 : (K28Cubic.c1 : ZMod 895861) ≠ 0 := by decide
theorem hpExp895861 : ¬ 895861 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895861 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895889 : Nat.Prime 895889 := by norm_num
theorem hc1895889 : (K28Cubic.c1 : ZMod 895889) ≠ 0 := by decide
theorem hpExp895889 : ¬ 895889 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895889 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895913 : Nat.Prime 895913 := by norm_num
theorem hc1895913 : (K28Cubic.c1 : ZMod 895913) ≠ 0 := by decide
theorem hpExp895913 : ¬ 895913 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895913 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895927 : Nat.Prime 895927 := by norm_num
theorem hc1895927 : (K28Cubic.c1 : ZMod 895927) ≠ 0 := by decide
theorem hpExp895927 : ¬ 895927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895957 : Nat.Prime 895957 := by norm_num
theorem hc1895957 : (K28Cubic.c1 : ZMod 895957) ≠ 0 := by decide
theorem hpExp895957 : ¬ 895957 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895957 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp895987 : Nat.Prime 895987 := by norm_num
theorem hc1895987 : (K28Cubic.c1 : ZMod 895987) ≠ 0 := by decide
theorem hpExp895987 : ¬ 895987 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 895987 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896047 : Nat.Prime 896047 := by norm_num
theorem hc1896047 : (K28Cubic.c1 : ZMod 896047) ≠ 0 := by decide
theorem hpExp896047 : ¬ 896047 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896047 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896069 : Nat.Prime 896069 := by norm_num
theorem hc1896069 : (K28Cubic.c1 : ZMod 896069) ≠ 0 := by decide
theorem hpExp896069 : ¬ 896069 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896069 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896101 : Nat.Prime 896101 := by norm_num
theorem hc1896101 : (K28Cubic.c1 : ZMod 896101) ≠ 0 := by decide
theorem hpExp896101 : ¬ 896101 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896101 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896111 : Nat.Prime 896111 := by norm_num
theorem hc1896111 : (K28Cubic.c1 : ZMod 896111) ≠ 0 := by decide
theorem hpExp896111 : ¬ 896111 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896111 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896143 : Nat.Prime 896143 := by norm_num
theorem hc1896143 : (K28Cubic.c1 : ZMod 896143) ≠ 0 := by decide
theorem hpExp896143 : ¬ 896143 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896143 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896167 : Nat.Prime 896167 := by norm_num
theorem hc1896167 : (K28Cubic.c1 : ZMod 896167) ≠ 0 := by decide
theorem hpExp896167 : ¬ 896167 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896167 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896191 : Nat.Prime 896191 := by norm_num
theorem hc1896191 : (K28Cubic.c1 : ZMod 896191) ≠ 0 := by decide
theorem hpExp896191 : ¬ 896191 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896191 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896263 : Nat.Prime 896263 := by norm_num
theorem hc1896263 : (K28Cubic.c1 : ZMod 896263) ≠ 0 := by decide
theorem hpExp896263 : ¬ 896263 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896263 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896281 : Nat.Prime 896281 := by norm_num
theorem hc1896281 : (K28Cubic.c1 : ZMod 896281) ≠ 0 := by decide
theorem hpExp896281 : ¬ 896281 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896281 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896293 : Nat.Prime 896293 := by norm_num
theorem hc1896293 : (K28Cubic.c1 : ZMod 896293) ≠ 0 := by decide
theorem hpExp896293 : ¬ 896293 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896293 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896299 : Nat.Prime 896299 := by norm_num
theorem hc1896299 : (K28Cubic.c1 : ZMod 896299) ≠ 0 := by decide
theorem hpExp896299 : ¬ 896299 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896299 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896323 : Nat.Prime 896323 := by norm_num
theorem hc1896323 : (K28Cubic.c1 : ZMod 896323) ≠ 0 := by decide
theorem hpExp896323 : ¬ 896323 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896323 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896341 : Nat.Prime 896341 := by norm_num
theorem hc1896341 : (K28Cubic.c1 : ZMod 896341) ≠ 0 := by decide
theorem hpExp896341 : ¬ 896341 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896341 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896369 : Nat.Prime 896369 := by norm_num
theorem hc1896369 : (K28Cubic.c1 : ZMod 896369) ≠ 0 := by decide
theorem hpExp896369 : ¬ 896369 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896369 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896417 : Nat.Prime 896417 := by norm_num
theorem hc1896417 : (K28Cubic.c1 : ZMod 896417) ≠ 0 := by decide
theorem hpExp896417 : ¬ 896417 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896417 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896443 : Nat.Prime 896443 := by norm_num
theorem hc1896443 : (K28Cubic.c1 : ZMod 896443) ≠ 0 := by decide
theorem hpExp896443 : ¬ 896443 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896443 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896447 : Nat.Prime 896447 := by norm_num
theorem hc1896447 : (K28Cubic.c1 : ZMod 896447) ≠ 0 := by decide
theorem hpExp896447 : ¬ 896447 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896447 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896449 : Nat.Prime 896449 := by norm_num
theorem hc1896449 : (K28Cubic.c1 : ZMod 896449) ≠ 0 := by decide
theorem hpExp896449 : ¬ 896449 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896449 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896453 : Nat.Prime 896453 := by norm_num
theorem hc1896453 : (K28Cubic.c1 : ZMod 896453) ≠ 0 := by decide
theorem hpExp896453 : ¬ 896453 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896453 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896479 : Nat.Prime 896479 := by norm_num
theorem hc1896479 : (K28Cubic.c1 : ZMod 896479) ≠ 0 := by decide
theorem hpExp896479 : ¬ 896479 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896479 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896491 : Nat.Prime 896491 := by norm_num
theorem hc1896491 : (K28Cubic.c1 : ZMod 896491) ≠ 0 := by decide
theorem hpExp896491 : ¬ 896491 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896491 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896509 : Nat.Prime 896509 := by norm_num
theorem hc1896509 : (K28Cubic.c1 : ZMod 896509) ≠ 0 := by decide
theorem hpExp896509 : ¬ 896509 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896509 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896537 : Nat.Prime 896537 := by norm_num
theorem hc1896537 : (K28Cubic.c1 : ZMod 896537) ≠ 0 := by decide
theorem hpExp896537 : ¬ 896537 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896537 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896543 : Nat.Prime 896543 := by norm_num
theorem hc1896543 : (K28Cubic.c1 : ZMod 896543) ≠ 0 := by decide
theorem hpExp896543 : ¬ 896543 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896543 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896549 : Nat.Prime 896549 := by norm_num
theorem hc1896549 : (K28Cubic.c1 : ZMod 896549) ≠ 0 := by decide
theorem hpExp896549 : ¬ 896549 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896549 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896617 : Nat.Prime 896617 := by norm_num
theorem hc1896617 : (K28Cubic.c1 : ZMod 896617) ≠ 0 := by decide
theorem hpExp896617 : ¬ 896617 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896617 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896647 : Nat.Prime 896647 := by norm_num
theorem hc1896647 : (K28Cubic.c1 : ZMod 896647) ≠ 0 := by decide
theorem hpExp896647 : ¬ 896647 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896647 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896681 : Nat.Prime 896681 := by norm_num
theorem hc1896681 : (K28Cubic.c1 : ZMod 896681) ≠ 0 := by decide
theorem hpExp896681 : ¬ 896681 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896681 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896717 : Nat.Prime 896717 := by norm_num
theorem hc1896717 : (K28Cubic.c1 : ZMod 896717) ≠ 0 := by decide
theorem hpExp896717 : ¬ 896717 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896717 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896719 : Nat.Prime 896719 := by norm_num
theorem hc1896719 : (K28Cubic.c1 : ZMod 896719) ≠ 0 := by decide
theorem hpExp896719 : ¬ 896719 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896719 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896723 : Nat.Prime 896723 := by norm_num
theorem hc1896723 : (K28Cubic.c1 : ZMod 896723) ≠ 0 := by decide
theorem hpExp896723 : ¬ 896723 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896723 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896771 : Nat.Prime 896771 := by norm_num
theorem hc1896771 : (K28Cubic.c1 : ZMod 896771) ≠ 0 := by decide
theorem hpExp896771 : ¬ 896771 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896771 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896783 : Nat.Prime 896783 := by norm_num
theorem hc1896783 : (K28Cubic.c1 : ZMod 896783) ≠ 0 := by decide
theorem hpExp896783 : ¬ 896783 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896783 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896803 : Nat.Prime 896803 := by norm_num
theorem hc1896803 : (K28Cubic.c1 : ZMod 896803) ≠ 0 := by decide
theorem hpExp896803 : ¬ 896803 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896803 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896837 : Nat.Prime 896837 := by norm_num
theorem hc1896837 : (K28Cubic.c1 : ZMod 896837) ≠ 0 := by decide
theorem hpExp896837 : ¬ 896837 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896837 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896867 : Nat.Prime 896867 := by norm_num
theorem hc1896867 : (K28Cubic.c1 : ZMod 896867) ≠ 0 := by decide
theorem hpExp896867 : ¬ 896867 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896867 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896879 : Nat.Prime 896879 := by norm_num
theorem hc1896879 : (K28Cubic.c1 : ZMod 896879) ≠ 0 := by decide
theorem hpExp896879 : ¬ 896879 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896879 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896897 : Nat.Prime 896897 := by norm_num
theorem hc1896897 : (K28Cubic.c1 : ZMod 896897) ≠ 0 := by decide
theorem hpExp896897 : ¬ 896897 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896897 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
theorem hp896927 : Nat.Prime 896927 := by norm_num
theorem hc1896927 : (K28Cubic.c1 : ZMod 896927) ≠ 0 := by decide
theorem hpExp896927 : ¬ 896927 ∣ RingOfIntegers.exponent theta :=
  not_dvd_exponent_of_norm 896927 (by norm_num [K28Cubic.cubA, K28Cubic.cubC])
end Block70656

/-- Raw-root certificates 70656 through 70911; original columns are stored explicitly. -/
def cert70656 : Fin 256 → RootCert := ![
  { original := ⟨70673, by norm_num⟩, p := 893363, hp := Block70656.hp893363, r := 412268, t := 484959, hrt := by decide, hc1 := Block70656.hc1893363, hpExp := Block70656.hpExp893363, ht := by decide },
  { original := ⟨70674, by norm_num⟩, p := 893363, hp := Block70656.hp893363, r := 518466, t := 14550, hrt := by decide, hc1 := Block70656.hc1893363, hpExp := Block70656.hpExp893363, ht := by decide },
  { original := ⟨70675, by norm_num⟩, p := 893383, hp := Block70656.hp893383, r := 583186, t := 666458, hrt := by decide, hc1 := Block70656.hc1893383, hpExp := Block70656.hpExp893383, ht := by decide },
  { original := ⟨70676, by norm_num⟩, p := 893449, hp := Block70656.hp893449, r := 155458, t := 445865, hrt := by decide, hc1 := Block70656.hc1893449, hpExp := Block70656.hpExp893449, ht := by decide },
  { original := ⟨70677, by norm_num⟩, p := 893479, hp := Block70656.hp893479, r := 818993, t := 861509, hrt := by decide, hc1 := Block70656.hc1893479, hpExp := Block70656.hpExp893479, ht := by decide },
  { original := ⟨70678, by norm_num⟩, p := 893489, hp := Block70656.hp893489, r := 170789, t := 475433, hrt := by decide, hc1 := Block70656.hc1893489, hpExp := Block70656.hpExp893489, ht := by decide },
  { original := ⟨70679, by norm_num⟩, p := 893489, hp := Block70656.hp893489, r := 353317, t := 204063, hrt := by decide, hc1 := Block70656.hc1893489, hpExp := Block70656.hpExp893489, ht := by decide },
  { original := ⟨70680, by norm_num⟩, p := 893489, hp := Block70656.hp893489, r := 526442, t := 213993, hrt := by decide, hc1 := Block70656.hc1893489, hpExp := Block70656.hpExp893489, ht := by decide },
  { original := ⟨70681, by norm_num⟩, p := 893509, hp := Block70656.hp893509, r := 228990, t := 885726, hrt := by decide, hc1 := Block70656.hc1893509, hpExp := Block70656.hpExp893509, ht := by decide },
  { original := ⟨70682, by norm_num⟩, p := 893521, hp := Block70656.hp893521, r := 781082, t := 711630, hrt := by decide, hc1 := Block70656.hc1893521, hpExp := Block70656.hpExp893521, ht := by decide },
  { original := ⟨70683, by norm_num⟩, p := 893549, hp := Block70656.hp893549, r := 252105, t := 232614, hrt := by decide, hc1 := Block70656.hc1893549, hpExp := Block70656.hpExp893549, ht := by decide },
  { original := ⟨70684, by norm_num⟩, p := 893567, hp := Block70656.hp893567, r := 77223, t := 511619, hrt := by decide, hc1 := Block70656.hc1893567, hpExp := Block70656.hpExp893567, ht := by decide },
  { original := ⟨70685, by norm_num⟩, p := 893567, hp := Block70656.hp893567, r := 302948, t := 472092, hrt := by decide, hc1 := Block70656.hc1893567, hpExp := Block70656.hpExp893567, ht := by decide },
  { original := ⟨70686, by norm_num⟩, p := 893567, hp := Block70656.hp893567, r := 313236, t := 803423, hrt := by decide, hc1 := Block70656.hc1893567, hpExp := Block70656.hpExp893567, ht := by decide },
  { original := ⟨70687, by norm_num⟩, p := 893603, hp := Block70656.hp893603, r := 170345, t := 50838, hrt := by decide, hc1 := Block70656.hc1893603, hpExp := Block70656.hpExp893603, ht := by decide },
  { original := ⟨70688, by norm_num⟩, p := 893609, hp := Block70656.hp893609, r := 433753, t := 862463, hrt := by decide, hc1 := Block70656.hc1893609, hpExp := Block70656.hpExp893609, ht := by decide },
  { original := ⟨70689, by norm_num⟩, p := 893657, hp := Block70656.hp893657, r := 90200, t := 705510, hrt := by decide, hc1 := Block70656.hc1893657, hpExp := Block70656.hpExp893657, ht := by decide },
  { original := ⟨70690, by norm_num⟩, p := 893671, hp := Block70656.hp893671, r := 259782, t := 377132, hrt := by decide, hc1 := Block70656.hc1893671, hpExp := Block70656.hpExp893671, ht := by decide },
  { original := ⟨70691, by norm_num⟩, p := 893671, hp := Block70656.hp893671, r := 394803, t := 841383, hrt := by decide, hc1 := Block70656.hc1893671, hpExp := Block70656.hpExp893671, ht := by decide },
  { original := ⟨70692, by norm_num⟩, p := 893671, hp := Block70656.hp893671, r := 843789, t := 568827, hrt := by decide, hc1 := Block70656.hc1893671, hpExp := Block70656.hpExp893671, ht := by decide },
  { original := ⟨70693, by norm_num⟩, p := 893681, hp := Block70656.hp893681, r := 42097, t := 179224, hrt := by decide, hc1 := Block70656.hc1893681, hpExp := Block70656.hpExp893681, ht := by decide },
  { original := ⟨70694, by norm_num⟩, p := 893701, hp := Block70656.hp893701, r := 858842, t := 198184, hrt := by decide, hc1 := Block70656.hc1893701, hpExp := Block70656.hpExp893701, ht := by decide },
  { original := ⟨70695, by norm_num⟩, p := 893719, hp := Block70656.hp893719, r := 818676, t := 575379, hrt := by decide, hc1 := Block70656.hc1893719, hpExp := Block70656.hpExp893719, ht := by decide },
  { original := ⟨70696, by norm_num⟩, p := 893797, hp := Block70656.hp893797, r := 348616, t := 147265, hrt := by decide, hc1 := Block70656.hc1893797, hpExp := Block70656.hpExp893797, ht := by decide },
  { original := ⟨70697, by norm_num⟩, p := 893797, hp := Block70656.hp893797, r := 644222, t := 51419, hrt := by decide, hc1 := Block70656.hc1893797, hpExp := Block70656.hpExp893797, ht := by decide },
  { original := ⟨70698, by norm_num⟩, p := 893797, hp := Block70656.hp893797, r := 673361, t := 695113, hrt := by decide, hc1 := Block70656.hc1893797, hpExp := Block70656.hpExp893797, ht := by decide },
  { original := ⟨70699, by norm_num⟩, p := 893839, hp := Block70656.hp893839, r := 152741, t := 148232, hrt := by decide, hc1 := Block70656.hc1893839, hpExp := Block70656.hpExp893839, ht := by decide },
  { original := ⟨70700, by norm_num⟩, p := 893857, hp := Block70656.hp893857, r := 749717, t := 771205, hrt := by decide, hc1 := Block70656.hc1893857, hpExp := Block70656.hpExp893857, ht := by decide },
  { original := ⟨70701, by norm_num⟩, p := 893863, hp := Block70656.hp893863, r := 461109, t := 544697, hrt := by decide, hc1 := Block70656.hc1893863, hpExp := Block70656.hpExp893863, ht := by decide },
  { original := ⟨70702, by norm_num⟩, p := 893903, hp := Block70656.hp893903, r := 804514, t := 876381, hrt := by decide, hc1 := Block70656.hc1893903, hpExp := Block70656.hpExp893903, ht := by decide },
  { original := ⟨70703, by norm_num⟩, p := 893917, hp := Block70656.hp893917, r := 147724, t := 279256, hrt := by decide, hc1 := Block70656.hc1893917, hpExp := Block70656.hpExp893917, ht := by decide },
  { original := ⟨70704, by norm_num⟩, p := 893929, hp := Block70656.hp893929, r := 128455, t := 759396, hrt := by decide, hc1 := Block70656.hc1893929, hpExp := Block70656.hpExp893929, ht := by decide },
  { original := ⟨70705, by norm_num⟩, p := 893933, hp := Block70656.hp893933, r := 342993, t := 21762, hrt := by decide, hc1 := Block70656.hc1893933, hpExp := Block70656.hpExp893933, ht := by decide },
  { original := ⟨70706, by norm_num⟩, p := 893999, hp := Block70656.hp893999, r := 186723, t := 718368, hrt := by decide, hc1 := Block70656.hc1893999, hpExp := Block70656.hpExp893999, ht := by decide },
  { original := ⟨70707, by norm_num⟩, p := 893999, hp := Block70656.hp893999, r := 280936, t := 723730, hrt := by decide, hc1 := Block70656.hc1893999, hpExp := Block70656.hpExp893999, ht := by decide },
  { original := ⟨70708, by norm_num⟩, p := 893999, hp := Block70656.hp893999, r := 649547, t := 345900, hrt := by decide, hc1 := Block70656.hc1893999, hpExp := Block70656.hpExp893999, ht := by decide },
  { original := ⟨70709, by norm_num⟩, p := 894037, hp := Block70656.hp894037, r := 810860, t := 301161, hrt := by decide, hc1 := Block70656.hc1894037, hpExp := Block70656.hpExp894037, ht := by decide },
  { original := ⟨70710, by norm_num⟩, p := 894059, hp := Block70656.hp894059, r := 391076, t := 257411, hrt := by decide, hc1 := Block70656.hc1894059, hpExp := Block70656.hpExp894059, ht := by decide },
  { original := ⟨70711, by norm_num⟩, p := 894073, hp := Block70656.hp894073, r := 178631, t := 111479, hrt := by decide, hc1 := Block70656.hc1894073, hpExp := Block70656.hpExp894073, ht := by decide },
  { original := ⟨70712, by norm_num⟩, p := 894097, hp := Block70656.hp894097, r := 305544, t := 554002, hrt := by decide, hc1 := Block70656.hc1894097, hpExp := Block70656.hpExp894097, ht := by decide },
  { original := ⟨70713, by norm_num⟩, p := 894119, hp := Block70656.hp894119, r := 17758, t := 724095, hrt := by decide, hc1 := Block70656.hc1894119, hpExp := Block70656.hpExp894119, ht := by decide },
  { original := ⟨70714, by norm_num⟩, p := 894137, hp := Block70656.hp894137, r := 633777, t := 711516, hrt := by decide, hc1 := Block70656.hc1894137, hpExp := Block70656.hpExp894137, ht := by decide },
  { original := ⟨70715, by norm_num⟩, p := 894139, hp := Block70656.hp894139, r := 63897, t := 720358, hrt := by decide, hc1 := Block70656.hc1894139, hpExp := Block70656.hpExp894139, ht := by decide },
  { original := ⟨70716, by norm_num⟩, p := 894139, hp := Block70656.hp894139, r := 143556, t := 47032, hrt := by decide, hc1 := Block70656.hc1894139, hpExp := Block70656.hpExp894139, ht := by decide },
  { original := ⟨70717, by norm_num⟩, p := 894139, hp := Block70656.hp894139, r := 538432, t := 126749, hrt := by decide, hc1 := Block70656.hc1894139, hpExp := Block70656.hpExp894139, ht := by decide },
  { original := ⟨70718, by norm_num⟩, p := 894151, hp := Block70656.hp894151, r := 866187, t := 763592, hrt := by decide, hc1 := Block70656.hc1894151, hpExp := Block70656.hpExp894151, ht := by decide },
  { original := ⟨70719, by norm_num⟩, p := 894161, hp := Block70656.hp894161, r := 175693, t := 253535, hrt := by decide, hc1 := Block70656.hc1894161, hpExp := Block70656.hpExp894161, ht := by decide },
  { original := ⟨70720, by norm_num⟩, p := 894167, hp := Block70656.hp894167, r := 773935, t := 300166, hrt := by decide, hc1 := Block70656.hc1894167, hpExp := Block70656.hpExp894167, ht := by decide },
  { original := ⟨70721, by norm_num⟩, p := 894181, hp := Block70656.hp894181, r := 413751, t := 217454, hrt := by decide, hc1 := Block70656.hc1894181, hpExp := Block70656.hpExp894181, ht := by decide },
  { original := ⟨70722, by norm_num⟩, p := 894193, hp := Block70656.hp894193, r := 303489, t := 486655, hrt := by decide, hc1 := Block70656.hc1894193, hpExp := Block70656.hpExp894193, ht := by decide },
  { original := ⟨70723, by norm_num⟩, p := 894193, hp := Block70656.hp894193, r := 400792, t := 855872, hrt := by decide, hc1 := Block70656.hc1894193, hpExp := Block70656.hpExp894193, ht := by decide },
  { original := ⟨70724, by norm_num⟩, p := 894193, hp := Block70656.hp894193, r := 810888, t := 445859, hrt := by decide, hc1 := Block70656.hc1894193, hpExp := Block70656.hpExp894193, ht := by decide },
  { original := ⟨70725, by norm_num⟩, p := 894203, hp := Block70656.hp894203, r := 881872, t := 676272, hrt := by decide, hc1 := Block70656.hc1894203, hpExp := Block70656.hpExp894203, ht := by decide },
  { original := ⟨70726, by norm_num⟩, p := 894209, hp := Block70656.hp894209, r := 347888, t := 732535, hrt := by decide, hc1 := Block70656.hc1894209, hpExp := Block70656.hpExp894209, ht := by decide },
  { original := ⟨70727, by norm_num⟩, p := 894211, hp := Block70656.hp894211, r := 656711, t := 677438, hrt := by decide, hc1 := Block70656.hc1894211, hpExp := Block70656.hpExp894211, ht := by decide },
  { original := ⟨70728, by norm_num⟩, p := 894221, hp := Block70656.hp894221, r := 8218, t := 78356, hrt := by decide, hc1 := Block70656.hc1894221, hpExp := Block70656.hpExp894221, ht := by decide },
  { original := ⟨70729, by norm_num⟩, p := 894227, hp := Block70656.hp894227, r := 109081, t := 458562, hrt := by decide, hc1 := Block70656.hc1894227, hpExp := Block70656.hpExp894227, ht := by decide },
  { original := ⟨70730, by norm_num⟩, p := 894277, hp := Block70656.hp894277, r := 800606, t := 864908, hrt := by decide, hc1 := Block70656.hc1894277, hpExp := Block70656.hpExp894277, ht := by decide },
  { original := ⟨70731, by norm_num⟩, p := 894287, hp := Block70656.hp894287, r := 92586, t := 496301, hrt := by decide, hc1 := Block70656.hc1894287, hpExp := Block70656.hpExp894287, ht := by decide },
  { original := ⟨70732, by norm_num⟩, p := 894301, hp := Block70656.hp894301, r := 631577, t := 317563, hrt := by decide, hc1 := Block70656.hc1894301, hpExp := Block70656.hpExp894301, ht := by decide },
  { original := ⟨70733, by norm_num⟩, p := 894329, hp := Block70656.hp894329, r := 554580, t := 674072, hrt := by decide, hc1 := Block70656.hc1894329, hpExp := Block70656.hpExp894329, ht := by decide },
  { original := ⟨70734, by norm_num⟩, p := 894343, hp := Block70656.hp894343, r := 88055, t := 516591, hrt := by decide, hc1 := Block70656.hc1894343, hpExp := Block70656.hpExp894343, ht := by decide },
  { original := ⟨70735, by norm_num⟩, p := 894343, hp := Block70656.hp894343, r := 132492, t := 725251, hrt := by decide, hc1 := Block70656.hc1894343, hpExp := Block70656.hpExp894343, ht := by decide },
  { original := ⟨70736, by norm_num⟩, p := 894343, hp := Block70656.hp894343, r := 465732, t := 546844, hrt := by decide, hc1 := Block70656.hc1894343, hpExp := Block70656.hpExp894343, ht := by decide },
  { original := ⟨70737, by norm_num⟩, p := 894371, hp := Block70656.hp894371, r := 784488, t := 740026, hrt := by decide, hc1 := Block70656.hc1894371, hpExp := Block70656.hpExp894371, ht := by decide },
  { original := ⟨70738, by norm_num⟩, p := 894407, hp := Block70656.hp894407, r := 705215, t := 357704, hrt := by decide, hc1 := Block70656.hc1894407, hpExp := Block70656.hpExp894407, ht := by decide },
  { original := ⟨70739, by norm_num⟩, p := 894409, hp := Block70656.hp894409, r := 17146, t := 446063, hrt := by decide, hc1 := Block70656.hc1894409, hpExp := Block70656.hpExp894409, ht := by decide },
  { original := ⟨70740, by norm_num⟩, p := 894409, hp := Block70656.hp894409, r := 507319, t := 121757, hrt := by decide, hc1 := Block70656.hc1894409, hpExp := Block70656.hpExp894409, ht := by decide },
  { original := ⟨70741, by norm_num⟩, p := 894409, hp := Block70656.hp894409, r := 528758, t := 326589, hrt := by decide, hc1 := Block70656.hc1894409, hpExp := Block70656.hpExp894409, ht := by decide },
  { original := ⟨70742, by norm_num⟩, p := 894419, hp := Block70656.hp894419, r := 646607, t := 178534, hrt := by decide, hc1 := Block70656.hc1894419, hpExp := Block70656.hpExp894419, ht := by decide },
  { original := ⟨70743, by norm_num⟩, p := 894427, hp := Block70656.hp894427, r := 13104, t := 499979, hrt := by decide, hc1 := Block70656.hc1894427, hpExp := Block70656.hpExp894427, ht := by decide },
  { original := ⟨70744, by norm_num⟩, p := 894427, hp := Block70656.hp894427, r := 551087, t := 768918, hrt := by decide, hc1 := Block70656.hc1894427, hpExp := Block70656.hpExp894427, ht := by decide },
  { original := ⟨70745, by norm_num⟩, p := 894427, hp := Block70656.hp894427, r := 825007, t := 519957, hrt := by decide, hc1 := Block70656.hc1894427, hpExp := Block70656.hpExp894427, ht := by decide },
  { original := ⟨70746, by norm_num⟩, p := 894449, hp := Block70656.hp894449, r := 240914, t := 414700, hrt := by decide, hc1 := Block70656.hc1894449, hpExp := Block70656.hpExp894449, ht := by decide },
  { original := ⟨70747, by norm_num⟩, p := 894451, hp := Block70656.hp894451, r := 448879, t := 494866, hrt := by decide, hc1 := Block70656.hc1894451, hpExp := Block70656.hpExp894451, ht := by decide },
  { original := ⟨70748, by norm_num⟩, p := 894503, hp := Block70656.hp894503, r := 176144, t := 599581, hrt := by decide, hc1 := Block70656.hc1894503, hpExp := Block70656.hpExp894503, ht := by decide },
  { original := ⟨70749, by norm_num⟩, p := 894511, hp := Block70656.hp894511, r := 846244, t := 704478, hrt := by decide, hc1 := Block70656.hc1894511, hpExp := Block70656.hpExp894511, ht := by decide },
  { original := ⟨70750, by norm_num⟩, p := 894527, hp := Block70656.hp894527, r := 538303, t := 276749, hrt := by decide, hc1 := Block70656.hc1894527, hpExp := Block70656.hpExp894527, ht := by decide },
  { original := ⟨70751, by norm_num⟩, p := 894541, hp := Block70656.hp894541, r := 183109, t := 20204, hrt := by decide, hc1 := Block70656.hc1894541, hpExp := Block70656.hpExp894541, ht := by decide },
  { original := ⟨70752, by norm_num⟩, p := 894547, hp := Block70656.hp894547, r := 17099, t := 189002, hrt := by decide, hc1 := Block70656.hc1894547, hpExp := Block70656.hpExp894547, ht := by decide },
  { original := ⟨70753, by norm_num⟩, p := 894547, hp := Block70656.hp894547, r := 160126, t := 749107, hrt := by decide, hc1 := Block70656.hc1894547, hpExp := Block70656.hpExp894547, ht := by decide },
  { original := ⟨70754, by norm_num⟩, p := 894547, hp := Block70656.hp894547, r := 431995, t := 850985, hrt := by decide, hc1 := Block70656.hc1894547, hpExp := Block70656.hpExp894547, ht := by decide },
  { original := ⟨70755, by norm_num⟩, p := 894559, hp := Block70656.hp894559, r := 771824, t := 122708, hrt := by decide, hc1 := Block70656.hc1894559, hpExp := Block70656.hpExp894559, ht := by decide },
  { original := ⟨70756, by norm_num⟩, p := 894581, hp := Block70656.hp894581, r := 397445, t := 631342, hrt := by decide, hc1 := Block70656.hc1894581, hpExp := Block70656.hpExp894581, ht := by decide },
  { original := ⟨70757, by norm_num⟩, p := 894589, hp := Block70656.hp894589, r := 499598, t := 814803, hrt := by decide, hc1 := Block70656.hc1894589, hpExp := Block70656.hpExp894589, ht := by decide },
  { original := ⟨70758, by norm_num⟩, p := 894589, hp := Block70656.hp894589, r := 551991, t := 210499, hrt := by decide, hc1 := Block70656.hc1894589, hpExp := Block70656.hpExp894589, ht := by decide },
  { original := ⟨70759, by norm_num⟩, p := 894589, hp := Block70656.hp894589, r := 856501, t := 763876, hrt := by decide, hc1 := Block70656.hc1894589, hpExp := Block70656.hpExp894589, ht := by decide },
  { original := ⟨70760, by norm_num⟩, p := 894611, hp := Block70656.hp894611, r := 408618, t := 609583, hrt := by decide, hc1 := Block70656.hc1894611, hpExp := Block70656.hpExp894611, ht := by decide },
  { original := ⟨70761, by norm_num⟩, p := 894611, hp := Block70656.hp894611, r := 703673, t := 454050, hrt := by decide, hc1 := Block70656.hc1894611, hpExp := Block70656.hpExp894611, ht := by decide },
  { original := ⟨70762, by norm_num⟩, p := 894611, hp := Block70656.hp894611, r := 728393, t := 725589, hrt := by decide, hc1 := Block70656.hc1894611, hpExp := Block70656.hpExp894611, ht := by decide },
  { original := ⟨70763, by norm_num⟩, p := 894613, hp := Block70656.hp894613, r := 87391, t := 80782, hrt := by decide, hc1 := Block70656.hc1894613, hpExp := Block70656.hpExp894613, ht := by decide },
  { original := ⟨70764, by norm_num⟩, p := 894613, hp := Block70656.hp894613, r := 90849, t := 174239, hrt := by decide, hc1 := Block70656.hc1894613, hpExp := Block70656.hpExp894613, ht := by decide },
  { original := ⟨70765, by norm_num⟩, p := 894613, hp := Block70656.hp894613, r := 550583, t := 639592, hrt := by decide, hc1 := Block70656.hc1894613, hpExp := Block70656.hpExp894613, ht := by decide },
  { original := ⟨70766, by norm_num⟩, p := 894643, hp := Block70656.hp894643, r := 707385, t := 6394, hrt := by decide, hc1 := Block70656.hc1894643, hpExp := Block70656.hpExp894643, ht := by decide },
  { original := ⟨70767, by norm_num⟩, p := 894667, hp := Block70656.hp894667, r := 615776, t := 51190, hrt := by decide, hc1 := Block70656.hc1894667, hpExp := Block70656.hpExp894667, ht := by decide },
  { original := ⟨70768, by norm_num⟩, p := 894721, hp := Block70656.hp894721, r := 796386, t := 69306, hrt := by decide, hc1 := Block70656.hc1894721, hpExp := Block70656.hpExp894721, ht := by decide },
  { original := ⟨70769, by norm_num⟩, p := 894749, hp := Block70656.hp894749, r := 563963, t := 671437, hrt := by decide, hc1 := Block70656.hc1894749, hpExp := Block70656.hpExp894749, ht := by decide },
  { original := ⟨70770, by norm_num⟩, p := 894749, hp := Block70656.hp894749, r := 677169, t := 768782, hrt := by decide, hc1 := Block70656.hc1894749, hpExp := Block70656.hpExp894749, ht := by decide },
  { original := ⟨70771, by norm_num⟩, p := 894749, hp := Block70656.hp894749, r := 741651, t := 349279, hrt := by decide, hc1 := Block70656.hc1894749, hpExp := Block70656.hpExp894749, ht := by decide },
  { original := ⟨70772, by norm_num⟩, p := 894763, hp := Block70656.hp894763, r := 811538, t := 682582, hrt := by decide, hc1 := Block70656.hc1894763, hpExp := Block70656.hpExp894763, ht := by decide },
  { original := ⟨70773, by norm_num⟩, p := 894779, hp := Block70656.hp894779, r := 78233, t := 286782, hrt := by decide, hc1 := Block70656.hc1894779, hpExp := Block70656.hpExp894779, ht := by decide },
  { original := ⟨70774, by norm_num⟩, p := 894779, hp := Block70656.hp894779, r := 266159, t := 753682, hrt := by decide, hc1 := Block70656.hc1894779, hpExp := Block70656.hpExp894779, ht := by decide },
  { original := ⟨70775, by norm_num⟩, p := 894779, hp := Block70656.hp894779, r := 799133, t := 749094, hrt := by decide, hc1 := Block70656.hc1894779, hpExp := Block70656.hpExp894779, ht := by decide },
  { original := ⟨70776, by norm_num⟩, p := 894791, hp := Block70656.hp894791, r := 545190, t := 151774, hrt := by decide, hc1 := Block70656.hc1894791, hpExp := Block70656.hpExp894791, ht := by decide },
  { original := ⟨70777, by norm_num⟩, p := 894869, hp := Block70656.hp894869, r := 623510, t := 422411, hrt := by decide, hc1 := Block70656.hc1894869, hpExp := Block70656.hpExp894869, ht := by decide },
  { original := ⟨70778, by norm_num⟩, p := 894869, hp := Block70656.hp894869, r := 746462, t := 626131, hrt := by decide, hc1 := Block70656.hc1894869, hpExp := Block70656.hpExp894869, ht := by decide },
  { original := ⟨70779, by norm_num⟩, p := 894869, hp := Block70656.hp894869, r := 884960, t := 741196, hrt := by decide, hc1 := Block70656.hc1894869, hpExp := Block70656.hpExp894869, ht := by decide },
  { original := ⟨70780, by norm_num⟩, p := 894871, hp := Block70656.hp894871, r := 743780, t := 456162, hrt := by decide, hc1 := Block70656.hc1894871, hpExp := Block70656.hpExp894871, ht := by decide },
  { original := ⟨70781, by norm_num⟩, p := 894923, hp := Block70656.hp894923, r := 858259, t := 351601, hrt := by decide, hc1 := Block70656.hc1894923, hpExp := Block70656.hpExp894923, ht := by decide },
  { original := ⟨70782, by norm_num⟩, p := 894997, hp := Block70656.hp894997, r := 513484, t := 378752, hrt := by decide, hc1 := Block70656.hc1894997, hpExp := Block70656.hpExp894997, ht := by decide },
  { original := ⟨70783, by norm_num⟩, p := 895003, hp := Block70656.hp895003, r := 870650, t := 504303, hrt := by decide, hc1 := Block70656.hc1895003, hpExp := Block70656.hpExp895003, ht := by decide },
  { original := ⟨70784, by norm_num⟩, p := 895007, hp := Block70656.hp895007, r := 71254, t := 280894, hrt := by decide, hc1 := Block70656.hc1895007, hpExp := Block70656.hpExp895007, ht := by decide },
  { original := ⟨70785, by norm_num⟩, p := 895009, hp := Block70656.hp895009, r := 2820, t := 481719, hrt := by decide, hc1 := Block70656.hc1895009, hpExp := Block70656.hpExp895009, ht := by decide },
  { original := ⟨70786, by norm_num⟩, p := 895049, hp := Block70656.hp895049, r := 398083, t := 713262, hrt := by decide, hc1 := Block70656.hc1895049, hpExp := Block70656.hpExp895049, ht := by decide },
  { original := ⟨70787, by norm_num⟩, p := 895051, hp := Block70656.hp895051, r := 167522, t := 611749, hrt := by decide, hc1 := Block70656.hc1895051, hpExp := Block70656.hpExp895051, ht := by decide },
  { original := ⟨70788, by norm_num⟩, p := 895087, hp := Block70656.hp895087, r := 24297, t := 60278, hrt := by decide, hc1 := Block70656.hc1895087, hpExp := Block70656.hpExp895087, ht := by decide },
  { original := ⟨70789, by norm_num⟩, p := 895127, hp := Block70656.hp895127, r := 589518, t := 520590, hrt := by decide, hc1 := Block70656.hc1895127, hpExp := Block70656.hpExp895127, ht := by decide },
  { original := ⟨70790, by norm_num⟩, p := 895157, hp := Block70656.hp895157, r := 68184, t := 48947, hrt := by decide, hc1 := Block70656.hc1895157, hpExp := Block70656.hpExp895157, ht := by decide },
  { original := ⟨70791, by norm_num⟩, p := 895157, hp := Block70656.hp895157, r := 154303, t := 316734, hrt := by decide, hc1 := Block70656.hc1895157, hpExp := Block70656.hpExp895157, ht := by decide },
  { original := ⟨70792, by norm_num⟩, p := 895157, hp := Block70656.hp895157, r := 507556, t := 529476, hrt := by decide, hc1 := Block70656.hc1895157, hpExp := Block70656.hpExp895157, ht := by decide },
  { original := ⟨70793, by norm_num⟩, p := 895159, hp := Block70656.hp895159, r := 92635, t := 78560, hrt := by decide, hc1 := Block70656.hc1895159, hpExp := Block70656.hpExp895159, ht := by decide },
  { original := ⟨70794, by norm_num⟩, p := 895159, hp := Block70656.hp895159, r := 279968, t := 368048, hrt := by decide, hc1 := Block70656.hc1895159, hpExp := Block70656.hpExp895159, ht := by decide },
  { original := ⟨70795, by norm_num⟩, p := 895159, hp := Block70656.hp895159, r := 797265, t := 448551, hrt := by decide, hc1 := Block70656.hc1895159, hpExp := Block70656.hpExp895159, ht := by decide },
  { original := ⟨70796, by norm_num⟩, p := 895211, hp := Block70656.hp895211, r := 123231, t := 372411, hrt := by decide, hc1 := Block70656.hc1895211, hpExp := Block70656.hpExp895211, ht := by decide },
  { original := ⟨70797, by norm_num⟩, p := 895211, hp := Block70656.hp895211, r := 681302, t := 635264, hrt := by decide, hc1 := Block70656.hc1895211, hpExp := Block70656.hpExp895211, ht := by decide },
  { original := ⟨70798, by norm_num⟩, p := 895211, hp := Block70656.hp895211, r := 883189, t := 782747, hrt := by decide, hc1 := Block70656.hc1895211, hpExp := Block70656.hpExp895211, ht := by decide },
  { original := ⟨70799, by norm_num⟩, p := 895243, hp := Block70656.hp895243, r := 9995, t := 367229, hrt := by decide, hc1 := Block70656.hc1895243, hpExp := Block70656.hpExp895243, ht := by decide },
  { original := ⟨70800, by norm_num⟩, p := 895253, hp := Block70656.hp895253, r := 860960, t := 78665, hrt := by decide, hc1 := Block70656.hc1895253, hpExp := Block70656.hpExp895253, ht := by decide },
  { original := ⟨70801, by norm_num⟩, p := 895283, hp := Block70656.hp895283, r := 41408, t := 326461, hrt := by decide, hc1 := Block70656.hc1895283, hpExp := Block70656.hpExp895283, ht := by decide },
  { original := ⟨70802, by norm_num⟩, p := 895283, hp := Block70656.hp895283, r := 466609, t := 280365, hrt := by decide, hc1 := Block70656.hc1895283, hpExp := Block70656.hpExp895283, ht := by decide },
  { original := ⟨70803, by norm_num⟩, p := 895283, hp := Block70656.hp895283, r := 862526, t := 288457, hrt := by decide, hc1 := Block70656.hc1895283, hpExp := Block70656.hpExp895283, ht := by decide },
  { original := ⟨70804, by norm_num⟩, p := 895309, hp := Block70656.hp895309, r := 346041, t := 550733, hrt := by decide, hc1 := Block70656.hc1895309, hpExp := Block70656.hpExp895309, ht := by decide },
  { original := ⟨70805, by norm_num⟩, p := 895309, hp := Block70656.hp895309, r := 633321, t := 831621, hrt := by decide, hc1 := Block70656.hc1895309, hpExp := Block70656.hpExp895309, ht := by decide },
  { original := ⟨70806, by norm_num⟩, p := 895309, hp := Block70656.hp895309, r := 759098, t := 408264, hrt := by decide, hc1 := Block70656.hc1895309, hpExp := Block70656.hpExp895309, ht := by decide },
  { original := ⟨70807, by norm_num⟩, p := 895313, hp := Block70656.hp895313, r := 869291, t := 253798, hrt := by decide, hc1 := Block70656.hc1895313, hpExp := Block70656.hpExp895313, ht := by decide },
  { original := ⟨70808, by norm_num⟩, p := 895333, hp := Block70656.hp895333, r := 681900, t := 363234, hrt := by decide, hc1 := Block70656.hc1895333, hpExp := Block70656.hpExp895333, ht := by decide },
  { original := ⟨70809, by norm_num⟩, p := 895333, hp := Block70656.hp895333, r := 784047, t := 790567, hrt := by decide, hc1 := Block70656.hc1895333, hpExp := Block70656.hpExp895333, ht := by decide },
  { original := ⟨70810, by norm_num⟩, p := 895333, hp := Block70656.hp895333, r := 876101, t := 636865, hrt := by decide, hc1 := Block70656.hc1895333, hpExp := Block70656.hpExp895333, ht := by decide },
  { original := ⟨70811, by norm_num⟩, p := 895351, hp := Block70656.hp895351, r := 183640, t := 192631, hrt := by decide, hc1 := Block70656.hc1895351, hpExp := Block70656.hpExp895351, ht := by decide },
  { original := ⟨70812, by norm_num⟩, p := 895351, hp := Block70656.hp895351, r := 405602, t := 692196, hrt := by decide, hc1 := Block70656.hc1895351, hpExp := Block70656.hpExp895351, ht := by decide },
  { original := ⟨70813, by norm_num⟩, p := 895351, hp := Block70656.hp895351, r := 522644, t := 10524, hrt := by decide, hc1 := Block70656.hc1895351, hpExp := Block70656.hpExp895351, ht := by decide },
  { original := ⟨70814, by norm_num⟩, p := 895357, hp := Block70656.hp895357, r := 111400, t := 498921, hrt := by decide, hc1 := Block70656.hc1895357, hpExp := Block70656.hpExp895357, ht := by decide },
  { original := ⟨70815, by norm_num⟩, p := 895357, hp := Block70656.hp895357, r := 148563, t := 680405, hrt := by decide, hc1 := Block70656.hc1895357, hpExp := Block70656.hpExp895357, ht := by decide },
  { original := ⟨70816, by norm_num⟩, p := 895357, hp := Block70656.hp895357, r := 501776, t := 611388, hrt := by decide, hc1 := Block70656.hc1895357, hpExp := Block70656.hpExp895357, ht := by decide },
  { original := ⟨70817, by norm_num⟩, p := 895387, hp := Block70656.hp895387, r := 373214, t := 382842, hrt := by decide, hc1 := Block70656.hc1895387, hpExp := Block70656.hpExp895387, ht := by decide },
  { original := ⟨70818, by norm_num⟩, p := 895387, hp := Block70656.hp895387, r := 644195, t := 156110, hrt := by decide, hc1 := Block70656.hc1895387, hpExp := Block70656.hpExp895387, ht := by decide },
  { original := ⟨70819, by norm_num⟩, p := 895387, hp := Block70656.hp895387, r := 789555, t := 356435, hrt := by decide, hc1 := Block70656.hc1895387, hpExp := Block70656.hpExp895387, ht := by decide },
  { original := ⟨70820, by norm_num⟩, p := 895393, hp := Block70656.hp895393, r := 456936, t := 507021, hrt := by decide, hc1 := Block70656.hc1895393, hpExp := Block70656.hpExp895393, ht := by decide },
  { original := ⟨70821, by norm_num⟩, p := 895421, hp := Block70656.hp895421, r := 640452, t := 589578, hrt := by decide, hc1 := Block70656.hc1895421, hpExp := Block70656.hpExp895421, ht := by decide },
  { original := ⟨70822, by norm_num⟩, p := 895423, hp := Block70656.hp895423, r := 462448, t := 661016, hrt := by decide, hc1 := Block70656.hc1895423, hpExp := Block70656.hpExp895423, ht := by decide },
  { original := ⟨70823, by norm_num⟩, p := 895457, hp := Block70656.hp895457, r := 161113, t := 474947, hrt := by decide, hc1 := Block70656.hc1895457, hpExp := Block70656.hpExp895457, ht := by decide },
  { original := ⟨70824, by norm_num⟩, p := 895457, hp := Block70656.hp895457, r := 557757, t := 558816, hrt := by decide, hc1 := Block70656.hc1895457, hpExp := Block70656.hpExp895457, ht := by decide },
  { original := ⟨70825, by norm_num⟩, p := 895457, hp := Block70656.hp895457, r := 861020, t := 757151, hrt := by decide, hc1 := Block70656.hc1895457, hpExp := Block70656.hpExp895457, ht := by decide },
  { original := ⟨70826, by norm_num⟩, p := 895463, hp := Block70656.hp895463, r := 312433, t := 523000, hrt := by decide, hc1 := Block70656.hc1895463, hpExp := Block70656.hpExp895463, ht := by decide },
  { original := ⟨70827, by norm_num⟩, p := 895463, hp := Block70656.hp895463, r := 605250, t := 662677, hrt := by decide, hc1 := Block70656.hc1895463, hpExp := Block70656.hpExp895463, ht := by decide },
  { original := ⟨70828, by norm_num⟩, p := 895463, hp := Block70656.hp895463, r := 741111, t := 605249, hrt := by decide, hc1 := Block70656.hc1895463, hpExp := Block70656.hpExp895463, ht := by decide },
  { original := ⟨70829, by norm_num⟩, p := 895469, hp := Block70656.hp895469, r := 257446, t := 511695, hrt := by decide, hc1 := Block70656.hc1895469, hpExp := Block70656.hpExp895469, ht := by decide },
  { original := ⟨70830, by norm_num⟩, p := 895507, hp := Block70656.hp895507, r := 255490, t := 306453, hrt := by decide, hc1 := Block70656.hc1895507, hpExp := Block70656.hpExp895507, ht := by decide },
  { original := ⟨70831, by norm_num⟩, p := 895507, hp := Block70656.hp895507, r := 623802, t := 229135, hrt := by decide, hc1 := Block70656.hc1895507, hpExp := Block70656.hpExp895507, ht := by decide },
  { original := ⟨70832, by norm_num⟩, p := 895507, hp := Block70656.hp895507, r := 783010, t := 359919, hrt := by decide, hc1 := Block70656.hc1895507, hpExp := Block70656.hpExp895507, ht := by decide },
  { original := ⟨70833, by norm_num⟩, p := 895529, hp := Block70656.hp895529, r := 724241, t := 134708, hrt := by decide, hc1 := Block70656.hc1895529, hpExp := Block70656.hpExp895529, ht := by decide },
  { original := ⟨70834, by norm_num⟩, p := 895553, hp := Block70656.hp895553, r := 60952, t := 307457, hrt := by decide, hc1 := Block70656.hc1895553, hpExp := Block70656.hpExp895553, ht := by decide },
  { original := ⟨70835, by norm_num⟩, p := 895571, hp := Block70656.hp895571, r := 770158, t := 161586, hrt := by decide, hc1 := Block70656.hc1895571, hpExp := Block70656.hpExp895571, ht := by decide },
  { original := ⟨70836, by norm_num⟩, p := 895579, hp := Block70656.hp895579, r := 51994, t := 550956, hrt := by decide, hc1 := Block70656.hc1895579, hpExp := Block70656.hpExp895579, ht := by decide },
  { original := ⟨70837, by norm_num⟩, p := 895579, hp := Block70656.hp895579, r := 293092, t := 768830, hrt := by decide, hc1 := Block70656.hc1895579, hpExp := Block70656.hpExp895579, ht := by decide },
  { original := ⟨70838, by norm_num⟩, p := 895579, hp := Block70656.hp895579, r := 840918, t := 471372, hrt := by decide, hc1 := Block70656.hc1895579, hpExp := Block70656.hpExp895579, ht := by decide },
  { original := ⟨70839, by norm_num⟩, p := 895627, hp := Block70656.hp895627, r := 811663, t := 764080, hrt := by decide, hc1 := Block70656.hc1895627, hpExp := Block70656.hpExp895627, ht := by decide },
  { original := ⟨70840, by norm_num⟩, p := 895633, hp := Block70656.hp895633, r := 355349, t := 210362, hrt := by decide, hc1 := Block70656.hc1895633, hpExp := Block70656.hpExp895633, ht := by decide },
  { original := ⟨70841, by norm_num⟩, p := 895649, hp := Block70656.hp895649, r := 530916, t := 633201, hrt := by decide, hc1 := Block70656.hc1895649, hpExp := Block70656.hpExp895649, ht := by decide },
  { original := ⟨70842, by norm_num⟩, p := 895649, hp := Block70656.hp895649, r := 573024, t := 31133, hrt := by decide, hc1 := Block70656.hc1895649, hpExp := Block70656.hpExp895649, ht := by decide },
  { original := ⟨70843, by norm_num⟩, p := 895649, hp := Block70656.hp895649, r := 674808, t := 231315, hrt := by decide, hc1 := Block70656.hc1895649, hpExp := Block70656.hpExp895649, ht := by decide },
  { original := ⟨70844, by norm_num⟩, p := 895651, hp := Block70656.hp895651, r := 317655, t := 182001, hrt := by decide, hc1 := Block70656.hc1895651, hpExp := Block70656.hpExp895651, ht := by decide },
  { original := ⟨70845, by norm_num⟩, p := 895681, hp := Block70656.hp895681, r := 590730, t := 283460, hrt := by decide, hc1 := Block70656.hc1895681, hpExp := Block70656.hpExp895681, ht := by decide },
  { original := ⟨70846, by norm_num⟩, p := 895691, hp := Block70656.hp895691, r := 480129, t := 457265, hrt := by decide, hc1 := Block70656.hc1895691, hpExp := Block70656.hpExp895691, ht := by decide },
  { original := ⟨70847, by norm_num⟩, p := 895709, hp := Block70656.hp895709, r := 683525, t := 198804, hrt := by decide, hc1 := Block70656.hc1895709, hpExp := Block70656.hpExp895709, ht := by decide },
  { original := ⟨70848, by norm_num⟩, p := 895721, hp := Block70656.hp895721, r := 236811, t := 62607, hrt := by decide, hc1 := Block70656.hc1895721, hpExp := Block70656.hpExp895721, ht := by decide },
  { original := ⟨70849, by norm_num⟩, p := 895729, hp := Block70656.hp895729, r := 107057, t := 507532, hrt := by decide, hc1 := Block70656.hc1895729, hpExp := Block70656.hpExp895729, ht := by decide },
  { original := ⟨70850, by norm_num⟩, p := 895757, hp := Block70656.hp895757, r := 786697, t := 289, hrt := by decide, hc1 := Block70656.hc1895757, hpExp := Block70656.hpExp895757, ht := by decide },
  { original := ⟨70851, by norm_num⟩, p := 895771, hp := Block70656.hp895771, r := 789516, t := 368969, hrt := by decide, hc1 := Block70656.hc1895771, hpExp := Block70656.hpExp895771, ht := by decide },
  { original := ⟨70852, by norm_num⟩, p := 895777, hp := Block70656.hp895777, r := 37212, t := 275257, hrt := by decide, hc1 := Block70656.hc1895777, hpExp := Block70656.hpExp895777, ht := by decide },
  { original := ⟨70853, by norm_num⟩, p := 895777, hp := Block70656.hp895777, r := 97769, t := 32679, hrt := by decide, hc1 := Block70656.hc1895777, hpExp := Block70656.hpExp895777, ht := by decide },
  { original := ⟨70854, by norm_num⟩, p := 895777, hp := Block70656.hp895777, r := 583798, t := 587841, hrt := by decide, hc1 := Block70656.hc1895777, hpExp := Block70656.hpExp895777, ht := by decide },
  { original := ⟨70855, by norm_num⟩, p := 895787, hp := Block70656.hp895787, r := 855746, t := 672607, hrt := by decide, hc1 := Block70656.hc1895787, hpExp := Block70656.hpExp895787, ht := by decide },
  { original := ⟨70856, by norm_num⟩, p := 895789, hp := Block70656.hp895789, r := 210226, t := 467506, hrt := by decide, hc1 := Block70656.hc1895789, hpExp := Block70656.hpExp895789, ht := by decide },
  { original := ⟨70857, by norm_num⟩, p := 895799, hp := Block70656.hp895799, r := 160588, t := 859246, hrt := by decide, hc1 := Block70656.hc1895799, hpExp := Block70656.hpExp895799, ht := by decide },
  { original := ⟨70858, by norm_num⟩, p := 895799, hp := Block70656.hp895799, r := 166245, t := 711825, hrt := by decide, hc1 := Block70656.hc1895799, hpExp := Block70656.hpExp895799, ht := by decide },
  { original := ⟨70859, by norm_num⟩, p := 895799, hp := Block70656.hp895799, r := 244805, t := 220527, hrt := by decide, hc1 := Block70656.hc1895799, hpExp := Block70656.hpExp895799, ht := by decide },
  { original := ⟨70860, by norm_num⟩, p := 895841, hp := Block70656.hp895841, r := 645936, t := 625301, hrt := by decide, hc1 := Block70656.hc1895841, hpExp := Block70656.hpExp895841, ht := by decide },
  { original := ⟨70861, by norm_num⟩, p := 895861, hp := Block70656.hp895861, r := 403645, t := 197597, hrt := by decide, hc1 := Block70656.hc1895861, hpExp := Block70656.hpExp895861, ht := by decide },
  { original := ⟨70862, by norm_num⟩, p := 895889, hp := Block70656.hp895889, r := 293661, t := 228811, hrt := by decide, hc1 := Block70656.hc1895889, hpExp := Block70656.hpExp895889, ht := by decide },
  { original := ⟨70863, by norm_num⟩, p := 895913, hp := Block70656.hp895913, r := 795342, t := 15874, hrt := by decide, hc1 := Block70656.hc1895913, hpExp := Block70656.hpExp895913, ht := by decide },
  { original := ⟨70864, by norm_num⟩, p := 895927, hp := Block70656.hp895927, r := 423403, t := 870487, hrt := by decide, hc1 := Block70656.hc1895927, hpExp := Block70656.hpExp895927, ht := by decide },
  { original := ⟨70865, by norm_num⟩, p := 895957, hp := Block70656.hp895957, r := 608747, t := 354621, hrt := by decide, hc1 := Block70656.hc1895957, hpExp := Block70656.hpExp895957, ht := by decide },
  { original := ⟨70866, by norm_num⟩, p := 895987, hp := Block70656.hp895987, r := 875146, t := 395876, hrt := by decide, hc1 := Block70656.hc1895987, hpExp := Block70656.hpExp895987, ht := by decide },
  { original := ⟨70867, by norm_num⟩, p := 896047, hp := Block70656.hp896047, r := 302619, t := 150235, hrt := by decide, hc1 := Block70656.hc1896047, hpExp := Block70656.hpExp896047, ht := by decide },
  { original := ⟨70868, by norm_num⟩, p := 896069, hp := Block70656.hp896069, r := 320426, t := 8626, hrt := by decide, hc1 := Block70656.hc1896069, hpExp := Block70656.hpExp896069, ht := by decide },
  { original := ⟨70869, by norm_num⟩, p := 896069, hp := Block70656.hp896069, r := 674653, t := 94437, hrt := by decide, hc1 := Block70656.hc1896069, hpExp := Block70656.hpExp896069, ht := by decide },
  { original := ⟨70870, by norm_num⟩, p := 896069, hp := Block70656.hp896069, r := 769186, t := 793006, hrt := by decide, hc1 := Block70656.hc1896069, hpExp := Block70656.hpExp896069, ht := by decide },
  { original := ⟨70871, by norm_num⟩, p := 896101, hp := Block70656.hp896101, r := 608522, t := 689008, hrt := by decide, hc1 := Block70656.hc1896101, hpExp := Block70656.hpExp896101, ht := by decide },
  { original := ⟨70872, by norm_num⟩, p := 896111, hp := Block70656.hp896111, r := 28839, t := 589294, hrt := by decide, hc1 := Block70656.hc1896111, hpExp := Block70656.hpExp896111, ht := by decide },
  { original := ⟨70873, by norm_num⟩, p := 896143, hp := Block70656.hp896143, r := 150426, t := 16252, hrt := by decide, hc1 := Block70656.hc1896143, hpExp := Block70656.hpExp896143, ht := by decide },
  { original := ⟨70874, by norm_num⟩, p := 896167, hp := Block70656.hp896167, r := 626677, t := 786769, hrt := by decide, hc1 := Block70656.hc1896167, hpExp := Block70656.hpExp896167, ht := by decide },
  { original := ⟨70875, by norm_num⟩, p := 896191, hp := Block70656.hp896191, r := 629249, t := 272090, hrt := by decide, hc1 := Block70656.hc1896191, hpExp := Block70656.hpExp896191, ht := by decide },
  { original := ⟨70876, by norm_num⟩, p := 896263, hp := Block70656.hp896263, r := 460373, t := 443538, hrt := by decide, hc1 := Block70656.hc1896263, hpExp := Block70656.hpExp896263, ht := by decide },
  { original := ⟨70877, by norm_num⟩, p := 896281, hp := Block70656.hp896281, r := 662399, t := 267642, hrt := by decide, hc1 := Block70656.hc1896281, hpExp := Block70656.hpExp896281, ht := by decide },
  { original := ⟨70878, by norm_num⟩, p := 896293, hp := Block70656.hp896293, r := 744466, t := 172750, hrt := by decide, hc1 := Block70656.hc1896293, hpExp := Block70656.hpExp896293, ht := by decide },
  { original := ⟨70879, by norm_num⟩, p := 896299, hp := Block70656.hp896299, r := 190981, t := 393887, hrt := by decide, hc1 := Block70656.hc1896299, hpExp := Block70656.hpExp896299, ht := by decide },
  { original := ⟨70880, by norm_num⟩, p := 896323, hp := Block70656.hp896323, r := 117162, t := 612974, hrt := by decide, hc1 := Block70656.hc1896323, hpExp := Block70656.hpExp896323, ht := by decide },
  { original := ⟨70881, by norm_num⟩, p := 896323, hp := Block70656.hp896323, r := 389263, t := 700515, hrt := by decide, hc1 := Block70656.hc1896323, hpExp := Block70656.hpExp896323, ht := by decide },
  { original := ⟨70882, by norm_num⟩, p := 896323, hp := Block70656.hp896323, r := 392174, t := 479157, hrt := by decide, hc1 := Block70656.hc1896323, hpExp := Block70656.hpExp896323, ht := by decide },
  { original := ⟨70883, by norm_num⟩, p := 896341, hp := Block70656.hp896341, r := 125771, t := 494731, hrt := by decide, hc1 := Block70656.hc1896341, hpExp := Block70656.hpExp896341, ht := by decide },
  { original := ⟨70884, by norm_num⟩, p := 896341, hp := Block70656.hp896341, r := 160808, t := 210527, hrt := by decide, hc1 := Block70656.hc1896341, hpExp := Block70656.hpExp896341, ht := by decide },
  { original := ⟨70885, by norm_num⟩, p := 896341, hp := Block70656.hp896341, r := 812384, t := 191083, hrt := by decide, hc1 := Block70656.hc1896341, hpExp := Block70656.hpExp896341, ht := by decide },
  { original := ⟨70886, by norm_num⟩, p := 896369, hp := Block70656.hp896369, r := 168540, t := 559092, hrt := by decide, hc1 := Block70656.hc1896369, hpExp := Block70656.hpExp896369, ht := by decide },
  { original := ⟨70887, by norm_num⟩, p := 896417, hp := Block70656.hp896417, r := 7573, t := 839338, hrt := by decide, hc1 := Block70656.hc1896417, hpExp := Block70656.hpExp896417, ht := by decide },
  { original := ⟨70888, by norm_num⟩, p := 896417, hp := Block70656.hp896417, r := 113245, t := 73589, hrt := by decide, hc1 := Block70656.hc1896417, hpExp := Block70656.hpExp896417, ht := by decide },
  { original := ⟨70889, by norm_num⟩, p := 896417, hp := Block70656.hp896417, r := 750995, t := 879907, hrt := by decide, hc1 := Block70656.hc1896417, hpExp := Block70656.hpExp896417, ht := by decide },
  { original := ⟨70890, by norm_num⟩, p := 896443, hp := Block70656.hp896443, r := 297695, t := 451653, hrt := by decide, hc1 := Block70656.hc1896443, hpExp := Block70656.hpExp896443, ht := by decide },
  { original := ⟨70891, by norm_num⟩, p := 896447, hp := Block70656.hp896447, r := 399807, t := 723546, hrt := by decide, hc1 := Block70656.hc1896447, hpExp := Block70656.hpExp896447, ht := by decide },
  { original := ⟨70892, by norm_num⟩, p := 896449, hp := Block70656.hp896449, r := 342879, t := 365907, hrt := by decide, hc1 := Block70656.hc1896449, hpExp := Block70656.hpExp896449, ht := by decide },
  { original := ⟨70893, by norm_num⟩, p := 896449, hp := Block70656.hp896449, r := 587939, t := 784853, hrt := by decide, hc1 := Block70656.hc1896449, hpExp := Block70656.hpExp896449, ht := by decide },
  { original := ⟨70894, by norm_num⟩, p := 896449, hp := Block70656.hp896449, r := 856310, t := 642138, hrt := by decide, hc1 := Block70656.hc1896449, hpExp := Block70656.hpExp896449, ht := by decide },
  { original := ⟨70895, by norm_num⟩, p := 896453, hp := Block70656.hp896453, r := 186917, t := 575013, hrt := by decide, hc1 := Block70656.hc1896453, hpExp := Block70656.hpExp896453, ht := by decide },
  { original := ⟨70896, by norm_num⟩, p := 896453, hp := Block70656.hp896453, r := 686641, t := 786880, hrt := by decide, hc1 := Block70656.hc1896453, hpExp := Block70656.hpExp896453, ht := by decide },
  { original := ⟨70897, by norm_num⟩, p := 896453, hp := Block70656.hp896453, r := 752108, t := 431013, hrt := by decide, hc1 := Block70656.hc1896453, hpExp := Block70656.hpExp896453, ht := by decide },
  { original := ⟨70898, by norm_num⟩, p := 896479, hp := Block70656.hp896479, r := 28314, t := 711513, hrt := by decide, hc1 := Block70656.hc1896479, hpExp := Block70656.hpExp896479, ht := by decide },
  { original := ⟨70899, by norm_num⟩, p := 896479, hp := Block70656.hp896479, r := 758432, t := 62893, hrt := by decide, hc1 := Block70656.hc1896479, hpExp := Block70656.hpExp896479, ht := by decide },
  { original := ⟨70900, by norm_num⟩, p := 896479, hp := Block70656.hp896479, r := 818613, t := 122073, hrt := by decide, hc1 := Block70656.hc1896479, hpExp := Block70656.hpExp896479, ht := by decide },
  { original := ⟨70901, by norm_num⟩, p := 896491, hp := Block70656.hp896491, r := 420157, t := 285701, hrt := by decide, hc1 := Block70656.hc1896491, hpExp := Block70656.hpExp896491, ht := by decide },
  { original := ⟨70902, by norm_num⟩, p := 896509, hp := Block70656.hp896509, r := 628298, t := 808734, hrt := by decide, hc1 := Block70656.hc1896509, hpExp := Block70656.hpExp896509, ht := by decide },
  { original := ⟨70903, by norm_num⟩, p := 896537, hp := Block70656.hp896537, r := 69822, t := 604478, hrt := by decide, hc1 := Block70656.hc1896537, hpExp := Block70656.hpExp896537, ht := by decide },
  { original := ⟨70904, by norm_num⟩, p := 896537, hp := Block70656.hp896537, r := 319276, t := 793545, hrt := by decide, hc1 := Block70656.hc1896537, hpExp := Block70656.hpExp896537, ht := by decide },
  { original := ⟨70905, by norm_num⟩, p := 896537, hp := Block70656.hp896537, r := 738125, t := 395051, hrt := by decide, hc1 := Block70656.hc1896537, hpExp := Block70656.hpExp896537, ht := by decide },
  { original := ⟨70906, by norm_num⟩, p := 896543, hp := Block70656.hp896543, r := 335949, t := 416036, hrt := by decide, hc1 := Block70656.hc1896543, hpExp := Block70656.hpExp896543, ht := by decide },
  { original := ⟨70907, by norm_num⟩, p := 896549, hp := Block70656.hp896549, r := 35972, t := 170237, hrt := by decide, hc1 := Block70656.hc1896549, hpExp := Block70656.hpExp896549, ht := by decide },
  { original := ⟨70908, by norm_num⟩, p := 896549, hp := Block70656.hp896549, r := 206612, t := 854658, hrt := by decide, hc1 := Block70656.hc1896549, hpExp := Block70656.hpExp896549, ht := by decide },
  { original := ⟨70909, by norm_num⟩, p := 896549, hp := Block70656.hp896549, r := 498030, t := 768203, hrt := by decide, hc1 := Block70656.hc1896549, hpExp := Block70656.hpExp896549, ht := by decide },
  { original := ⟨70910, by norm_num⟩, p := 896617, hp := Block70656.hp896617, r := 829355, t := 772518, hrt := by decide, hc1 := Block70656.hc1896617, hpExp := Block70656.hpExp896617, ht := by decide },
  { original := ⟨70911, by norm_num⟩, p := 896647, hp := Block70656.hp896647, r := 284629, t := 481935, hrt := by decide, hc1 := Block70656.hc1896647, hpExp := Block70656.hpExp896647, ht := by decide },
  { original := ⟨70912, by norm_num⟩, p := 896681, hp := Block70656.hp896681, r := 458372, t := 846706, hrt := by decide, hc1 := Block70656.hc1896681, hpExp := Block70656.hpExp896681, ht := by decide },
  { original := ⟨70913, by norm_num⟩, p := 896717, hp := Block70656.hp896717, r := 90327, t := 244653, hrt := by decide, hc1 := Block70656.hc1896717, hpExp := Block70656.hpExp896717, ht := by decide },
  { original := ⟨70914, by norm_num⟩, p := 896719, hp := Block70656.hp896719, r := 780914, t := 802178, hrt := by decide, hc1 := Block70656.hc1896719, hpExp := Block70656.hpExp896719, ht := by decide },
  { original := ⟨70915, by norm_num⟩, p := 896723, hp := Block70656.hp896723, r := 69289, t := 735944, hrt := by decide, hc1 := Block70656.hc1896723, hpExp := Block70656.hpExp896723, ht := by decide },
  { original := ⟨70916, by norm_num⟩, p := 896771, hp := Block70656.hp896771, r := 434395, t := 132157, hrt := by decide, hc1 := Block70656.hc1896771, hpExp := Block70656.hpExp896771, ht := by decide },
  { original := ⟨70917, by norm_num⟩, p := 896783, hp := Block70656.hp896783, r := 847713, t := 50591, hrt := by decide, hc1 := Block70656.hc1896783, hpExp := Block70656.hpExp896783, ht := by decide },
  { original := ⟨70918, by norm_num⟩, p := 896803, hp := Block70656.hp896803, r := 50076, t := 826955, hrt := by decide, hc1 := Block70656.hc1896803, hpExp := Block70656.hpExp896803, ht := by decide },
  { original := ⟨70919, by norm_num⟩, p := 896837, hp := Block70656.hp896837, r := 157725, t := 482149, hrt := by decide, hc1 := Block70656.hc1896837, hpExp := Block70656.hpExp896837, ht := by decide },
  { original := ⟨70920, by norm_num⟩, p := 896867, hp := Block70656.hp896867, r := 435526, t := 594291, hrt := by decide, hc1 := Block70656.hc1896867, hpExp := Block70656.hpExp896867, ht := by decide },
  { original := ⟨70921, by norm_num⟩, p := 896867, hp := Block70656.hp896867, r := 745770, t := 171783, hrt := by decide, hc1 := Block70656.hc1896867, hpExp := Block70656.hpExp896867, ht := by decide },
  { original := ⟨70922, by norm_num⟩, p := 896867, hp := Block70656.hp896867, r := 814171, t := 130793, hrt := by decide, hc1 := Block70656.hc1896867, hpExp := Block70656.hpExp896867, ht := by decide },
  { original := ⟨70923, by norm_num⟩, p := 896879, hp := Block70656.hp896879, r := 91764, t := 654287, hrt := by decide, hc1 := Block70656.hc1896879, hpExp := Block70656.hpExp896879, ht := by decide },
  { original := ⟨70924, by norm_num⟩, p := 896897, hp := Block70656.hp896897, r := 498088, t := 720096, hrt := by decide, hc1 := Block70656.hc1896897, hpExp := Block70656.hpExp896897, ht := by decide },
  { original := ⟨70925, by norm_num⟩, p := 896897, hp := Block70656.hp896897, r := 607353, t := 359524, hrt := by decide, hc1 := Block70656.hc1896897, hpExp := Block70656.hpExp896897, ht := by decide },
  { original := ⟨70926, by norm_num⟩, p := 896897, hp := Block70656.hp896897, r := 674505, t := 714174, hrt := by decide, hc1 := Block70656.hc1896897, hpExp := Block70656.hpExp896897, ht := by decide },
  { original := ⟨70927, by norm_num⟩, p := 896927, hp := Block70656.hp896927, r := 170372, t := 728480, hrt := by decide, hc1 := Block70656.hc1896927, hpExp := Block70656.hpExp896927, ht := by decide },
  { original := ⟨70928, by norm_num⟩, p := 896927, hp := Block70656.hp896927, r := 566704, t := 163262, hrt := by decide, hc1 := Block70656.hc1896927, hpExp := Block70656.hpExp896927, ht := by decide }
]

/-- Actual maximal-order primes indexed by this raw-root block. -/
noncomputable def prime70656 (i : Fin 256) : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  primeOfCert (cert70656 i)

/-- The literal original-column indexing is checked for all entries. -/
theorem cert70656_original : CertSeq 70656 cert70656 := by intro i; fin_cases i <;> rfl

theorem cert70656_rawRoot (i : Fin 256) : rawEval (cert70656 i).p (cert70656 i).r = 0 := by
  exact cert_rawRoot (cert70656 i)

@[simp] theorem prime70656_absNorm (i : Fin 256) :
    (prime70656 i).asIdeal.absNorm = (cert70656 i).p := by
  simp [prime70656]

@[simp] theorem prime70656_inertiaDeg (i : Fin 256) :
    (prime70656 i).asIdeal.inertiaDeg ℤ = 1 := by
  simp [prime70656]

#print axioms Elkies28.K28CompactRoot.RawRoot.cert70656_original
#print axioms Elkies28.K28CompactRoot.RawRoot.cert70656_rawRoot
#print axioms Elkies28.K28CompactRoot.RawRoot.prime70656_absNorm
#print axioms Elkies28.K28CompactRoot.RawRoot.prime70656_inertiaDeg
end
end Elkies28.K28CompactRoot.RawRoot
