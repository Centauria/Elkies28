import K28LinearFactorNorm
import K28RowSixteen

/-!
Small arithmetic-only replay of the second-row external data pilot.

This file proves the actual scaled algebraic norms and ideal absolute norms;
it does not decode a matrix row or prove a localized whole-row relation.
The raw/keep/datum support JSON remains external discovery until separately
instantiated in the general sparse-row construction.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.RowCertDataPilot

open Elkies28.K28PrimeThree Elkies28.K28LinearFactorNorm

private def a0 : ℤ := -14793034398038
private def b0 : ℤ := 3
private def N0 : ℕ := 2^21 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2 *
  619^1 * 2203^1 * 7193^1 * 7283^1 * 8747^1 * 16607^1 * 25153^1 * 112663^1 *
  256181^1 * 277883^1 * 385141^1 * 570233^1

private def a1 : ℤ := -14792492632496
private def b1 : ℤ := 5
private def N1 : ℕ := 2^21 * 3^1 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^3 *
  67^1 * 139^1 * 433^1 * 577^1 * 1153^1 * 2357^1 * 11719^1 * 26737^1 *
  143629^1 * 170497^1 * 214031^1 * 377963^1 * 638893^1

theorem N0_decimal : N0 =
    18845240886659289236527952644600195671330851540558138237138146904772691066880000000 := by
  norm_num [N0]

theorem N1_decimal : N1 =
    5858777849722217153498372585265173206354709253699123890529952675383704125440000000 := by
  norm_num [N1]

theorem row0_scaledRaw_norm_literal :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a0 b0) = -(N0 : ℤ) := by
  change Algebra.norm ℤ (((a0 * K28Cubic.c1 - b0 * K28Cubic.k : ℤ) :
    𝓞 K28Cubic.K) - (b0 : 𝓞 K28Cubic.K) * theta) = -(N0 : ℤ)
  rw [norm_sub_mul_theta]
  norm_num [a0, b0, N0, linearNorm, K28Cubic.c1, K28Cubic.k,
    K28Cubic.cubA, K28Cubic.cubC]

theorem row0_absNorm_literal :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a0 b0}).absNorm = N0 := by
  rw [Ideal.absNorm_span_singleton, row0_scaledRaw_norm_literal]
  simp

theorem row1_scaledRaw_norm_literal :
    Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a1 b1) = -(N1 : ℤ) := by
  change Algebra.norm ℤ (((a1 * K28Cubic.c1 - b1 * K28Cubic.k : ℤ) :
    𝓞 K28Cubic.K) - (b1 : 𝓞 K28Cubic.K) * theta) = -(N1 : ℤ)
  rw [norm_sub_mul_theta]
  norm_num [a1, b1, N1, linearNorm, K28Cubic.c1, K28Cubic.k,
    K28Cubic.cubA, K28Cubic.cubC]

theorem row1_absNorm_literal :
    (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a1 b1}).absNorm = N1 := by
  rw [Ideal.absNorm_span_singleton, row1_scaledRaw_norm_literal]
  simp

#print sig N0_decimal
#print sig N1_decimal
#print sig row0_scaledRaw_norm_literal
#print sig row0_absNorm_literal
#print sig row1_scaledRaw_norm_literal
#print sig row1_absNorm_literal
#print axioms N0_decimal
#print axioms N1_decimal
#print axioms row0_scaledRaw_norm_literal
#print axioms row0_absNorm_literal
#print axioms row1_scaledRaw_norm_literal
#print axioms row1_absNorm_literal

end Elkies28.RowCertDataPilot
