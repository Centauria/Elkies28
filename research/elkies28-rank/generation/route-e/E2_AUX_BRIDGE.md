# E2 auxiliary Dirichlet and analyticity bridge

## Status

`proof/RouteE/DirichletBridge.lean` is a new, standalone bridge from the Dedekind
and ray-class Dirichlet series to `K28GenerationAnalyticInput`.  The focused check

```text
LEAN_NUM_THREADS=2 lake env lean proof/RouteE/DirichletBridge.lean
```

succeeds.  All retained `assert_axioms_only` checks report exactly
`[propext, Classical.choice, Quot.sound]`.  There are no `sorry`, `admit`, or
`native_decide` declarations.  This file does not prove ERH or claim an
unconditional rank theorem.

## Exact Dirichlet-series identities

For every number field `F` and real `σ > 1`, the file proves

```lean
summable_dirichletTerm_fieldQ F hσ :
  Summable (dirichletTerm (New.vonMangoldtK F) σ)

summable_dirichletTerm_rationalQ hσ :
  Summable (dirichletTerm (fun n => ArithmeticFunction.vonMangoldt n) σ)

fieldQ_eq_dedekind_logDeriv F hσ :
  (fieldQ F σ : ℂ) = 1 / ((σ : ℂ) - 1) - logDeriv (dedekindP F) σ
```

where `dedekindP F = New.entireRayHeckeL F (New.normRayClassChar F 1)`.
The equality on `Re s > 1` is `dedekindP F s = (s - 1) * dedekindZeta F s`.
For a real-valued nonprincipal ray character, `rayRealQ_eq_logDeriv` similarly
identifies the ray Dirichlet sum with `-logDeriv (New.entireRayHeckeL K χ)`.
Its character norm input is discharged in the K28 wrapper by the general
`RayOperations.norm_le_one` theorem.

## The scalar `S` formula (`hS`)

For a totally real field, `xiLogDerivReal_eq_dirichlet` proves, for `σ > 1`,

```text
xiLogDerivReal F σ
 = fieldLogDiscriminant F / 2 + (finrank ℚ F : ℝ) * g σ + P0 σ - fieldQ F σ.
```

The proof uses the completed-xi definition and the exact Gamma identity

```text
logDeriv Gammaℝ s = -log π / 2 + digamma (s / 2) / 2.
```

No analytic continuation of the Dirichlet series is used: the pole-cleared
function `P` supplies the identity on `σ > 1`.  The degree-six specialization is

```lean
xiLogDerivReal_eq_S F logD hdegree hdiscr hσ :
  xiLogDerivReal F σ = S logD (fieldQ F) σ
```

with `finrank ℚ F = 6` and `fieldLogDiscriminant F = 2 * logD`.  For the
quadratic obstruction field, `classQuadraticH_finrank` and
`classQuadraticH_fieldLogDiscriminant` obtain these hypotheses from
`QuadraticObstruction.finrank_eq_two`, K28's degree three, and
`QuadraticObstruction.discr_eq_sq`.  Thus the constructor supplies exactly the
`hS` required by the zero-sum three-point theorem.  `X` is the K value and
`Y = X_H - X_K`; there is no extra factor of two.

## Q numerator and PL real-axis bound

`qCayley_xi_eq_rayDifference` proves the algebraic/analytic identity, for
`σ > 1` and `a > 0`,

```text
qCayley a B X (X_H-X_K)
 = B * dirichletQ (rayDifferenceCoeff K χ) σ
   / ((a+X) * (a+(X_H-X_K))),
```

where `B = (σ-1)/σ`.  The numerator calculation is
`1-B²-B(X_H-X_K) = B*(q_K-q_χ)`, using
`q_H = q_K+q_χ`, `P_H = P_K L`, degree doubling, and discriminant squaring.

Together with the existing `k28_norm_qCayley_ray_tail_le`, this gives
`k28_isBoundedUnder_exp_mul_qCayley_ray`, the exact real-axis boundedness input
to `pl_at_one_of_halfPlane`; it is proved rather than assumed.

The other formerly separate PL hypothesis is also closed.
`differentiableAt_xiLogDeriv_of_ERH` uses analyticity of completed xi and ERH
nonvanishing.  Positivity of `Re X` and `Re(X_H-X_K)` makes both Cayley
 denominators nonzero on `Re s > 1/2`.  Consequently
`diffContOnCl_qCayley_xi_of_ERH` proves `DiffContOnCl` on every
`{s | b < Re s}` with `b > 1/2`, including continuity on the closure.

## Parametric constructor

The final compiled declaration has the following interface (line breaks added):

```lean
def k28GenerationAnalyticInput_of_ERH {T : ℕ}
    (O : QuadraticObstruction T) (hT : 0 < T)
    (B : ℂ → ℂ) (hB : Differentiable ℂ B)
    (hgamma : ∀ s : ℂ, 1 < s.re →
      zetaGammaFactor (K28Backward.classQuadraticH O.κ) s *
          New.entireRayHeckeL K28Cubic.K O.χ s =
        zetaGammaFactor K28Cubic.K s * B s)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (K28Backward.classQuadraticH O.κ))
    (hERHQ : CompletedXiERH ℚ)
    (hreal : ∀ v : New.FinPlace K28Cubic.K, (O.χ v.asIdeal).im = 0) :
    K28GenerationAnalyticInput O
```

It uses the hB0-free
`xiLogDeriv_sub_re_nonneg_of_P_of_ERH'` interface.  In particular, there is no
`B ≠ 0`, no separate `hQdiff`, no separate real-axis boundedness hypothesis, and
no separate `hS`, `fieldQ` summability, or `rationalQ` summability hypothesis.

For this parametric version the remaining external analytic inputs are ERH for
K, H, and Q; an entire completed-gamma quotient `B` with the displayed identity;
and real-valuedness of the obstruction ray character on prime ideals.

The canonical-quotient wrapper discharges `B`, `hB`, and `hgamma` using
`EntireQuotient.entireQuotient`, `differentiable_entireQuotient`, and
`zetaGammaFactor_mul_entireQuotient_of_pos`:

```lean
def k28GenerationAnalyticInput_of_entireQuotient {T : ℕ}
    (O : QuadraticObstruction T) (hT : 0 < T)
    (hERHK : CompletedXiERH K28Cubic.K)
    (hERHH : CompletedXiERH (K28Backward.classQuadraticH O.κ))
    (hERHQ : CompletedXiERH ℚ)
    (hreal : ∀ v : New.FinPlace K28Cubic.K, (O.χ v.asIdeal).im = 0) :
    K28GenerationAnalyticInput O
```

It obtains `hP` from `O.P_eq_mul_L` and entireness of the ray L-function from
`New.differentiable_entireRayHeckeL`.  Thus its only inputs besides `O` and
`hT` are the three ERH hypotheses and `hreal`; callers can discharge the latter
with `O.real_chi`.  It needs no separate `entireQuotient_ne_zero_of_ERH`
hypothesis.  Both constructors compose with
`GenerationTheorem.twoSpan_smallPrimeClasses_501264` without changing that
theorem's statement.
