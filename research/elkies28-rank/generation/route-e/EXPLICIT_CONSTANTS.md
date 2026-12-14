# Route E explicit constants: formalization report

Date: 2026-12-14.

## Deliverable

`proof/RouteE/ExplicitConstants.lean` is self-contained, importing only
`Mathlib` and `K28Audit.AxiomCheck`. It contains no `sorry`, additional axiom,
or analytic zeta-function hypothesis.

The module defines:

- `Elkies28.RouteE.P0 (s : ℝ) := 1 / s + 1 / (s - 1)`;
- `Elkies28.RouteE.realDigamma (x : ℝ) := deriv (Real.log ∘ Real.Gamma) x`;
- `Elkies28.RouteE.g (s : ℝ) := realDigamma (s / 2) / 2 - Real.log Real.pi / 2`.

Using the real derivative avoids a separate complex-real-part identification.
On positive reals, `g` is directly the logarithmic derivative of the real
Gamma_R factor, up to the already-displayed constant `-log π / 2`.

## Proved statements

1. `realDigamma_add_one`: for `0 < x`,
   `realDigamma (x + 1) = realDigamma x + 1 / x`.
2. `realDigamma_le_log`: for `0 < x`, `realDigamma x ≤ Real.log x`.
   The proof applies `Real.convexOn_log_Gamma.deriv_le_slope` on `[x,x+1]`.
3. `P0_eleven_tenths_lt`: `P0 (11 / 10) < 11`.
4. `realDigamma_eleven_twentieths_upper`:
   `realDigamma (11 / 20) ≤ 11 / 20 - 20 / 11`.
5. `one_lt_log_pi`: `1 < Real.log Real.pi`, using `exp 1 < 3 < π`.
6. `g_eleven_tenths_lt_neg_one`: `g (11 / 10) < -1`.
   The intermediate rational bound is `-499/440`, hence certainly below `-1`.
7. `S_one_lt_350`: from
   `logD < 317`, `S11 < logD + 5`, `logD - 40/3 ≤ S32`, and
   `S1 ≤ (45/32) * S11 - (11/32) * S32`, proves `S1 < 350`.
8. `sqrt_lt_708`: for nonnegative `X,Y` with `X + Y < 350`, the PL output
   ```lean
   Real.sqrt T * (1 / ((175 + X) * (175 + Y))) ≤
     1 / 175 + 2 / (175 : ℝ)^2
   ```
   proves `Real.sqrt T < 708`. The proof clears the positive denominator,
   applies AM--GM, and evaluates the final rational arithmetic exactly.

All eight public theorems have `#print sig`, `#print axioms`, and
`assert_axioms_only` checks in the module.

## Verification

The only build command used was the permitted focused command, with two Lean
threads:

```powershell
$env:LEAN_NUM_THREADS = '2'
lake env lean proof/RouteE/ExplicitConstants.lean
```

The final run succeeded. Every `assert_axioms_only` reported exactly the three
permitted axioms:

```text
[propext, Classical.choice, Quot.sound]
```

No unrestricted `lake build` was run. Neither `lakefile.toml` nor
`PROGRESS.md` was edited.

## Remaining interface work

There is no remaining obstacle inside this explicit-constants module. The
following are deliberately outside its scope and remain analytic inputs for
the Route E assembly:

- identifying `S11`, `S32`, and `S1` with the completed-xi logarithmic
  derivatives and supplying their analytic estimates;
- supplying the three-point zero-sum inequality;
- supplying the nonnegative real parts of `X,Y` and the PL inequality used as
  the hypothesis of `sqrt_lt_708`.
