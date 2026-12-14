# Short-class corrected cover

## Scope

Workspace: `D:\Spaces\Lean\Elkies28-line1`, branch
`local/k28-ab-localized-mod2`. This component connects the 22 short ideal
corrections to Dirichlet's actual unit square cover. It is not a proof of global
class-group generation or the original Elkies rank theorem.

## Exact mathematical boundary

The input `shortClassSquareCover` supplies, for a fractional ideal `J` of order
two in the ordinary ideal-class group, coefficients `c : Fin 22 → ZMod 2` and a
fractional ideal `Q` with

```text
[J] = [binaryIdeal shortIdeal c] [Q]^2.
```

For this decomposition the module proves that
`shortCorrectedIdeal J Q c = J / (binaryIdeal shortIdeal c * Q^2)` has trivial
class and extracts a genuine principal-generator witness.
`exists_shortCorrectedIdeal_principal_of_classCharacter` applies this to the
actual Kummer half-ideal correction; the cover remains a visible hypothesis.

This alone is **not** enough to express the radicand by a ring unit. Indeed
`[J / B_c] = [Q]^2`, and that square class need not be trivial. The later
formula explicitly additionally requires

```text
q : Kˣ,  toPrincipalIdeal (𝓞 K) K q = Q².
```

Under that independent input, the actual ring-unit/field-square correction and
Dirichlet's unconditional rank-two fundamental-system cover give

```text
a = binaryElement shortUnit c * F(U_e) * w²,
```

where `U_e` is the binary product in the three-coordinate
`rankTwoSignedFundSystem K K28_units_rank_eq_two`, including the sign
coordinate. The field element `a : Kˣ` is not being called an S-unit, and
`shortZ` is not confused with a field-unit object. No explicit concrete pair of
fundamental units, unit-index or regulator computation is assumed.

The main theorem is
`Elkies28.K28ShortClassCorrectedCover.exists_short_dirichlet_formula_of_principal_sq`.
It has inputs `ha`, `hclass`, `q`, `hQ` exactly as above; it does not eliminate
those inputs by the weak square-cover assumption.

## Verified results

Lead replay of the current source used the actual command

```text
lake env lean -j1 proof/K28ShortClassCorrectedCover.lean
```

Writing local OLEans/ILean produced `SHORT_CLASS_LEAD_RC=0` and
`research/elkies28-rank/generation/short-class-corrected-cover/lead-replay.stdout.log`.
Source SHA256:

```text
F37420ADE51FD95AFD8277B1E36A3E8288A97966F5D7006E8CFCDF275E76C74B
```

The subsequent registered `lake build K28ShortClassCorrectedCover:leanArts`
returned `SHORT_CLASS_REGISTERED_RC=0` in 161995.1503 ms, with unchanged
source SHA256. `registered.stdout.log` ends with
`Build completed successfully (33299 jobs)` and repeats all eight assertions.

All eight `assert_axioms_only` declarations use only `propext`,
`Classical.choice`, and `Quot.sound`. In particular, there is no `sorry`,
`native_decide`, ordinary-generation axiom, class-number hypothesis, or matrix
kernel assertion hidden under the class-corrected cover terminology.

## Implementation notes

The two initially missing parts were the actual `K28Cubic.K` embedding into the
absolute closure (implemented by `local instance : Algebra K New.Ω`) and the
last commutative-unit algebra step. The latter is isolated in the small
read-only `AlgebraProbe.lean`; the final proof uses explicit association and
`U * (U²)⁻¹ = U⁻¹`. Earlier attempts 1–2 and intermediate lead replay failures
are retained locally as diagnostics. They are not successful verification
records and are not committed as replay `.txt` files.

This is a conditional class/unit correction theorem. Global short-class
coverage, the required principal-square witness, complete localized row
relations, zero evaluation defect, and the original rank theorem remain open.
