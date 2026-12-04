# Certified 28-point half-saturation

## Result and exact scope

`Elkies28.Cert28Saturation.cert28_elkies28_half_saturated_free` proves on the
literal `EllipticCurveRank.WeierstrassCurve.elkies28.Point`:

```lean
∃ q : Fin 28 → elkies28.Point,
  LinearIndependent ℤ q ∧
  ∀ {R}, R + R ∈ Elkies28HalfSat.lat q → R ∈ Elkies28HalfSat.lat q
```

The intermediate `cert28_saturated_free` additionally gives the exact equality
`lat q ⊓ doubleTop E = doubleSub (lat q)` on the short model.  The variable
change `toShortChange_spec` is proved, and `originalCurve.toAffine` is
definitionally the pinned affine curve.

This reuses the already kernel-checked `cert28_valid`: its 28 local additive
characters and invertible F2 matrix give even coefficients in every doubling
relation; the existing coefficient-height descent gives integral independence.
The torsion certificate (`cert28.t = 0`) gives the no-outside-half statement.
No height matrix, GRH, BSD, external axiom, or new computation is introduced.

This is stronger than retaining only `28 ≤ finrank`, but **does not close**
`Module.finrank ℤ elkies28.Point = 28`, final `OMA.solution`, `T.ncard = 26`,
`g_S ≤ 12`, or any norm/factor numerical gap.

## Reproduction and logs

Run from `.ultramath/smx45zphn/m6/`:

```sh
./reproduce.sh
```

It rebuilds the copied, byte-identical `Elkies28F2HalfSaturation_M3` dependency,
then `Cert28Saturation.olean`, then independently imports the result and prints
its statement and axioms.  The three required axiom names, and no others, occur
for every main declaration in `Cert28SaturationAudit.log`.
`SHA256SUMS` records both upstream sources and the new sources.  The successful
explicit build is in `Cert28Saturation.build.log`; the final complete replay is
in `reproduce.stdout` and `Replay.*.log`.
