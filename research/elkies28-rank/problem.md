# Exact target

Pinned source: `google-deepmind/formal-conjectures`, commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, module
`FormalConjectures.Wikipedia.EllipticCurveRank`, line 425.

```lean
theorem rank_elkies28 : finrank ℤ elkies28.Point = 28
```

Required submission adapter:

```lean
theorem OMA.solution : type_of% @EllipticCurveRank.WeierstrassCurve.rank_elkies28 := by
  -- a proof with no sorry, no added axiom and no native_decide
```

`elkies28` is the affine rational Weierstrass curve with
`a₁ = 1`, `a₂ = -1`, `a₃ = 1`,

- `a₄ = -20067762415575526585033208209338542750930230312178956502`;
- `a₆ = 34481611795030556467032985690390720374855944359319180361266008296291939448732243429`.

A refutation must prove the negation of exactly the same proposition. A conditional
proof under GRH or BSD, a proof depending on upstream `sorry` declarations, and a
proof of only the lower bound do not settle the target.
