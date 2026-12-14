# Route E3 special-prime handoff (task-22)

## Delivered Lean modules

- `proof/RouteE/Cert/Shared.lean`
- `proof/RouteE/Cert/Specials.lean`

No existing Route E source, `lakefile`, Git state, or certificate data was changed.
The modules were checked directly, without starting a second root `lake build`:

```powershell
$env:LEAN_NUM_THREADS='2'
lake env lean -o .lake/build/lib/lean/RouteE/Cert/Shared.olean proof/RouteE/Cert/Shared.lean
lake env lean -o .lake/build/lib/lean/RouteE/Cert/Specials.olean proof/RouteE/Cert/Specials.lean
```

Both commands exited 0. `Shared.olean` is 216736 bytes and `Specials.olean` is
454512 bytes. Remaining messages are deprecation/style linter warnings only.

## Shared proof-producing helpers

Namespace: `Elkies28.RouteE`.

- `root_unique_of_qdisc_euler` (`Shared.lean:22`): if `r` is a root and the
  quadratic-complement discriminant has Euler value `-1`, every other root
  equals `r`.
- `euler_of_powMod` (`Shared.lean:43`): turns the natural-number kernel check
  `powMod p d (p / 2) = p - 1` into the corresponding `ZMod p` Euler equation.

Both pass `assert_axioms_only`, using only `propext`, `Classical.choice`, and
`Quot.sound`. The file documents that the zero-root Frobenius consumer needs
the inverse `U` of `X^p-X`, not the reduced Frobenius remainder itself.

## Special prime covers

Namespace: `Elkies28.RouteE.Cert.Specials`. The following exact exports are
available for `CoverSpecial00` and `CoverSpecial01`:

```lean
cover_2     : PrimeCover 2
cover_3     : PrimeCover 3
cover_5     : PrimeCover 5
cover_7     : PrimeCover 7
cover_11    : PrimeCover 11
cover_13    : PrimeCover 13
cover_17    : PrimeCover 17
cover_19    : PrimeCover 19
cover_48463 : PrimeCover 48463
```

They are at `Specials.lean:419`, `:435`, `:454`, `:474`, `:493`, `:512`,
`:530`, `:546`, and `:563`, respectively. All nine have `#print sig` output of
the stated form and pass `assert_axioms_only`; none depends on `sorryAx` or any
project-specific axiom. Only `propext`, `Classical.choice`, and `Quot.sound`
occur.

The retained matches are:

| p | retained indices | treatment |
|---|---:|---|
| 2 | 0, 1 | two genuine degree-one primes |
| 3 | 2, 3, 4 | three degree-one primes |
| 5 | 5, 6, 7 | three degree-one primes |
| 7 | 8 | the other fibre member has inertia degree 2 |
| 11 | 9 | the other fibre member has inertia degree 2 |
| 13 | 10 | the other fibre member has inertia degree 2 |
| 17 | 11, 12 | repeated and simple degree-one primes |
| 19 | 13, 14 | simple and repeated degree-one primes |
| 48463 | 4899, 4900 | repeated and simple degree-one primes |

`liesOver_span_of_absNorm_prime` and
`mem_primesOver_of_absNorm_prime` (`Specials.lean:34`, `:47`) derive fibre
membership from `v.asIdeal.absNorm = p`.
`inertiaDeg_eq_one_of_absNorm_prime` (`:54`) uses
`Ideal.natAbs_pow_inertiaDeg` and prime-base injectivity to exclude the
inertia-two cases. `ordinaryClass_eq_of_mem_rawData` (`:66`) uses the real raw
lookup theorem and `FullData.keep`; indices below 41782 use the retained-prefix
theorem, while 4899/4900 use their explicit `C024` membership proofs.

For 2, 3, 5, 17, 19, and 48463, the exhaustive fibres are reconstructed from
existing `Nat.card (primesOver ...)` theorems, Kummer--Dedekind distinctness,
and the explicit special columns (`Specials.lean:249-407`). For 7, 11, and 13,
the existing pair-exhaustion and `vTwo_inertia` theorems are used directly.
Thus these are genuine Lean proofs over the actual height-one spectrum, not
assertions imported from the external certificate audit.
