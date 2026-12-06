# K28 analytic class-number reduction (direction F)

## Outcome and scope

The new module `src/K28AnalyticClassNumber.lean` is fully proved and compiles
under the required pinned Lean 4.36.0 environment. Its ten principal
declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

This is an exact analytic reduction, **not an exact K28 class-number
computation**. It does not prove ordinary generation, any raw-row relation,
integral surjectivity, or integral kernel exactness. No PARI/GP result or
numerical class-number value is used.

## What is proved

Using the accepted totally-real signature, the actual maximal-order
discriminant, and oddness of the field degree, the module proves torsion order
2 and specializes Mathlib's genuine Dedekind-zeta residue formula to

```text
dedekindZeta_residue K =
  (4 * regulator K * classNumber K) / sqrt(Dfield).
```

Here `Dfield` is not merely the discriminant of the polynomial model: it is
rewritten with the accepted theorem
`Elkies28.K28MaximalOrder.Dfield_eq_numberField_discr`.
The module then proves the equivalent division-free and quotient forms

```text
4 * regulator K * classNumber K = dedekindZeta_residue K * sqrt(Dfield)
classNumber K = (dedekindZeta_residue K * sqrt(Dfield)) / (4 * regulator K)
```

with casts to the reals as shown in the raw signatures in
`verification/final/logs/K28AnalyticClassNumber.log`.

For every natural `B`, it proves the exact equivalence

```text
classNumber K < B  <->  residue(K) * sqrt(Dfield) < 4 * B * regulator K.
```

In particular, `classNumber_lt_two_pow_22_iff_analytic` states the literal
analytic equivalent of the old `h < 2^22` input; it does not assert that input.

The exact rounding theorem is more relevant to integral exactness. If

```text
4 * n * regulator K <= residue(K) * sqrt(Dfield)
residue(K) * sqrt(Dfield) < 4 * (n + 1) * regulator K,
```

then `classNumber_eq_of_analytic_mem_Ico` concludes `classNumber K = n`.
The companion theorem concludes the same integer equality for

```lean
Nat.card (Additive (ClassGroup (𝓞 K28Cubic.K)))
```

which is separately proved equal to Mathlib's `NumberField.classNumber`.
Thus an independently checked analytic interval can directly supply the true
class-cardinality input to the existing integral-kernel criterion. The
interval premises concern only residue, discriminant, and regulator; no class
number or exactness premise is hidden in the statements.

## Missing mathematical input

No rigorous numerical or algebraic evaluation of the Dedekind residue or the
K28 regulator is present in this module. Consequently no integer `n` is
produced and no exact class number is claimed. A full route still needs:

1. a certified residue interval (for example from a genuine analytic
   `L`-value calculation, not an unverified numerical margin); and
2. a regulator evaluation, or a full-rank family of units with a rigorous
   unit-index/saturation certificate.

The earlier repository global-unit probe failed before returning BNF/unit
candidates, as documented in `checks/GlobalUnitSearch/README.md`. A supporting
scan of `FullMatrix/data/RelationInput.txt` found no nonzero-`b` row whose
absolute norm numerator and denominator agree; this is only a data observation
and is not used by any Lean declaration or as a proof about all units.

The old h/class-index interfaces alone do not remove these inputs. Likewise,
knowing an `F2` nullity does not determine the real residue, the regulator, or
the true class number.

## Verification

The final clean replay was run on 2026-12-06 with the required toolchain,
serial `-j1`, private output paths, and external `flock 9` on the shared
compile lock. Results:

```text
2026-12-06T17:39:21Z  2026-12-06T17:40:02Z  TotalRealK28             0  41
2026-12-06T17:40:02Z  2026-12-06T17:40:09Z  K28AnalyticClassNumber   0   7
AXIOMS_OK: 10 principal declarations, standard-only
```

The quoted elapsed seconds and real UTC endpoints are preserved verbatim in
`verification/final/status.tsv`. The replay freshly compiles both source
modules and checks all ten raw axiom reports; it does not infer success from an
existing `.olean`.

Only the previously accepted 13-module maximal-order cache is adopted rather
than rebuilt. `DEPENDENCY_OLEANS.sha256` pins every adopted `.olean`, and the
replay verifies those hashes before elaboration. All other modules are
recompiled from source in a fresh output directory. `DEPENDENCIES.txt`
distinguishes adopted artifacts from fresh work and records their provenance.
The 14-entry pinned `LEAN_PATH`, Lean commit, repository commit, UTC interval,
source hashes, expanded signatures, and raw compiler/axiom logs are under
`verification/final/`.

To run another clean replay from this member directory, choose a new output
path:

```sh
REPLAY_OUT="$PWD/fresh-replay-v2" bash replay.sh
```

`Receipt.sha256` covers the final source, replay material, manifests, status,
environment, hash checks, axiom report, and raw logs. It is generated only
after the replay finishes, so it does not hash an evolving status stream.
