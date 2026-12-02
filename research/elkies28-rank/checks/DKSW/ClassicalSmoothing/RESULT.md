# Classical Jacobi orbit smoothing and its exact Euler factor

## Outcome

Two new Lean modules construct an explicit one-prime-smoothed Jacobi unit in
the actual rational cyclotomic field and prove its local and analytic
properties. This advances the classical `F = Q, n = 1` boundary beyond R46:
R46 supplied the Artin/Bernoulli/Jacobi dictionary, while this development
produces a unit with a literal finite-place smoothing congruence and identifies
the additional inverse-character Euler factor.

It is not a general DKSW proof, an ERH/rank result, or a proof of
`ERHLiteratureInputs.DKSWDyadicUnits`.

## The arithmetic producer

For `J : Q/Z -> Ωˣ` (written additively), `ClassicalSmoothing.lean` defines

```lean
smoothedJacobi q J x = ∑ b : ZMod q, (J x - J (x + ofZMod q b))
```

and hence, multiplicatively,

```text
U = ∏ b mod q, J(x) / J(x + b/q).
```

Assuming `IsJacobiFamily p B c (q * M) J` and `M • x = 0`, the new
`smoothedJacobiRationalCyclotomicUnit hJ hx` is a genuine element of
`(rationalCyclotomicField M)ˣ`. It is not an abstract module element or a unit
hypothesis renamed as a producer.

### Galois descent without a root-of-unity correction

`galUnitsRep_smoothedJacobi_eq` proves, for the natural representative of the
cyclotomic character modulo `q * M`,

```text
σ U(x) = U(a • x).
```

The proof uses multiplicativity of the Jacobi family and reindexes the entire
`ZMod q` sum by `AddAut.mulLeft` of the cyclotomic-character unit. In particular,
`galUnitsRep_smoothedJacobi` and
`smoothedJacobi_mem_rationalCyclotomicField` prove descent to `Q(μ_M)` directly.
The distribution relation up to a root of unity is not used, so no unproved
claim killing that root modulo `q` is needed.

### Exact orders and normalized orbit formula

`ordRat_smoothedJacobi` applies the actual `sum_floorDiff` distribution identity
to obtain

```text
ordRat_Q B U(x) = q * floorDiff c x - floorDiff c (q • x).
```

`exists_cyclotomicChar_ordRat_smoothedJacobi_eq` gives the same formula at every
closure place above `p`, using one shared Galois translate `a` for the whole
orbit. The descended theorem
`neg_log_valuation_smoothedJacobiRationalCyclotomicUnit` proves the literal
finite-place normalized identity

```text
-(w.valuation U).log = q * floorDiff c (a • x)
                           - floorDiff c (q • (a • x))
```

under the same complete-splitting data `p ≡ 1 [MOD M]`, `A.valuation M = 1`,
and `c.Coprime q` used in the expanded signature.

### Local unit conditions

The following are proved for the same constructed unit:

* `norm_smoothedJacobiRationalCyclotomicUnit`: every complex embedding has
  norm one;
* `valuation_smoothedJacobiRationalCyclotomicUnit_eq_one`: at a finite place
  whose ambient closure place has `A.valuation p = 1`, the unit valuation is
  one;
* `smoothedJacobi_mem_principalUnits` and the descended
  `valuation_smoothedJacobiRationalCyclotomicUnit_sub_one_lt_one`: if `q` is
  prime, `q ∣ p - 1`, and `A.valuation q < 1`, then for every finite place `w`
  below `A`,

  ```text
  w.valuation (Q(μ_M)) (U - 1) < 1.
  ```

  This is the literal local congruence, transferred using the actual
  `IsPlaceOver.isEquiv.lt_one_iff_lt_one`, not an ambient congruence asserted in
  place of the finite-place condition.

## Analytic orientation and R46

`ClassicalSmoothingAnalytic.lean` proves the reindexing identity
`sum_mul_floorDiff_nsmul_ofZMod_eq_inv_mul`. Multiplication by `q` on the
residue index contributes `(χ q)⁻¹`, rather than `χ q`.

Consequently `sum_mul_smoothed_floorDiff_ofZMod` equates the finite sum attached
to `q*d(a)-d(q*a)` with `(q - (χ q)⁻¹)` times the original Jacobi sum. The final
`sum_mul_smoothed_floorDiff_eq_euler_mul_depletedCyclotomicArtinL` combines this
with R46, for nontrivial odd `ψ`, `q.Coprime M`, and `c.Coprime M`:

```text
∑ a, χ(a) (q*d(a)-d(q*a))
  = -2 * (q - χ(q)⁻¹) * (c - χ(c)⁻¹)
      * depletedCyclotomicArtinL ψ 0.
```

Here `χ = cyclotomicDirichletCharacter ψ`, and the Artin value retains R46's
complete depletion at the chosen, possibly imprimitive modulus. No undepleted
primitive/imprimitive comparison or forward/inverse interchange is introduced.

## Sources and verification

New sources:

* `ClassicalSmoothing.lean`
* `ClassicalSmoothingAnalytic.lean`
* `Inspect.lean` (five fully explicit signatures)
* `replay.sh`

The files `ClassicalJacobiOrbit.lean`, `ClassicalRationalCyclotomic.lean`, and
the three `ClassicalCyclotomicArtin*.lean` files are byte-identical copies of
the accepted components; they are dependencies, not claimed as new results.
The six accepted analytic R31/R34/R35 prerequisites are compiled directly from
`research/elkies28-rank/checks/DKSW/ClassicalJacobi`.

Run from this directory:

```sh
bash replay.sh
```

The final clean replay took about 14 minutes, including lock contention. It
used Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), source revision
`4bac00caf914ee4a5d303a1074c18836d320cefb`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`. Every compilation used the pinned
source tree, `-R` on its source root, and
`.scratch/dk-sw-layer-36/compile.lock` through `flock`.

The final run rebuilt all 14 required modules from source and did not put an
accepted R46 object directory on its `LEAN_PATH`. (An earlier development-only
run used the accepted R46 cache and is named `*.cached-deps.log`; it is not the
verification claim.) `Replay.log` and `replay-run.stdout.log` end with:

```text
M2_REPLAY_OK: 14 modules; 61 standard-only axiom reports; five expanded signatures.
```

All 61 reports, including every new public definition/helper, contain only
`propext`, `Classical.choice`, and `Quot.sound`. The source audit rejects
sorry/admit, custom axioms, native_decide, opaque, and unsafe. Individual logs
are in `replay-logs/`; object files are in `replay-build/`; exact source hashes
are in `ReplaySources.sha256`.

## Remaining scope

This is a full cyclotomic-field smoothing component, not the final classical
Brumer–Stark endpoint. In particular:

* The character sum is the explicit `ZMod M` formula above; it is not yet
  identified with the selected-prime sum and `layerEulerReading` in the general
  project statement.
* Descent from the full rational cyclotomic field to an arbitrary prescribed CM
  subextension, and the remaining field/orbit identifications, are not supplied.
* The formula retains the Jacobi parameter factor `c - χ(c)⁻¹` as well as the
  new `q - χ(q)⁻¹` factor. It is not misrepresented as eliminating that former
  factor or as a proof of a prescribed singleton-`T` endpoint.
* No covariant Fitting member, full-dual statement, `hfit`/`hδ`, `h₂`/`haw`, or
  `DKSWDyadicUnits` conclusion is claimed.
