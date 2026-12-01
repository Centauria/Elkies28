# Independent audit of the retained DKSW p.9 candidate

## Result

**The retained file compiles, but `p9_main` is not a source-faithful integral vertical slice.** It is a valid algebraic statement in a rationalized module. Its actual hypotheses exclude both a nonzero finite class group and the infinite-cyclic additive group, so they cannot be instantiated by the ideal/class-group objects named in its comments. This is a type/interface obstruction, not a counterexample to the paper's algebra.

The audit supplies a checked integral replacement over the full coefficient ring. All results use only the standard Lean axioms; no `sorry`, new axiom, `opaque`, or `native_decide` occurs.

## Primary-source check

In `sources/dksw.txt` from swarm `smx4g9qm5/m4`:

- Lines 184–192 define `Z[G]^- = Z[G]/(1+c)` and `M^- = M/(1+c)M`.
- Lines 380–390 state (9) as membership of `Theta/2^(n-1)` in `Ann_{Z[G]^-}(Cl^T(H)^-)`. Thus the scaled exponent is already an element of an **integral** minus ring.
- Lines 449–460 state (10), apply `1-c`, and obtain (11).
- Lines 461–464 require the off-`p` unit/valuation assertion, the character identity, the `T`-congruence, and separately treat `n=1`.

Retained `DKSWP9MinusPart.lean`, lines 169–217, instead assumes `[Algebra Q A]` and `[Module A V]`. It documents that denominators are rational, but the formal consequence is stronger than a disclaimer about coercions: the intended additive groups do not support that module interface.

## Checked obstruction

Artifact: `.ultramath/smx4jco4v/m3/DKSWP9Audit.lean`.

Under the retained hypotheses, `finite_element_eq_zero` proves `v=0` for every `v` in a finite `V`, and `finite_subsingleton` proves `Subsingleton V`. The proof restricts scalars along `algebraMap Q A`, then combines divisibility over `Q` with finite additive order. Therefore a finite ray-class group or its minus quotient becomes trivial in this interface.

Independently, `no_rational_module_on_int` proves that there is no `Module Q Int` structure: a half of `1` would be an integer whose double is `1`. `no_qAlgebra_module_on_int` transports this obstruction through the same restriction of scalars. Thus the comments cannot instantiate `V` by an infinite-cyclic ideal/divisor group either. Tensoring the ideal group with `Q` would give a different, rationalized statement, not literal (10)–(11).

The retained original and the audit compile logs show `p9_main` and these controls depend only on `[propext, Classical.choice, Quot.sound]`.

## Checked integral replacement and quotient boundary

`p9_main_integral` proves, for an ordinary ring `A` and `A`-module `V`,

```
  c*c = 1  ->  (1-c)*delta = epsilon  ->
  delta • x = z + (1+c) • y  ->
  epsilon • x = (1-c) • z.
```

`p9_main_integral_apply` chooses `epsilon = (1-c)*delta`. These depend only on `[propext]`.

The source-faithful reading is important: `A` here is the **full** integral coefficient ring acting on the ideal group; `delta` and `epsilon` are integral lifts. In `Z[G]^-`, `minus_mul_eq_two_mul` identifies the class of `(1-c)delta` with `2delta`. That equality need not hold between lifts in the full ring. Also, replacing the acting ring on the ideal group by `Z[G]^-` would make `(1+c) • y=0`, deleting the correction term in (10). A quotient/lift dictionary is therefore still required; the replacement does not pretend that the minus quotient acts directly on fractional ideals.

## Unit helpers and literal `DyadicUnitStatement`

The two retained shape lemmas are correct at their stated generic types:

- `norm_mul_star_inv` proves the archimedean ratio has norm `1`, assuming nonzero `w`. An arithmetic application still needs `u=z/(c z)`, nonvanishing under each embedding, and compatibility `phi(cz)=star(phi z)`.
- `star_unit_sub_one_mem` proves the `T`-congruence for a ring unit and an invariant ideal. Applying it to `z:H*` requires a `T`-local ring/unit construction and transport from ideal membership to the valuation inequality. Taking `z:O_H*` would be an extra global-unit hypothesis; no such restriction appears in DKSW.

The literal statement (`.scratch/literature/erh-totally-real/lean/New/LiteratureInputs/DyadicUnitStatement.lean`, lines 52–60) additionally requires all finite-place valuations away from `p`, all complex embeddings, the full inverse-orbit character sum with `layerEulerReading`, and the local `T` valuation bound. None of these object-level bridges occurs in the retained file. In particular, its archimedean helper does not establish the finite off-`p` valuations, and no character-`L`-value statement is attempted. `DyadicUnitAdapter.lean`, lines 37–39, obtains those orbit data via `exists_unit_with_original_orbit_coefficients`; the retained candidate provides no input to that constructor.

## Reproduction and explicit boundary

All work is local under `.ultramath/smx4jco4v/m3/`:

- `DKSWP9MinusPart.lean`: byte-identical copy of the retained file.
- `retained-build.log`: successful direct compile and standard-axiom report.
- `DKSWP9Audit.lean`: obstruction controls and integral replacement.
- `audit-build.log`: successful audit compile and `#print axioms` evidence.
- `DKSWP9MinusPart.olean`: local import artifact for reproduction.

Reproduction command from the member directory:

```
LEAN_PATH="$PWD:$LEAN_PATH" lean DKSWP9Audit.lean
```

The next minimal arithmetic component is the typed `Z[G] -> Z[G]^-` quotient/lift interface that turns the annihilation (9) into a genuine ideal-group equation (10), including the ray-class `z,a` witnesses. The present audit does **not** construct number fields, ideals, units, orbit valuations, or character values, and does not prove Theorem 1.1, `DKSWDyadicUnits`, the adapter endpoint, or any root conjecture.
