# Universal and raw principal-relation producers (member m6)

## Exact scope

This is a new **global semantic component** for direction 3. It is not a proof
of the complete 92,638-column generation theorem, of all 149,155 literal CSR
relations, or of integral kernel exactness.

`src/K28UniversalPrincipalRelations.lean` proves, for every Dedekind domain
`R` with fraction field `K` and every `x : Kˣ`:

* `principalExponents x` is the finitely supported vector whose value at a
  height-one prime `v` is `FractionalIdeal.count K v (spanSingleton (x : K))`;
* its prime-power product of the actual `classGroupMk` classes is `1`, and it
  belongs to `ker universalPi`;
* an explicit equality of `(x)` with a finitely supported prime-power product
  determines the entire exponent vector
  (`principalExponents_eq_of_factorization`);
* `finiteExponents prime row` embeds a finite row in this universal lattice,
  and `universalPi` restricts exactly to `finitePi prime`;
* `finitePi prime` is equal to the requested conventional map
  `∑ i, (LinearMap.proj i).smulRight (Additive.ofMul (prime i).classGroupMk)`
  (`finitePi_eq_proj`).

`src/K28RawPrincipalRelations.lean` specializes to the genuine
`ClassGroup (𝓞 K28Cubic.K)` and the literal raw model
`alpha = -(theta + k)/c1`:

* every nonzero integer pair `(a,b)` gives a nonzero `rawElement a b = a+b*alpha`;
* its raw fractional principal exponent vector gives an actual ordinary class
  relation;
* `c1 * (a+b*alpha)` is definitionally identified with the accepted integral
  `K28RowSixteen.scaledRaw a b` (`coe_scaledRaw`), and its span is the coercion
  of the genuine integral principal ideal;
* `raw_row_mem_ker_finitePi_of_factorization` turns a full prime-power
  factorization of the literal raw principal ideal into the corresponding row
  relation in any actual finite prime-family presentation.

All checked reports for the main declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

## What remains outside this artifact

1. Direction 2 must finish the literal `prime : Fin 92638 → HeightOneSpectrum
   (𝓞 K28Cubic.K)` and its source-column/injectivity semantics.
2. For every one of the 149,155 rows, one must still prove the numeric equality
   `rawPrincipalExponents a b hab = finiteExponents prime row`, or provide the
   equivalent full principal-ideal prime-power factorization required by
   `raw_row_mem_ker_finitePi_of_factorization`. The external GP/HNF and CSR
   evidence is not a Lean proof of these equalities.
3. No `F2Duality.twoSpan ... = ⊤`, class-number computation, integral
   surjectivity, reverse kernel inclusion, lattice saturation, or integral
   kernel equality is asserted here.

A separate Python input audit found 149,155 coefficient pairs, no `(0,0)`
pair, 133,640 nonscalar rows and 15,515 scalar rows. That audit is supporting
data only; it is not imported as a Lean assumption or a matrix certificate.

## Replay

Run `bash replay.sh` from this member directory. It uses the pinned Lean
4.36.0 toolchain through elan, obtains exactly 14 `LEAN_PATH` entries from
`.scratch/dk-sw-layer-36/source`, checks source and dependency hashes, copies
both sources to a fresh output directory, and compiles serially with `-j1`,
private `-o`, and external `flock 9` on the shared compile lock. Adopted K28
and Mathlib caches are dependencies, not freshly rebuilt upstream results.

Use `REPLAY_OUT=/path/inside/m6/new-output` for another independent run; an
existing status file is rejected to prevent stale success reuse. See
`VERIFICATION.md`, `verification/status.tsv`, `verification/axioms.json`, and
the original logs under `verification/logs/`.
