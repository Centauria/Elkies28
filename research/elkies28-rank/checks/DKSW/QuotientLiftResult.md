# DKSW (9) -> (10): checked integral quotient/lift interface

## Result

Two independently compiling Lean 4.33.1 files implement the generic algebraic
interface requested for direction A.

* `DKSWQuotientLift.lean` defines `MinusRing R c = R / Ideal.span {1+c}` and
  `correction c N = range ((1+c) • -)`.  A class module is `M / P`; its minus
  quotient is `(M/P) / correction c (M/P)`.  The scalar action of
  `MinusRing` exists on that last quotient, **not** on the original module.
* `DKSWC2IntegralLift.lean` gives a nondegenerate integral `Z[C2]` control,
  including a nonzero correction witness and a negative control ruling out a
  compatible direct minus-ring action on the full module.

The retained committed result `DKSW.P9.Audit.p9_main_integral` is imported
from `research/elkies28-rank/checks/DKSW/DKSWP9Audit.lean`.  It is used in
`p9_integral_of_minus_annihilation` and again in `C2Control.concrete_p9`.
Neither its statement nor its name is duplicated or changed.

## Exact interface

For a commutative ring `R`, additive `R`-module `N`, and `c δ : R`,
`minus_annihilation_iff` proves

```
mk δ • mk x = 0  <->  exists a : N, δ • x = (1+c) • a.
```

The left side is in `N / correction c N` with the induced quotient-ring
action.  Thus the equality on the right is genuinely in `N`; `a` is a real
module element, not a rationalized coefficient or a quotient representative
invented after the fact.

For `P : Submodule R M`, `exists_principal_correction_of_minus_annihilation`
takes annihilation in `(M/P)/(1+c)(M/P)` and returns

```
exists z : M, z ∈ P ∧ exists a : M, δ • x = z + (1+c) • a.
```

`minus_annihilation_of_principal_correction` proves the converse.  The two
stages matter: the second lift extracts `a`, while equality in `M/P` supplies
`z ∈ P`.  `p9_integral_of_minus_annihilation` adds hypotheses `c*c=1` and
`(1-c)*δ=ε`, calls the retained p9 theorem, and returns the same `(10)` data
together with

```
ε • x = (1-c) • z    and    ε • x ∈ P.
```

The separate `quotient_one_sub_mul` proves only the quotient-ring equality
`mk ((1-c)*δ) = 2*mk δ`.  It does not assert `(1-c)*δ=2δ` in the full ring.
This is the formal Type distinction between the scaled exponents in (9)/(11)
and their integral lifts.

## Nontrivial C2 control

`R = MonoidAlgebra Z (Multiplicative (ZMod 2))` acts on additive `Z` through
the trivial character, so `cR` acts as the identity and `(1+cR)n=2n`.
The checked statements include:

* `minus_two_ne_zero`: the coefficient `mk 2` is nonzero in `R/(1+cR)`, by
  evaluating at the sign character;
* `minus_generator_ne_zero`: `1` is nonzero in `Z/(1+cR)Z`, since `2*a=1`
  has no integer solution;
* `concrete_h9`: nevertheless `mk 2` annihilates that quotient generator;
* `full_two_smul_one_ne_zero`: `2 • 1` is nonzero in the full module;
* `concrete_h10`: explicitly `2 • 1 = 0 + (1+cR) • 1`, with nonzero lift
  `a=1` and nonzero right side;
* `no_compatible_minus_action_on_int`: no module action of the minus ring on
  the original `Z` can satisfy `mk r • n = r • n`, since `1+cR` would have to
  act both as zero and as multiplication by two;
* `concrete_class_p9_witnesses`: the complete two-stage class wrapper with
  the explicitly abstract choice `P=bot` also typechecks.

This is a finite-minus-quotient control, not an assertion that the original
module is finite.  It demonstrates exactly why quotient annihilation cannot
be read as full-module annihilation.

## Source correspondence and limits

The retained text `.ultramath/smx4g9qm5/m4/sources/dksw.txt`, arXiv
2310.16399v1, printed pp.8--9 (source text around lines 388--460), states
(9) in `Ann_{Z[G]^-}(Cl^T(H)^-)`, then lifts to

```
P^(Theta/2^(n-1)) = (z) a^(1+c)                              (10)
```

and applies `1-c` to get (11).  This development models precisely that
quotient/lift algebra and the committed integral `(10)=>(11)` step.

Still attached to the real arithmetic objects, and **not** proved here:

1. Instantiate `M` by the actual fractional ideals `I^T(H)` coprime to `T`.
2. Instantiate `P` by the actual ray-principal subgroup, with its full
   `Z[G]`-stability and the generator/congruence condition `z ≡ 1 (mod T)`.
3. Prove `a ∈ I^T(H)` and transport the abstract `z : M` back to a genuine
   principal generator, retaining all ray-class `T`-prime filters.
4. Supply DKSW Theorem 2.4's actual Stickelberger annihilation and its integral
   lift `δ`; this file assumes that annihilation as an explicit premise.
5. Produce the field element/unit and all archimedean, valuation, and
   `DKSWDyadicUnits` conditions.

In particular this does not construct `DKRayClass`, does not prove a class
group finiteness theorem, and does not turn the literal DKSW theorem into an
axiom.  No ERH, rank result, or DKSW completion is implied.

## Reproduction and trust boundary

Run `Build.sh` from this directory.  It serializes two small Lean jobs and
uses the retained olean cache under `.scratch/erh-interface-review`; there is
no toolchain installation or full-tree rebuild.

`Generic.build.log` and `C2.build.log` contain all principal `#print axioms`
reports.  Every report is exactly a subset of (indeed, for the principal
results, equal to) `{propext, Classical.choice, Quot.sound}`.  There is no
`sorry`, `admit`, new `axiom`, `opaque`, `native_decide`, or `unsafe` in the
two source files.  The finite sign-character control uses ordinary kernel
`decide` only.
