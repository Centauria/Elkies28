# DKSW Lemma 3.12: explicit quadratic GL2 triangularization

## Result

`DKSWLemma312.lean` proves the standard-axiom theorem

`ERH.DKRibet.exists_gl2_conj_of_minpoly_eq_quadratic`.

Let `E` be a field, let `A : Matrix (Fin 2) (Fin 2) E` have
`minpoly E A = X^2 - C c * X + C d`, let `K` be **any commutative** `E`-algebra,
and suppose `u : K` satisfies `u^2 - algebraMap E K c * u + algebraMap E K d = 0`.
The theorem constructs an actual `M : GL (Fin 2) K` satisfying the explicit
matrix identity

```lean
(M⁻¹).val * A.map (algebraMap E K) * M.val =
  !![u, 0; -1, algebraMap E K c - u]
```

This is the lower-triangular conclusion used in DKSW §3.3, Lemma 3.12, with both
roots read explicitly. There is no hypothesis that the quadratic is irreducible,
that `d` is invertible, or that `K` is a field. This extra coefficient-ring
generality is required in the reducible/repeated-root case, where taking an
arbitrary nonzero column and extending it to a vector-space basis would be an
invalid proof.

## Checked argument

1. A scalar endomorphism has minimal polynomial of degree one. Since the given
   polynomial has degree two, `f = A.mulVecLin` is nonscalar. The endomorphism
   center theorem therefore supplies a vector `v` with `v, f v` linearly
   independent, hence a cyclic basis `b = (v,f v)`.
2. Evaluating the minimal polynomial at `v` proves
   `f (f v) = c • f v - d • v`. Consequently `f` has companion matrix
   `C₀ = !![0,-d; 1,c]` in this basis. The basis-change matrix `P` satisfies
   `A*P = P*C₀`, and `Basis.is_basis_iff_det` says that `P.det` is a unit.
3. Unit determinant is preserved by `P.map (algebraMap E K)` via
   `RingHom.map_det`, yielding a genuine matrix unit `PU` over `K`, not merely a
   formal inverse.
4. Set `Q₀ = !![1,u;0,-1]`. Independently of any field hypothesis, `Q₀*Q₀ = 1`.
   Direct evaluation against the companion matrix and the sole root relation
   `u^2-cu+d=0` gives
   `Q₀ * C₀.map φ * Q₀ = !![u,0;-1,φc-u]` where `φ = algebraMap E K`.
   The root relation is not used to divide or cancel anything.
5. Taking `M = PU*QU`, with `QU⁻¹ = QU`, gives the displayed conjugacy.

There are no new axioms, hidden decision procedures, `sorry`, `admit`,
`native_decide`, `opaque` or `unsafe` declarations.

## Verification

The file is compiled by `replay.sh` with Lean `leanprover/lean4:v4.36.0`,
using the pinned Lake `LEAN_PATH`, project elaboration options and the shared
`compile.lock`. The log `build/replay.log` contains exactly one axiom report:

```text
ERH.DKRibet.exists_gl2_conj_of_minpoly_eq_quadratic
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

The replay checks the expected toolchain and dependency revisions, rebuilds
`build/replay.olean`, checks the standard-axiom allowance and forbidden source
constructs, and ends with `DKSW_LEMMA312_REPLAY_OK`. `sources.sha256` records
the delivered source and script.

## Boundary and relation to other work

This is a real local linear-algebra/Galois-filtration component from §3.3. It
does **not** construct Hida–Wiles representations, auxiliary Hilbert point
families, cusp congruences, `StabilizedGlobalInput`, ordinary filtrations across
all required weights, fully marked `hθ`, full-dual Strong Brumer–Stark,
normalized ideal equations, or `DKSWDyadicUnits`. The remaining global
arithmetic inputs must still be produced separately.

An earlier independently discovered cusp-irreducibility simplification is also
retained as `StabilizedIrreducibility.lean` with its original build log. The m7
bounded accepted result already contains the same core and fuller downstream
integration, so it is deliberately **not** claimed as a new contribution here.
The submitted new result is only `DKSWLemma312.lean` and its replay evidence.
