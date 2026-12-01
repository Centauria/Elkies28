# Direction B: principal-ideal stability on the ideal side

## Bounded compiled result

`FractionalIdealAction.lean` transports the source `New.BrumerStark.divAct` along the already checked equivalence
`DKSW.IdealDivisorBridge.idealDivisorOffEquiv`. The target is the actual subtype of nonzero fractional ideals away from `T`, not raw `spanSingleton` ideals or a synonym for the ray class group.

For a group `G` with `MulSemiringAction G H` and the source hypothesis `New.BrumerStark.StablePrimes G T`, the file defines:

- `divActOff`: the source action on `New.BrumerStark.divisorsOff H T`;
- `fractionalIdealDivAct`: its transported additive action on `fractionalIdealsOff T`;
- `idealDivisorOff_fractionalIdealDivAct`: exact compatibility of the transported action with the ideal/divisor map.

The per-generator theorem

```lean
fractionalIdealDivAct_mem_principalIdealDivisors T g hI
```

proves that this transported action preserves `principalIdealDivisors H T`. Its proof uses the public source theorem `New.BrumerStark.divAct_mem_principalDivisors`; it does not duplicate the private `LayerClassDuality` proof.

The one- and multiplicative-action identities are checked on actual finite-place divisors. For `CommGroup G`, `fractionalIdealRepresentation` packages these identities as a `ℤ`-linear representation and `fractionalIdealGroupModule` defines the `MonoidAlgebra ℤ G` module explicitly by `Module.compHom` with that representation's `asAlgebraHom`. There is no unrelated inferred group-action instance.

The full-scalar theorem

```lean
principalIdealDivisors_group_smul_mem T r hI
```

then proves `r • I ∈ principalIdealDivisors H T` for every `r : MonoidAlgebra ℤ G` and principal `I`. Finite-support induction uses generator stability and additive/integer closure. Consequently,
`principalSubmoduleOfGroupAction` supplies exactly the previously free `hP` premise of `principalSubmoduleOfStable`. The `Iff.rfl` theorem `mem_principalSubmoduleOfGroupAction` records that its carrier is unchanged.

## Source anchors

- `.scratch/literature/erh-totally-real/lean/New/Congruences/BrumerStark/DivisorAction.lean`, lines 43–56: off-`T` and principal-divisor stability under `StablePrimes`.
- `.scratch/literature/erh-totally-real/lean/New/Congruences/FirstOrder/LayerClassDuality.lean`, lines 351–473: the analogous private comap-stability proof and induced ray-class automorphism. That large module is not imported here.
- `research/elkies28-rank/checks/DKSW/IdealDivisorBridge.lean`, lines 159–196 and 230–243: the existing canonical principal generator and the exact `principalSubmoduleOfStable` premise.

## Rebuild and axioms

From `.ultramath/smx4oslg0/m2`, serial Lean 4.33.1 rebuild:

```sh
ROOT=$(realpath ../../..)
export LEAN_PATH="$ROOT/.ultramath/smx4lvqyz/m1/.build:$ROOT/.ultramath/smx4mikcp/m2/build:$ROOT/.scratch/erh-interface-review:$LEAN_PATH"
lean -o FractionalIdealAction.olean FractionalIdealAction.lean 2>&1 | tee FractionalIdealAction.log
```

The two cache roots provide the previously checked source `DivisorAction` and existing DKSW interfaces. This run rebuilt the new file itself. The final `#print axioms` output in `FractionalIdealAction.log` for all four exported results is exactly `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurs.

## Exact remaining boundary

This is a general source-action lemma. It does not instantiate `layerConjugation`, `twistAutLayerField`, `layerPlacesAbove`, or a literal dyadic base prime, and it does not derive `StablePrimes G T` from a comap-stability hypothesis. That literal layer instantiation remains separate. Commutativity is required only for the group-algebra ring package, not for per-generator principal stability. No annihilation `(9)`, equation `(10)`, Euler reading, Elkies28 rank, or ERH statement is claimed.
