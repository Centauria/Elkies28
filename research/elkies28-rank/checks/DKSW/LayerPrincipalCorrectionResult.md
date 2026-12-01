# Direction E: real dyadic-layer principal stability and correction

## Checked result

`LayerPrincipalCorrection.lean` instantiates the accepted fractional-ideal and
quotient-lift machinery on the actual objects

- `H = layerField 2 E b`;
- `GAL = RibetLayerGroup 2 E b`;
- `T = layerPlacesAbove 2 E b q`;
- `c = layerConjugation 2 E b`;
- `A = MonoidAlgebra ℤ GAL`.

The scalar action is `fractionalIdealGroupModule`, transported from the source
Galois action on signed divisors. Stability comes from the checked
`stablePrimes_layerPlacesAbove`; no `P = ⊥`, trivial group, alternative unit
subgroup, or replacement module is used. All occurrences of the unit subgroup
in the statements are explicitly `New.BrumerStark.smoothUnits`.

The six new declarations are:

1. `layer_group_smul_mem_principalIdealDivisors` proves unconditionally that
   the full integral group algebra preserves the genuine ray-principal
   fractional ideals coprime to `T`.
2. `layer_fractionalIdealDivAct_principalIdealOff` proves
   `g • principalIdealOff z = principalIdealOff (smoothAct T g z)` through the
   canonical ideal/signed-divisor equivalence and source `divMap_smoothAct`.
3. `layer_principalIdealOff_div` identifies division of smooth units with
   subtraction in the additive model of the multiplicative ideal group.
4. `layer_one_sub_conj_smul_principalIdealOff` proves the exact identity
   `(1 - of c) • (z) = (z / smoothAct T c z)`. In particular, the correction
   is a principal ideal of an element of the original smooth-unit subgroup.
5. `layer_exists_smooth_principal_correction` specializes `(9) => (10)` to the
   real layer: the only arithmetic premise is the literal two-stage
   minus-quotient annihilation `h9`, and the conclusion is
   `δ • P = (z) + (1+c) • a` with `z` an original smooth unit and `a` an actual
   fractional ideal coprime to `T`.
6. `layer_exists_smooth_anticonjugate_principal` adds the integral hypothesis
   `(1-c)δ = ε` and proves both the preceding equation (10) and the explicit
   equation (11)
   `ε • P = principalIdealOff H T (z / smoothAct T c z)`.
   The proof uses the source theorem `layerConj_sq`, not an assumed involution.

Here the additive module notation faithfully represents ideal multiplication:
addition is multiplication of ideals, subtraction is division, and the
group-algebra scalar is the corresponding integral Galois exponent. The second
equation is not merely membership in an abstract stable submodule: its
principal generator and its smoothness are explicit.

## Exact remaining boundary

This is a checked component, **not a proof of DKSW or `DKSWDyadicUnits`**.
The last two theorems retain the actual source `(9)` annihilation as `h9`.
They do not provide normalized Stickelberger elements `δ, ε`, a Fitting ideal
proof, idele/ideal transport, or the away-from-2 equation. No `hfit`, desired
unit, desired valuation conclusion, or endpoint statement is assumed.

The selected `P` in these theorems is any actual fractional ideal coprime to
`T`; the result does not yet identify it with the endpoint's selected prime
orbit. Nor does this direction prove the archimedean, character-reading, or
final endpoint conditions. Those belong downstream of the explicit principal
identity supplied here.

This matches DKSW arXiv:2310.16399v1, printed page 9: equation (10) writes
`P^(Θ/2^(n-1)) = (z) a^(1+c)`, and applying `1-c` gives (11). The new component
closes the concrete ideal/stability/generator portion of that argument on the
project's dyadic layer while leaving the deep annihilation visible.

## Reproduction and trust

Run `replay.sh` from this directory. It:

- verifies the exact source hashes and pinned Lean/Mathlib/DedekindZeta
  revisions;
- excludes `/opt/lean` and `/opt/mathlib` from the library path;
- requires the already-built real `RibetLayerMinus` and `RitterWeissLayer`
  artifacts, without starting any closure build;
- rebuilds all eleven local modules in dependency order under the shared
  compile lock, using only this directory plus the Lake-derived pinned path;
- checks the six expected axiom reports and rejects `sorryAx`, errors, new
  axiom/opaque/unsafe declarations, or direct proof-hole tactics.

`LayerPrincipalCorrection.log` and
`LayerPrincipalCorrection.replay.log` contain the compiler reports. Every new
principal declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound`. `all-sources.sha256` records the exact checked sources.
