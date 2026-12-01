# Direction A: smooth-unit quotient transport

`SmoothUnitQuotient.lean` imports the actual `New.Congruences.BrumerStark.SelmerAction` and adds three lemmas.

For `σ : RingAut H`, `z : Hˣ`, `hz : z ∈ smoothUnits H T`, and the explicit hypothesis

```
hT : ∀ w ∈ T, primeAct σ⁻¹ w ∈ T
```

the file proves:

* `div_unitAct_mem_smoothUnits_of_stable`: `z / unitAct σ z ∈ smoothUnits H T`;
* `valuation_div_aut_sub_one_lt_one`: for every `w ∈ T`,
  `w.valuation H ((z : H) / σ (z : H) - 1) < 1`;
* the same conclusion with the quotient retained as the nonzero unit `z / unitAct σ z`.

The proof uses `valuation_primeAct` at `primeAct σ⁻¹ w`, then multiplication/inverse closure of the source subgroup. It does **not** use global integral-unit assumptions, a valuation rule for arbitrary quotients, or any off-`T` assertion.

## Scope and remaining arithmetic input

The premise `hT` is not proved for a literal dyadic base prime `q`; it must come from the actual layer automorphism and the set of primes above `q`. This theorem intentionally does not manufacture that stability from conjugation alone. It also says nothing about valuations away from `T`, archimedean absolute values, DKSW Theorem 1.1/2.4, or `layerEulerReading`.

## Local replay

From the repository root (serial, one Lean process), place outputs under this member directory:

```sh
M=.ultramath/smx4mikcp/m1
SRC=.scratch/literature/erh-totally-real/lean
mkdir -p "$M/build/New/Congruences/BrumerStark"
export LEAN_PATH="$PWD/$M/build:$PWD/$SRC:$LEAN_PATH"
(
  cd "$SRC"
  lean -o "$OLDPWD/$M/build/New/Congruences/BrumerStark/SelmerModule.olean" \
    New/Congruences/BrumerStark/SelmerModule.lean
  lean -o "$OLDPWD/$M/build/New/Congruences/BrumerStark/SelmerAction.olean" \
    New/Congruences/BrumerStark/SelmerAction.lean
)
lean -o "$M/build/SmoothUnitQuotient.olean" "$M/SmoothUnitQuotient.lean"
```

The checked run is recorded in `build/SmoothUnitQuotient.log`. All three `#print axioms` commands reported exactly `propext`, `Classical.choice`, and `Quot.sound`.
