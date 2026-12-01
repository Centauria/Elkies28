# Checked C2 orbit result for the local DKSW p9 slice

## Deliverable and build

`DKSWC2Orbit.lean` is a single standalone Lean file. Its first 356 lines are a verbatim copy of the retained `research/elkies28-rank/checks/DKSW/DKSWP9MinusPart.lean`; the new development begins at line 358. I verified the prefix with `cmp`.

From `.ultramath/smx4jco4v/m1/`:

```sh
lean DKSWC2Orbit.lean
```

This exits 0. The complete output is in `DKSWC2Orbit.log`. A declaration-level scan finds no `sorry`, `admit`, `axiom`, `opaque`, or `native_decide`. Every new `#print axioms` command reports exactly the usual `[propext, Classical.choice, Quot.sound]`; there is no `sorryAx`.

## Exact mathematical content

The new namespace is `DKSW.C2Orbit`. Put

- `C2 = ZMod 2`, `G = Multiplicative C2`, and `A = MonoidAlgebra ℚ G`;
- `c = Multiplicative.ofAdd 1`, `cA = MonoidAlgebra.single c 1`;
- `orbitDivisor a b = single 1 a + single c b`.

Thus `A` is the **regular** two-place divisor/group-ring module: multiplication by `cA` swaps `P = 1` and `cP`. This is deliberately not the character-coordinate product action on `ℚ × ℚ`.

For a rational divisor `D`, `orbitReading χ D` (line 389) is the direct typed model of DKSW equation (3):

```lean
∑ g : C2, (χ (Multiplicative.ofAdd g) : ℂ) *
  ((D.coeff (Multiplicative.ofAdd (-g)) : ℚ) : ℂ)
```

Under the multiplicative notation for `G`, `-g` is inverse Frobenius, and the base prime is `1`. The two-group sum and inverse-index computations are checked, not left to a mathematical assertion.

The main new theorem, `p9_main_orbitReading` (line 488), assumes exactly the scaled equation (10) with `z = orbitDivisor a b`, invokes the retained `DKSW.P9.p9_main`, and proves

```text
orbitReading χ (the left side of (11)) = (a - b) * (1 - χ c).
```

Its companion `p9_main_orbit_divisor` (line 503) identifies the conclusion's divisor explicitly as

```text
orbitDivisor (a - b) (b - a).
```

Consequently `p9_main_orbitReading_even` proves the character reading is `0` when `χ c = 1`, and `p9_main_orbitReading_odd` proves it is `2 * (a - b)` when `χ c = -1`. This is the actual inverse-orbit valuation computation for the p9 unit shape, not another proof of `(1+c)(1-c)=0`.

Supporting checked facts are:

- `minus_orbitDivisor`: regular `1-c` action sends `(a,b)` to `(a-b,b-a)`.
- `character_c_eq_one_or_neg`: every complex character of C2 is even or odd.
- `signCharacter`: an explicit complex character, transported from a decidable integer-unit character, with `signCharacter c = -1`. Hence the odd case is nonvacuous.

## Boundary / missing bridge

This is a C2 formal-group-ring instantiation of p9, **not** a proof of DKSW Theorem 1.1 or of the literal dyadic axiom. It constructs no number field, unit, Artin L-value, or prime-splitting theorem. Coefficients are rational formal-divisor coefficients; integer valuations are included by casting through `ℚ`.

The remaining concrete bridge to `DyadicUnitStatement.lean` is to identify, on a C2 layer, those coefficients with its actual terms

```lean
-(((layerQuotientRestriction 2 E b g⁻¹) • P).valuation H (u : H)).log : ℤ
```

and to identify the right side with `layerEulerReading`. Neither identification is made here. There is also no off-orbit valuation or `T`-congruence addition beyond the already retained p9 file.
