# Direction D: BDF zero-side audit and exact negative certificate

## Outcome and non-claims

This is a completed **negative analytic result**, not ordinary class-group generation,
raw-relation assembly, or integral-kernel exactness. It identifies and kernel-checks
a precise reason why the available `Re s > 31/32` nonvanishing theorem cannot by
itself replace the critical-line step in BDF's Theorem 2.1.

The source is `BDFTentObstruction.lean`; the successful raw log and UTC status are
`logs/final3/BDFTentObstruction.log` and `logs/final3/status.txt`.
The compiler exited 0 at `2026-12-06T16:40:03Z`. Every one of the seven
`#print axioms` reports contains exactly the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Mathematical statements

For BDF's tent weight `F(x) = 1 - x/L`, equation (4) of
Belabas--Díaz y Diaz--Friedman uses, with `z = s - 1/2`,

```
2 ∫ x in 0..L, (1 - x/L) cosh(xz).
```

`bdfTentPhi` is this literal interval integral, not a free-standing transform
interface. The exact primitive

```
G(x) = (1 - x/L) sinh(xz)/z + cosh(xz)/(L z^2)
G'(x) = (1 - x/L) cosh(xz)
```

proves

```
bdfTentPhi_eq_closed :
  bdfTentPhi L z = 2 * (cosh(Lz) - 1) / (L * z^2)
```

for `L ≠ 0` and `z ≠ 0`. This discharges the integral-to-closed-form semantic
obligation rather than assuming it.

As a normalization check, the same integral on the critical line `z = it`
is proved, for nonzero `t`, to be

```
bdfTentPhi_re_criticalLine :
  (bdfTentPhi L (t*I)).re = 2 * (1 - cos(L*t)) / (L*t^2)

bdfTentPhi_re_criticalLine_nonneg :
  0 ≤ (bdfTentPhi L (t*I)).re.
```

These are the nonnegative Fourier weights used when all zeros have real part
`1/2`.

For the off-line comparison, `bdfTentPhi_re_neg_of_pi_lt` proves that whenever
`0 < L` and `π < L*c`, the real part at `z = c + Iπ/L` is negative. Indeed,
`cosh(Lz) = cosh(Lc + Iπ) = -cosh(Lc)` and the real part of `z^2` is positive
because `Lc > π`; hence the closed form has negative real part.

At the actual K28 threshold, `twelve_lt_log_200440` proves
`12 < log 200440` using only `196608 = 3*2^16`, `log 2 > 11/16`, and
`log 3 > 1`. Choosing `c = 1/3` gives `L*c > π`. Therefore

```
k28_bdfTentPhi_offCritical_re_neg :
  (bdfTentPhi (log 200440) (k28OffCriticalPoint - 1/2)).re < 0
```

where

```
k28OffCriticalPoint = 5/6 + Iπ/log(200440).
```

Finally,
`k28_exists_negative_tent_weight_in_proved_zero_region` packages that this
point satisfies `0 < Re s`, `Re s < 1`, and `1/32 ≤ Re s ≤ 31/32`.
Its real part is strictly inside that interval and differs from `1/2`.

## Precise remaining gap

The theorem exhibits a point of the proved zero region with negative BDF
weight. **It does not assert that this point is an actual zero of a Dedekind or
Hecke L-function.** Thus it does not disprove the desired small-prime
generation statement or the possibility of a nontrivial estimate on the whole
zero sum.

It does rule out the proposed inference

```
zeros lie in [1/32,31/32]  ==>  every relevant Re Φ(ρ) ≥ 0
```

for the literal K28 tent transform. In particular, reflection plus a harmonic
maximum-principle argument on that strip cannot establish nonnegativity: the
candidate boundary argument already fails at suitable points; the stronger
interior counterexample makes the same point without any boundary convention.
Closing generation requires a critical-location theorem, a different positive
transform/test function with a verified finite inequality, or a quantitative
estimate for the actual sum of off-line contributions. None is silently added
as a premise here.

The numerical `S(200440)-D(K) > 0` calculation, the separate unconditional
BDF section-5 criterion, class-number bounds, and finite relation ranks are
not used in this proof. No ERH, GRH, `hgen`, `hA`, exactness, class-number, or
`ordinaryPi` hypothesis appears in the source.

## Reproduction

Run `./replay.sh` from this member directory. It uses the mandated
`elan run leanprover/lean4:v4.36.0`, obtains the 14-entry base `LEAN_PATH`
from `.scratch/dk-sw-layer-36/source`, rejects `/opt` paths, checks the source
hash and forbidden constructs, compiles with `-j1` and a private `-o`, and
uses descriptor 9 on the mandated external compile lock. Replay output is
written only under this member directory; existing status is never overwritten.
`verification/dependencies.sha256` hashes stable source/revision files only.

The earlier empty logs and `RC=1` statuses in `logs/BDFTentObstruction.*` are
lock-acquisition failures, not mathematical compile failures. `logs/final/`
and `logs/final2/` preserve subsequent rejected elaborations. Only the success
in `logs/final3/` (and any separately completed replay status) is evidence for
this exact final source.
