# Physical layers automatically saturated through depth `s + 4`

## New arithmetic input

`PhysicalSaturation.lean` proves

```lean
DKSW.PhysicalSaturation.two_pow_stage_add_four_dvd_q₁
  (P : Parameters k) (s : ℕ) : 2 ^ (s + 4) ∣ P.q₁ s
```

The proof uses the actual parameter axiom `P.dvd_18480`, the factorization
`18480 = 2^4 * 1155`, and `towerDeg s = 3^(Nat.log 3 s + 5) * 2^s`.
This is strictly stronger as a uniform stage bound than the existing
`Parameters.two_pow_dvd_q₁`, which records only `2^(s+1) ∣ P.q₁ s`.
No primality, splitting, or unit hypothesis is added.

Consequently `saturated_of_depth_le_stage_add_four` proves
`2^b ∣ P.q₁ s` whenever `b ≤ s+4`.

## Literal endpoint on the extended range

The new producer is

```lean
DKSW.PhysicalSaturation.dkswDyadicUnits_of_depth_le_stage_add_four
  (P : Parameters k) (s b : ℕ) (hb : b ≤ s + 4) :
  ERHLiteratureInputs.DKSWDyadicUnits (P.E s) b
```

It feeds the new divisibility into the accepted R28 saturated-layer theorem.
The target proposition is not modified: its `HasUnitSubStar` implication,
smoothing and non-split primes, arbitrary completely split prime, character
valuations, absolute values, and congruence all remain intact. The witness
continues to be `1`, as in R28. No Fitting/hfit/h9/h10/full-dual input is
assumed or renamed.

`stage_add_four_lt_of_not_saturated` records the exact scope consequence:
a nonsaturated physical layer must have `s+4 < b`. This does **not** say
that every deeper layer is nonsplit or nonsaturated. In particular this is
not a proof of the general `ERHLiteratureInputs.DKSWDyadicUnits E b`, of
nonsplit Ribet/Fitting annihilation, or of full-dual Strong Brumer–Stark.

## Verification

`./replay.sh` uses only Lean `4.36.0` (`611c117b`), obtains `LEAN_PATH`
from the pinned `.scratch/dk-sw-layer-36/source` Lake environment, checks
the retained R22/R28 dependency hashes, and compiles the new module under
the shared compile lock with `-R` on this directory. It writes
`PhysicalSaturation.log`, `Toolchain.log`, and `ReplaySources.sha256`.
All four new declarations report only `propext`, `Classical.choice`, and
`Quot.sound`. There is no `sorry`, `admit`, new axiom, `native_decide`,
`opaque`, or `unsafe` declaration.
