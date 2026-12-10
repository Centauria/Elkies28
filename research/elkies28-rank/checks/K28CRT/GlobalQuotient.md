# Global minor quotient — bounded receipt result, not yet a Lean input

## What was independently rechecked

The actual v2 selected minor is the row list `v2minor.ids`, not the distinct
mod-3 minor obtained by swapping in row 4, and not the intermediate alternate
minor sometimes named `minor3`. Its authenticated files are the same ones used
by the complete current CRT campaign:

| object | original private path | SHA-256 |
|---|---|---|
| signed A | `/home/centauria/k28-bockstein/solve.BHSrpdLi/source.sparse` | `64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45` |
| B rows | `/home/centauria/k28-index-compute/v2minor.ids` | `455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f` |
| restricted B tape | `/home/centauria/k28-index-compute/v2minor-inact.ops` | `08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d` |
| all-original-row tape | `/home/centauria/k28-index-compute/inact64.ops` | `3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236` |
| primitive row-4 witness | `/home/centauria/k28-index-compute/dixon-extra4-full.cert` | `83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2` |
| unnormalized index bound | `/home/centauria/k28-index-compute/v2minor-bound.hex` | `5687a49118eb64c27b96dc851a438a18a1590e8ac537bae884fc79910c106ac3` |
| bound divided by d | `/home/centauria/k28-index-compute/v2minor-row4-bound.hex` | `d369770d868f772f72782695be4b5fe427732112267cc72aae077cead6223df5` |
| reviewed CRT configuration | `/home/centauria/k28-index-compute/campaign-v2-row4-v1/config.json` | `5f20b934eccea5fefc7b6552465079a7e444e3251c14427667388ca69381b7a4` |

A root-initiated, independent Linux invocation of the **GMP-only** checker
`VerifyRowOrder.cpp`, using the actual all-original-row tape (not the restricted
square tape) was:

```sh
/home/centauria/k28-index-compute/verify-row-order \
  /home/centauria/k28-bockstein/solve.BHSrpdLi/source.sparse \
  /home/centauria/k28-index-compute/v2minor.ids \
  /home/centauria/k28-index-compute/inact64.ops \
  /home/centauria/k28-index-compute/dixon-extra4-full.cert
```

It returned exit 0 with `row=4`, denominator bits 35,579, all 92,638 original
columns and 9,954 residual coefficients. `/usr/bin/time` measured 3.21 seconds
and 404,684 KiB RSS. The `VerifyRowOrder.cpp` program explicitly checks no
other excluded row has nonzero coefficient, and the gcd of all coefficients is
one. Earlier one-tape calls were rejected immediately by the checker; they were
never recorded as successful replay.

The `VerifyCRT.py` replay under the native Windows GMP row verifier completed
at 2026-12-10T12:47:40.066924Z, exit 0, plus a subsequent Linux GMP
reconstruction. All 1,381 actual campaign receipt schemas, modular inverse
orientations, integer bounds, canonical identities and CRT residues were
checked. Its centered representative satisfying `|q|≤floor(H/d)` and the
product bound is:

```text
q = det(B)/d = -0x100000 = -2^20.
```

The receipts alone do not independently regenerate those determinants. A
separate frozen-source FLINT campaign is recomputing every one in
`/home/centauria/k28-flint-independent-run-20261210ThyO8`.
`VerifyFlintCRT.py` gives nonzero exit for an absent failed full receipt scan;
a selected `--p` scan is explicitly partial.

## Why this is the correct global direction

Let B be the selected 92,638 square rows of A, L=span(B)⊆span(all rows A)=R,
and G=Z^92638/R. Under the base changes diagonalized by the Smith normal form
of B, rational coordinates in L are integral multiples of nonzero invariant
factors. A primitive relation `d*A_4 = integer_combination(B)` forces each
invariant factor to divide d; hence det(B)∈d·index(B+row)⊆d·Z. It does not
assert that q is the *primitive denominator*, nor that L saturates in R.
With q=det(B)/d, `det(B)` is divisible by q·index(B+row), so
index(B+row) divides q. Since that augmented row lattice is included in R,
**Nat.card G divides |q|=2^20**.

This is an upper divisibility. It is not provided by the selected minor alone
and does not use a denominator gcd or a saturation assertion. Conversely,
`K28ExactGlobalIndex` proves card(primary_2 G)=2^20 from the literal checked
matrix mod 4, the separating selector and the full literal parity rank.
Lagrange divisibility provides the reverse cardinal divisibility, hence
`card G=2^20`, `G≃+(ZMod 2)^20`, and every odd-primary component is trivial.
The invariants are twenty copies of 2 and 92,618 copies of 1.

## NOT YET

The whole independent FLINT determinant replay and the mod-four full Lean shard
run must both complete. In addition the mathematical row/CRT/divisibility
certificate must have an actual Lean-checked numerical form before registering
unconditional `k28_presented_card`; this external component does **not** create
that theorem by reusing the current explicit hIndex argument as a datum.
The separate exact ordinary class number remains undetermined; Hecke relation
search never returned a class-group or unit-group result. Nothing here closes
`hrows`, `hpi`, ordinary exactness or `rank_elkies28`.
