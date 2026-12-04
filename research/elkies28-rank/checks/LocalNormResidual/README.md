# Local norm-square kernels and strict Kummer residual conditions

**Status: independently replayed exact local computations for 3, 5, 7, 11, 13
and the real place, plus a compiled generic rank criterion. No global Selmer
dimension, GRH-free class-rank result, or `rank_elkies28` conclusion.**

## Exact local computation

The input `local_blocks.json` is the prior independently checked local-image
payload (hash `c315b4069e6aeac0d3c6bde0737e1438867be449e364a90744f94b9825e3c673`).
The current rerun constructs fresh norm matrices and nullspaces rather than
just repeating the old global rank.  This does not re-create the earlier
local-point scan or turn it into a new canonical local-Selmer theorem; that
dependency is explicit.

For an odd unramified p, coordinates are valuation/unit-character bits `(a,b)`
at each v.  The norm into rational p-adic square classes is

`(sum_v f_v a_v, sum_v b_v)`.

The unit-character identity is a direct exponent computation:

`chi_p(N_{F_{p^f}/F_p}(u)) = u^((p^f-1)/2) = chi_{p^f}(u)`,

so residue degree two is not ignored.  The infinity norm is the sum of three
real sign bits.  Old parity checks are H, with the previously certified local
Kummer image W = ker H.  If Z is a basis matrix of K = ker N, the restricted
checks are H Z^T (not the reversed `zeta chi` convention); producers and the
exhaustive verifier check this with actual sets and both matrix directions.

Results:

| subset of places | ambient | norm rank | dim norm kernel K | dim old Kummer W | dim K/W |
|---|---:|---:|---:|---:|---:|
| 3,5,7,11,13,infinity | 27 | 11 | 16 | 8 | 8 |

The per-place dimensions are respectively `(ambient,K,W,residual)`:

* 3 and 5: `(6,4,2,2)`;
* 7, 11 and 13: `(4,2,1,1)`;
* infinity: `(3,2,1,1)`.

Eight explicitly selected original H rows form an equivalent residual check
on K; the selected rows and their Z coordinates are recorded in
`LocalNormResidual.json`.  Every place has a norm-kernel vector outside W,
substantiating strict norm/Kummer inclusion rather than an unexamined
claim that norm-square is the whole local Selmer condition.

The producer was rerun byte-identically at the member path.  `VERIFY` uses a
separate exhaustive set-span implementation: at every place it checks `|K|`,
`|W|`, equality `W=ker H`, `K=span Z`, and equality of full, projected and
selected residual kernels.  It enumerates every norm-kernel coordinate vector
and every old-image check, and confirms each strict witness.  The two
implementations agree on all six lists and totals.  The standalone verifier
now locates both input JSON files next to itself; source content is unchanged.

Replay:

```sh
python3 LocalNormResidual.py --source local_blocks.json --output /any/scratch-output.json
python3 VerifyLocalNormResidual.py
```

If regenerating the retained certificate under another filename, its arbitrary
`source` string differs but its source SHA and every place/total must match;
this was independently checked in `.scratch/local-norm-review/`.

## Compiled generic rank criterion and the remaining global gap

`formal/LocalNormRank.lean` proves that for a finite-dimensional F2 space V,
if U is inside a family of kernels and

`dim V - dim U ≤ rank(evalFamily φ)`,

then U is precisely their common kernel.  This is immediate rank-nullity,
checked without any `Selmer` being assumed in its type.  Its numerical form
takes dimU=28, dimV≤31 and rankφ≥3.  The two declarations were rebuilt in
2.36 s, with only the standard three axioms.

It does **not** supply:

* an actual global candidate V with dim≤31 or an ordinary K28/S-unit/factor
  bridge;
* global local-coordinate maps from `NormRestrictedSelmer` to these blocks;
* a rank-3 family of global residual checks, which has to act on extra
  candidate directions—not the rank 10 of old known-point images;
* a 2-adic block, compatibility with the actual point images, or the proof that
  all intended conditions vanish on the chosen U subspace;
* local Kummer conditions at the other bad places or the entire canonical
  global two-descent input.

The residual checks vanish on the old local Kummer W/W product.  Hence known
point-space ranks cannot discharge rankφ≥3; new independent conditions among
extra candidate classes would be required.  A rank-three subset could be
sufficient without adding more data, but no such global witness is reported.

## Boundaries

The numeric 16 here is a LOCAL norm-kernel dimension, not a proof of the
candidate global S-unit `16+g_S` formula.  The 8 here is residual local
codimension, not Brumer–Kramer's `u+n=8`.  No global rank upper bound, local
2-adic treatment, class-group interpretation or final equality is inferred.
