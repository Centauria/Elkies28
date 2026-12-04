# D: local Kummer conditions on the norm-restricted residual space

## Outcome and scope

I obtained a new exact finite computation and a compiled rank criterion, **not**
`rank_elkies28`, not an unconditional numerical bound on `dimNormSel`, and not
`g_S <= 12`.

For the old certified odd places `3,5,7,11,13` and the real place, the local
Kummer image is strictly smaller than the local norm-square kernel. Their
direct sums have dimensions

```
norm kernels = 16, Kummer images = 8, residual quotient = 8.
```

I computed explicit norm matrices, norm-kernel parametrizations, strict
quotient witnesses, and eight selected original parity-check rows which are
sufficient on norm-restricted inputs. Two independent Python implementations
agree, one of them exhaustively enumerating every ambient coordinate vector.
The 2-adic place is deliberately not included.

The compiled Lean theorem says precisely what additional global information
would suffice: if a candidate space has dimension at most 31, a known subspace
of the local-condition kernel has dimension 28, and the global local-condition
matrix has rank at least 3, then the kernel equals that 28-dimensional
subspace. The candidate presentation and that global rank are still missing.

## Mathematical derivation

At an odd unramified prime `p`, use the old coordinates `(a_v,b_v)` at each
place `v|p`: valuation parity and residue quadratic character. Let `f_v` be the
residue degree. The square-class norm to `Q_p^*/Q_p^*2` is

```
N_p = (sum_v f_v a_v, sum_v b_v)  in F2^2.
```

The valuation part is immediate. For the unit part,
`chi_p(N_{F_{p^f}/F_p}(u)) = u^((p^f-1)/2) = chi_{p^f}(u)`. Thus the character
term is retained even when `f=2`. The actual decompositions at `7,11,13` are
`(e,f)=(1,1),(1,2)`, so this point materially affects the matrix. At infinity
the norm sign is the sum of the three real sign bits.

Write `K=ker N`, `W` for the old local Kummer image, and `H` for its old parity
check matrix. The old certificate gives `right_kernel(H)=W`. The new
calculation checks `N B^T=0` on a basis `B` of `W`, hence `W <= K`. If `Z` is a
row basis of `K`, the old checks restricted to `K` are `H Z^T`; their rank is
`dim K-dim W`. Selected rows of `H` with the same restriction are recorded in
`LocalNormResidual.json`.

| place | splitting `(e,f)` | ambient | rank N | dim K | dim W | residual | selected H rows (0-based) |
|---|---|---:|---:|---:|---:|---:|---|
| 3 | three `(1,1)` | 6 | 2 | 4 | 2 | 2 | 0,1 |
| 5 | three `(1,1)` | 6 | 2 | 4 | 2 | 2 | 0,1 |
| 7 | `(1,1),(1,2)` | 4 | 2 | 2 | 1 | 1 | 1 |
| 11 | `(1,1),(1,2)` | 4 | 2 | 2 | 1 | 1 | 1 |
| 13 | `(1,1),(1,2)` | 4 | 2 | 2 | 1 | 1 | 1 |
| real | three real embeddings | 3 | 1 | 2 | 1 | 1 | 0 |
| **sum** |  | **27** | **11** | **16** | **8** | **8** | **8 rows** |

Consequently, on an actual norm-restricted global candidate these eight old
rows are enough: at each place, local norm triviality plus the selected rows is
equivalent to all the old Kummer parity checks there. This replaces nineteen
rows by eleven norm rows plus eight residual rows; the norm rows vanish on the
intended global domain.

Strict inclusions are certified by vectors in `K\W`:

```
3        [0,1,0,0,0,1]
5        [0,1,0,1,0,0]
7        [0,1,0,1]
11       [0,1,0,1]
13       [0,1,0,1]
real     [1,0,1]
```

Thus local norm conditions alone do not include the full Kummer conditions.
Conversely, no assertion is made that these additional conditions vanish on the
whole `NormRestrictedSelmer`; one must intersect with them to recover the
elliptic local images.

## Global rank consequence and its exact obstruction

`LocalNormRank.lean` proves, over `ZMod 2`, for finite-dimensional `V` and any
family `phi` of linear functionals:

```
U = intersection_i ker(phi_i)
```

provided `U` is contained in that common kernel, `dim U = 28`,
`dim V <= 31`, and the evaluation map of `phi` has rank at least 3. A more
general version assumes `dim V-dim U <= rank(phi)`.

This is exactly a possible replacement for the three-missing-class-vector
route **after** a global candidate presentation is supplied: the eight residual
rows offer an explicit pool of local conditions, and only global rank 3 is
needed to turn a hypothetical bound 31 into 28. No such presentation or rank
was obtained. In particular:

* the old rank 10 is the rank of the 28 known points in their full local
  coordinates, not the rank of the residual conditions on extra candidates;
* the residual checks vanish on every subspace already contained in the local
  Kummer images, including that known-point span, so rank 10 cannot discharge
  the new rank-3 hypothesis;
* the value 31 is only a hypothesis in the Lean theorem. The localized-class
  computation remains GRH/generation-conditional, and the actual
  factor/S-unit/norm bridge is not completed here;
* applying this to `NormRestrictedSelmer` also needs its genuine local
  coordinate map and the proof that the intended elliptic Kummer images lie in
  the chosen local kernels.

Therefore this report neither proves nor assumes `dimNormSel <= 31`, nor does
it derive a class-group bound from local data alone.

## Verification performed

From `.ultramath/smx441els/m4/`:

```sh
export LEAN_PATH="$PWD/../../../.scratch/descent-export:$LEAN_PATH"
/usr/bin/time -v lean -o LocalNormRank.olean LocalNormRank.lean \
  > LocalNormRank.log 2> LocalNormRank.time
/usr/bin/time -v python3 LocalNormResidual.py \
  --source ../../smx374fh8/m4/local_blocks.json \
  --output LocalNormResidual.json > LocalNormResidual.log \
  2> LocalNormResidual.time
python3 VerifyLocalNormResidual.py > VerifyLocalNormResidual.log
```

Observed results:

* Lean 4.33.1: exit 0, 2.24 s. Both theorem axiom reports contain only
  `propext`, `Classical.choice`, and `Quot.sound`.
* Matrix construction: exit 0; totals `(ambient,norm rank,K,W,residual)
  =(27,11,16,8,8)`.
* Independent verification: exit 0 and `PASS`; at the six places the cardinal
  pairs `(|K|,|W|)` are `(16,4),(16,4),(4,2),(4,2),(4,2),(4,2)`, and residual
  image sizes are respectively `4,4,2,2,2,2`.
* The verifier uses set span/exhaustive enumeration, independently of the
  producer's RREF/nullspace implementation. It also checks every possible
  norm-kernel coordinate vector against both the old and selected new checks.

Input `local_blocks.json` SHA-256:
`c315b4069e6aeac0d3c6bde0737e1438867be449e364a90744f94b9825e3c673`.
All output hashes, including this report, are in `SHA256SUMS`.

## Files

* `LocalNormResidual.py`: norm matrices and restricted-check producer.
* `LocalNormResidual.json`: all matrices, bases, selected rows and witnesses.
* `LocalNormResidual.log/.time`: bounded execution receipt.
* `VerifyLocalNormResidual.py/.log`: independent exhaustive verification.
* `LocalNormRank.lean/.olean/.log/.time`: compiled global rank criterion.
* `SHA256SUMS`: final artifact hashes.

No `sorry`, `admit`, new axiom, `native_decide`, opaque shortcut, class-number
computation, GRH assumption or default Selmer computation was used.
