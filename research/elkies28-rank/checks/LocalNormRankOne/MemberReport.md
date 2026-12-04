# Direction E: actual rank-one Kummer-kernel client

## Result and exact scope

`LocalNormRankOne.lean` proves a new, kernel-checked rank-one route on the
**actual** `Elkies28.E28Norm.NormSel`, not on a fresh abstract replacement for
it.

1. `Elkies28.E28Norm.normMu` is the existing bounded Kummer map
   `normRestrictedMu` into `NormSel`; `kummerImage` is its range as an
   `F2`-submodule.
2. `e28Normal_no_two_torsion` transports the independently checked rational
   2-torsion theorem across the exact variable change.
3. `natCard_kummerImage` and `finrank_kummerImage` prove the exact identities

   ```text
   Nat.card kummerImage = 2 ^ finrank_Z E_normal.Point
   finrank_F2 kummerImage = finrank_Z E_normal.Point.
   ```

   The proof uses the quotient/range equivalence induced by
   `ker normMu = 2 E_normal`; the torsion factor is one by the previous item.
4. `rank_elkies28_le_28_of_dimNormSel_le_29_of_kummer_kill` proves

   ```text
   dimNormSel ≤ 29
   φ : NormSel →ₗ[F2] F2
   φ ≠ 0
   (∀ P, φ (normMu P) = 0)
   ───────────────────────────────────────────────
   finrank_Z elkies28.Point ≤ 28.
   ```

   If the Kummer image had 29 dimensions it would be all of the at-most
   29-dimensional candidate, forcing `φ = 0`. Thus the nonzero condition cuts
   the genuine extra-candidate direction; this is not a rank computed on known
   points alone.
5. `rank_elkies28_le_28_of_26_places_and_localized_class13_of_kummer_kill`
   combines this with the existing actual norm/unit bound. Its numerical
   inputs are the literal `T.ncard = 26` and localized class rank `≤ 13`, plus
   the same actual `φ` and kill proof. The equality variant takes the lower
   bound `28 ≤ finrank_Z elkies28.Point` as an explicit argument.

All nine exported theorem axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. There is no `sorry`, `admit`, new axiom,
`native_decide`, opaque shortcut, GRH/ERH/BSD premise, or upstream
`mordell_weil` replacement. This file does **not** prove the unconditional
28-rank target, does not prove `T.ncard = 26`, and does not prove the localized
class bound.

## First unclosed global certificate

The first concrete missing certificate for this route is the globalization of
**the `p = 3`, 0-based selected residual H row 0** from
`checks/LocalNormResidual/LocalNormResidual.json` into a genuine functional

```lean
φ₃₀ : Elkies28.E28Norm.NormSel →ₗ[ZMod 2] ZMod 2
```

with an explicit `v : NormSel` satisfying `φ₃₀ v ≠ 0`, together with
`∀ P, φ₃₀ (normMu P) = 0`. The last missing global input of the same shape is
the final selected residual row needed by any larger-rank variant; for the
rank-one theorem only one such row suffices.

The current JSON supplies local matrices, not this global map. Code inspection
found no existing global quadratic-character coordinate on `NormSel` to reuse.
The already formalized norm functionals vanish on `NormSel` by definition, and
valuation functionals outside `S` vanish by closed-Selmer membership, so they
cannot supply the required nonzero `hφ`. No numerical residual rank is claimed
from the old known-point rank 10.

## Reproduction and hashes

From the repository root:

```sh
cd .ultramath/smx45zphn/m4
bash build.sh
```

The script uses the existing `.scratch/descent-export` oleans, rebuilds the
shared source `formal/Elkies28TwoTorsion.lean` into **this member directory**
(the shared export lacks that olean), then independently compiles
`LocalNormRankOne.lean` with `-o LocalNormRankOne.olean`. It writes
`Elkies28TwoTorsion.replay.log`, `LocalNormRankOne.replay.log`, and
`SHA256SUMS.replay`. The last replay exited 0.

Source SHA-256:

```text
e781da55798407784fca6fdd306efb726c6399fac1d3642b1269768896e7a41a  LocalNormRankOne.lean
26ba9fc9f434ad735575dbfc5cc7aad81f95fa4c23837ce2ae4bea70aee58eb1  formal/Elkies28TwoTorsion.lean
```

The replayed olean hashes and absolute source paths are recorded verbatim in
`SHA256SUMS.replay`; the full axiom report is in
`LocalNormRankOne.replay.log`.
