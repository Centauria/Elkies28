# STEP 6: a genuine R49-to-raw-Selmer Fitting bridge

## Result

`OrientationBridge.lean` constructs a new surjection between the actual modules
in R49 and R55, transports the generalized-Ribet Fitting member to the raw
Selmer module, and writes it in the literal full-minus coefficient ring.  It
also proves the coefficient obstruction at the dyadic prime.  No general
Brumer–Stark theorem, Away(2) producer, selected-prime unit, ERH statement, or
rank statement is claimed.

Let `B = ℤ_[p][Cyc]`, let `G = RibetLayerGroup p E b`, and let `Raw` be the
`.asModule` of R55's `selmerRepresentation D.q`.

### Main declarations

1. `covariantToRaw` is a `B`-linear map
   ```
   (B ⊗[ℤ_[p][X]] D.selmer) →ₗ[B] (B ⊗[ℤ[G]] Raw).
   ```
   It is built by descending `1 ⊗ₜ x` through R55's genuine norm quotient and
   `selmerMinusEquiv`, extending to the `p`-adic tensor, and checking the
   generator relation with `selmerMinusEquiv_generator`.  No quotient is
   identified by a coercion.

2. `covariantToRaw_surjective` proves this map is onto.  Hence
   `fitt_covariant_le_raw` gives
   ```
   Fitt_B(B ⊗ D.selmer) ≤ Fitt_B(B ⊗ Raw).
   ```
   This is a surjection, **not** a claimed linear equivalence; injectivity was
   not proved.  The Fitting statement is an inclusion, not an equality.

3. `thetaSharp_mem_fitt_rawSelmer_of_classical` transports R49's actual
   `thetaSharp` member to `Fitt_B(B ⊗ Raw)`.

4. `specialization_inv_dkClassWord` proves the exact orientation identity
   `σ(inv(dkClassWord)) = thetaSharp`.  The resulting
   `inv_dkClassWord_mem_fitt_rawSelmer_of_classical` and
   `inv_dkClassWord_mem_fitt_fullMinusRing_rawSelmer_of_classical` give the
   same raw-Selmer member with the exact inverse-DK-class-word spelling.  The
   latter is over the literal
   ```
   Rminus = minusGroupRing ℤ_[p] G (layerConjugation p E b).
   ```
   `mem_fitt_baseChange_ringEquiv` performs this coordinate transport on the
   same raw tensor presentation.  It does not manufacture a module equivalence
   or cancel a determinant.

5. `no_ringHom_awayTwo_to_padicInt_two` proves
   ```
   IsEmpty ((Localization.Away (2 : ℤ)) →+* ℤ_[2]).
   ```
   Two is a unit in the source and a nonunit in the target.  This is a genuine
   coefficient obstruction to using R49 at `p = 2` as R55's Away(2) input.

All statements hold at every layer prime `p`, including `p = 2`; the last
statement is specifically the dyadic obstruction.  There is no odd-prime guard
in the raw-Selmer Fitting theorems.

## Remaining hypotheses and exact boundary

The raw generalized-Ribet producers still take, explicitly:

- `M : D.Presentation`;
- `CA : D.ConeArithmetic M`;
- `cusps : D.tameCusps M CA.embedding CA.rayLevel`;
- `GI : StabilizedClassicalInput (maximalRealSubfield E) p`.

The `dkClassWord` forms additionally retain `[HasUnitSubStar E]` for the cached
analytic class-word/sharp-element dictionary.  None of these inputs, an
ordinary Hida family, a cusp congruence, or a `ConeArithmetic` object is
constructed here.

The final full-minus theorem uses the **same** `inv(dkClassWord)` normalization
as R55 and the **same genuine raw Selmer representation**, but its coefficient
ring is `minusGroupRing ℤ_[p]`, whereas R55's normalized premise uses
`minusGroupRing (Localization.Away 2)`.  Thus it does **not** satisfy R55's
literal Away(2) premise and does not invoke R55's full-ray-dual/AwayTwo
consequence.  At `p = 2`, the third main result proves that the naive
coefficient-map route is impossible.  At odd `p`, no descent from a `p`-adic
Fitting ideal to an Away(2) Fitting ideal is asserted either.

Also not produced: the fully marked R54 input, a one-real/empty-finite-set
transport, `inverseClassTheta ↦ thetaSharp#` normalization, the integral
relation `δ * 2^k = Θ`, `hfit`, `h₂`, `haw`, R52's selected-prime conclusion,
or any unit.  R52 is untouched.  In particular, `inv(dkClassWord)` is never
silently replaced by `inverseClassTheta`.

## Verification

Run `bash replay.sh`.  It independently rebuilds the two R44/R49 dependencies,
the seven retained R55 dependencies, R49, R55, the new module, and `Inspect.lean`
from source into `replay-build/olean`, using the shared layer-36 compile lock.
It checks the exact Lean/Mathlib/DedekindZeta revisions, scans the new source
for forbidden proof shortcuts, requires 15 axiom reports, and checks that each
contains exactly `propext`, `Classical.choice`, and `Quot.sound`.

- `Inspect.lean`: expanded principal signatures and the 15 axiom reports;
- `replay-build/logs/Inspect.log`: replayed signatures and axiom output;
- `replay.log` and `replay-build/logs/compile-times.log`: replay receipt/times;
- `sources.sha256`: hashes of new sources and all explicitly rebuilt/relevant
  upstream files;
- `replay-build/logs/revisions.txt`: exact source/dependency revisions.

Cached retained upstream `.olean` files are used for transitive libraries, as
in the accepted R49/R55 replays.  They are not claimed to have been rebuilt
recursively.  No canonical research source or another member's workspace is
modified.
