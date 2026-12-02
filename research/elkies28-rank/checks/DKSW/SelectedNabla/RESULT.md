# Step 3: selected dyadic Nabla–Ribet Fitting assembly

## New compiled results

The principal theorem is

`New.BrumerStark.dyadic_fitt_markedEmpty_eq_span_of_ordinary_congruence`.

On the literal canonical square `markedEmpty(prime)` (empty finite `B`, all
archimedean places, the distinguished layer real place, dyadic `D`, and smoothing
places above `prime`) it proves

```lean
New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla markedEmpty) =
  Ideal.span {algebraMap ℤ[G] A (inverseClassTheta b θ_empty)}
```

where `A = minusGroupRing ℤ_[2] G conj`.  This is a same-module instantiation
and join, not a proof on an arbitrary matrix or Selmer replacement module.

The proof does **not** assume the displayed Fitting inclusion.  It obtains that
inclusion by applying the existing generalized-Ribet theorem
`ERH.DKRibet.fitt_nabla_le_of_ordinary_congruence` to this exact square, with
`target` definitionally equal to the analytic span above.  That theorem in turn
uses `ribet_nabla_baseChange` to construct the surjection from the base-changed
Nabla to `N`.  Only then is
`dyadic_fitt_markedEmpty_eq_span_of_le` applied, using its analytic length
comparison for the same `prime`, `θ_empty`, and module.

The second theorem,
`dyadic_fitt_markedEmpty_eq_span_of_ribet_surjection`, isolates the final
Theorem 2.14 assembly when an actual linear surjection `β` from that same
base-changed Nabla to a finite `A`-module `N` and `fitt A N ≤ span θ` are already
available.  The principal theorem does not take `β`, its surjectivity, or the
source inclusion as hypotheses.

`SelectedNablaPrelude.lean` only recreates the definitional induced-
representation `AddCommGroup`/`Module` instances which are private to the
implementation of `LayerGroupRingIndex`; it contains no arithmetic theorem.

## Hypotheses which remain unproduced

Every entry below is an explicit hypothesis or parameter of the principal
signature, not a hidden axiom or a newly introduced packaged assumption.

1. **Analytic and arithmetic-square data.** The layer depth `b`, selected
   `prime`, relation symbol `η`, `hη`, `hηq`, residue-characteristic bound
   `hchar`, integral coefficients `θ_empty`, and the complete odd-character
   Artin-Hecke evaluation `hθ_eval`.  The source square has an explicit finite
   generating family, square relation matrix, exact relation-span equality, and
   `Module.Finite` instance.
2. **The true `N, κ` Artin/local input.** `N` has compatible `A` and integral
   group-ring actions.  A surjective group quotient `π`, the induced
   group-ring algebra epimorphism, character compatibility `hχ`, decomposition
   subgroups, the cocycle identity `hk`, normalized `τ`, the unit witness `w`,
   local formula `hloc`, and generation `hgen` remain inputs.  So do the actual
   place-term equivalence, Artin reciprocity map and surjectivity, its
   conjugation covariance, `hunr`, place lifts and projections, and every local
   snake identity `hsnake`.
3. **Ordinary-reading/Fitting input on `N`.** The coefficient algebras, maps
   `φ` and injective `jK`, loss and precision modules, exceptional operators
   and readings, congruence `hφ`, separation `hz`, precision inclusion,
   annihilator test `hc`, loss decomposition `hloss`, generating columns, and
   the exact reading formula `hread` remain inputs.  No auxiliary Hida family
   or cusp congruence producing these inputs is constructed here.

There is no `ConeArithmetic`, `StabilizedGlobalInput`, source `hle`, R49/R55
member, or supported-character determinant hypothesis in the principal
signature.  No determinant division or deduction of Fitting inclusion from
character nonvanishing occurs.

## Orientation, coefficients, and unresolved boundaries

* The coefficient ring is the genuine full dyadic minus ring at `p = 2`.
  There is no odd-prime or split-layer restriction.
* The analytic comparison used here is the already compiled **full-ring** one.
  No extra `R_Φ₀` decomposition or component-to-full-ring map is claimed.
  Starting only with componentwise Ribet data would still require that separate
  interface.
* The member is exactly `algebraMap ... (inverseClassTheta ...)`.  It is not
  silently replaced by R49's `inv(dkClassWord)`, by `thetaSharp`, or by
  `thetaSharp#`.
* This proves a Fitting-ideal equality on the selected marked-empty Nabla.  It
  does not identify that module with R32's one-real `AssembledModule`, perform
  the fully marked roster transport, produce R40/R47's normalized integral
  lift or `hfit`, or produce `haw` or a Brumer–Stark unit.  Thus it is not a
  proof of Theorem 1.2, Brumer–Stark, ERH, or an Elkies rank statement.

The mathematical source fidelity is therefore limited to the displayed
conditional module-level implication.  Compilation verifies that implication;
it does not supply the arithmetic inputs listed above.

## Replay and verification

Run `bash replay.sh` in this directory.  The replay uses the retained source
tree and shared compile lock, checks Lean `4.36.0` (`611c117b`), Mathlib
`fc4f59e5`, and DedekindZeta `15f9d0d3`, rebuilds only the four new modules,
and never changes canonical sources or dependency pins.  Cached retained
upstream `.olean` files are reused; they are not represented as having been
rebuilt by this replay.

`logs/InspectSelected.log` contains the expanded principal signatures and ten
axiom reports.  `logs/SelectedNablaFitting.log` and
`logs/SelectedNablaOrdinary.log` contain the two principal in-source reports.
Every report uses only `propext`, `Classical.choice`, and `Quot.sound`.
`logs/sources.sha256` records the new sources and exact upstream sources used;
`logs/revisions.txt`, `logs/toolchain.log`, and `logs/compile-times.log` record
the environment and serialized build.
