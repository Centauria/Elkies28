# R49–R55 integrated checkpoint

## Scope

These are seven separately checked, **conditional or locally specialized**
components from `smx5td7ba`, not a proof of DKSW Brumer–Stark, Dedekind ERH,
`g_S=13`, or the Elkies rank target.  Their statements and original replay
receipts have already been retained in the directories linked below.  This
file is a dependency index, not a claim that their arithmetic hypotheses have
been discharged.

1. **R49 — actual layer Selmer covariant Fitting member.**
   `CovariantSelmerFitting/` converts R44's quotient Fitting statement along
   the genuine coefficient quotient, with no flatness or cancellation step.
   The member on the full dyadic-minus base-changed Selmer module is the
   involuted integral DK class word, conditional on `ConeArithmetic`, tame
   cusps, `StabilizedClassicalInput` and `HasUnitSubStar`.  The raw
   `inverseClassTheta` maps to a separate involution of `thetaSharp`; the two
   must not be substituted.  The separate replay rebuilt the R44 sources and
   new implementation/signature under Lean 4.36.0; its 8 principal and 8
   repeated reports use only `propext`, `Classical.choice`, `Quot.sound`.

2. **R50 — general-layer Jacobi units with local orders.**
   `JacobiLayerSelectedValuation/` constructs genuine Jacobi-layer units,
   proves the normalized order at a rational degree-one selected place and
   the anchored base-place order, derives `p=1 (mod ell^b)` from the stated
   splitting data, and proves the explicit level-eight order `-1` case.
   The replay rebuilt both accepted prerequisites and three new modules and
   verifies all 23 reports use only the three standard axioms.

3. **R51 — a genuine one-prime cyclotomic smoothing unit.**
   `ClassicalSmoothing/` forms the complete translated Jacobi quotient and
   proves its descent to the literal rational cyclotomic field, exact order,
   complex norm, valuation and principal-unit conditions.  It also obtains
   the explicit factor `q-chi(q)^(-1)` with the Jacobi factor
   `c-chi(c)^(-1)` and exact level depletion.  The replay rebuilt 14 modules
   without an accepted R46 object directory; all 61 reports use only the
   three standard axioms.

4. **R52 — full-ray covariant Fitting to selected-prime Away(2).**
   `SelectedPrimeAwayTwo/` transports R48's full-dual producer back through
   the original full-ray signed classes, returns through the actual ideal /
   divisor equivalence to the same selected fractional ideal, and feeds the
   unchanged normalized lift to R47.  The power-of-two principal correction
   is retained; no second involution is applied.  The replay traverses the
   six R23 sources, three R48 modules, R47 and the new files, giving 47
   standard-only reports.  Covariant full-ray membership and its square
   presentation continue to be hypotheses.

5. **R53 — a literal derived Ext/torsion dual for a presentation.**
   `Lemma421Duality/` identifies the transpose cokernel of an injective map
   into a free abelian group with the derived `Ext^1` of its cokernel,
   identifies that Ext group with the genuine `Q/Z` character module for
   torsion groups, and transports R45's exact sequence through the
   corresponding additive equivalence.  The standalone frozen archive replay
   rebuilt all listed implementations and inspectors in 23 seconds; 28
   reports use only the three standard axioms.  No CM Selmer instantiation
   or covariant Fitting member is produced.

6. **R54 — generalized finite deletion and exact residual replacement.**
   `OneRealPlaceReindex/` transports R41's stage-specific Fitting identities
   over an arbitrary commutative coefficient algebra, converts Euler factors
   to inverse signs, and specializes to the genuine dyadic-minus ring.
   Separately it constructs a group-ring-linear equivalence between the real
   one-real residual square and R32's fundamental-cocycle square, and equates
   their Fitting ideals before and after base change.  The clean replay
   rebuilt R39/R41/R43 and the new modules; all 39 reports are standard-only.
   It does not perform the fully marked to one-real deletion or identify the
   actual full Selmer representation with this assembled module.

7. **R55 — a Selmer-to-full-ray-dual alternative to R48.**
   `FullRaySelmer/` constructs the genuine raw Selmer to full `Q/Z`
   contragredient projection.  For a full-dual character `f`, the class
   projection produces `f-cf`, which is `2f` in the minus quotient, hence
   surjectivity after Away(2) base change.  This argument is valid at two,
   since two is a unit there; it is not a claim of arbitrary 2-divisibility.
   Actual Fitting membership therefore transfers by surjectivity.
   `selmerMinusEquiv` and its generator theorem also identify the underlying
   integral minus module with `D.selmer`.  The clean replay rebuilt all seven
   retained dependencies and the new implementation/signature; each of the
   14 reports has exactly `propext`, `Classical.choice`, `Quot.sound`.

## Outstanding interfaces

R55's normalized Fitting premise concerns a full raw Selmer representation
with its `Z[G]` scalar action.  R49's conditional member concerns a different,
base-changed cyclic Selmer presentation and an explicitly different
Stickelberger orientation.  Their base changes and words have not been shown
to instantiate each other.  R54 supplies a local residual replacement, not the
missing full-marked to one-real transport.  R52 and R55 take their covariant
Fitting producers as inputs; R50/R51 solve only displayed local and smoothing
components.  The fully marked Fitting producer, normalized integral lift,
selected-prime unit in general, the nonsplit branch of the classical base
case, `ConeArithmetic`, cofinal cusp inputs and the actual ordinary Hida
families remain visible.

## Check accounts used

The relevant frozen coordinator replays are in the numbered directories and
in `.scratch/dk-sw-smx5td7ba-m{1,2,3,4,5,6,8}-review/`.  Their commands and
full source/toolchain hashes are recorded in the respective `VERIFICATION.md`,
`RESULT.md`, replay scripts and logs.  These checks concern the code and
mathematical scope above.  They are not full recursive rebuilds of all
upstream arithmetic libraries, nor submissions of the paper's externals as
unconditional proofs.
