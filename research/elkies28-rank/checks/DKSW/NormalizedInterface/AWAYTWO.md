# Away(2) and normalized Step 5/6 interface (second-stage addition)

`AwayTwoNormalizedBridge.lean` addresses the exact gap left by the earlier
$p$-adic raw-Selmer bridge.  It does not descend a $p$-adic Fitting ideal and
does not identify the one-real `AssembledModule` with `SelRep`.

## The additional arithmetic input

For `Raw = DKSW.FullRaySelmer.selmerRepresentation q |>.asModule`, the input is
an **integral** membership
```
groupRingInvolution ℤ G θ ∈ New.Selmer.fitt ℤ[G] Raw.
```
This is stronger than, and not a renaming of, either R49's `p`-adic member or
R55's Away(2) premise.  `Raw` is finitely generated over `ℤ` by the retained
arithmetic `Sel.finite` proof (`rawIntegral_moduleFinite`).  No integral member
is constructed by this file; in particular, R49 does not supply the odd-primary
information it contains.

## Exact conclusions

1. `mem_fitt_awayTwo_rawSelmer_of_integral` applies `fitt_baseChange` to obtain
   literally R55's premise over
   `minusGroupRing (Localization.Away (2 : ℤ)) G c`, with the same `θ` and
   `groupRingInvolution`.

2. `one_tmul_fullRayClass_of_integral_rawSelmer` then invokes R55's genuine
   full-ray-dual projection and existing AwayTwo consumer.  It yields the full
   ray-class Away(2) relation, not just a raw-module ideal membership.

3. `normalizedIntegralLift_one_tmul_awayTwo_of_integral_rawSelmer` replaces
   `θ` by the actual `normalizedIntegralLift k Θ δ hδ` and applies R52's
   `selectedPrime_one_tmul_eq_zero_of_fullRayClass`.  The output is exactly its
   selected-prime `haw` tensor-zero relation on the selected fractional ideal.
   No ray-class square presentation is introduced.

4. `Step5AwayTwoJoin.lean` joins this `haw` to the new Step 5 producer.  Its
   `OneRealNormalizedDatum` packages exactly the returned $\delta,\varepsilon$
   and normalization fields.  `oneRealNormalizedDatum_of_step5` packages that
   theorem's seven output fields without reapplying it; the accepted
   empty-finite theorem remains the producer upstream.
   `exists_normalized_fitt_of_oneRealNormalizedDatum` proves the quotient
   representative of Step 5's $\varepsilon$ is `normalizedIntegralLift`, and
   produces R47's normalized one-real `hfit` using the canonical global/local
   fundamental cocycles.  The normalized Away(2) theorem then gives `haw` on
   the same datum.  These conclusions do not invoke a field-unit wrapper.

Step 5's remaining dyadic-finite covariant reverse deletion is not supplied:
the full-marked premise is exactly the accepted empty-finite/all-infinite
branch.  The join proves that this actual producer supplies the dyadic `hfit`;
it does not claim Step 5's still-open front segment or identify `SelRep` with a
Nabla module.

## What remains unproduced

- The integral raw-Selmer Fitting member above, including all odd-primary
  information.  The earlier R49 result remains only a `p`-adic member and is
  not claimed to fill this input.
- Step 5's separate dyadic-finite covariant reverse deletion.  The consumed
  producer is the compiled empty-finite/all-infinite normalization theorem.
- The analytic/splitting/unit endpoint of R47.  This delivery stops at the
  identical-representative `hfit` and `haw` inputs consumed by that endpoint.
- Any unconditional Brumer–Stark, general-DKSW, ERH, or rank statement.

The distinction from R49 is mathematically necessary: at `p = 2`, the already
compiled `no_ringHom_awayTwo_to_padicInt_two` rules out the naive coefficient
map.  This second-stage result instead makes the exact integral datum required
for a valid global-to-Away(2) base change visible.

## Verification

`replay-away2.sh` uses a separate `replay-away2-build` directory.  It rebuilds
all R49/R55 dependencies used by `OrientationBridge.lean`, then R48, R47, R52,
the five frozen Step 5 sources, the two normalized modules, and three
inspectors.  R47's already accepted upstream caches (R32/R40 and transport
layers) are reused only after object checks and source comparisons; they are
not represented as recursively rebuilt.

The replay verifies 21 axiom reports in the three inspectors: the earlier 15,
three normalized Away(2) reports, and three Step 5 join reports.  Every report
must contain exactly `propext`, `Classical.choice`, and `Quot.sound`.
`InspectAwayTwo.lean` and `InspectStep5Join.lean` print all six new signatures.
`sources-away2.sha256` records the new files and rebuilt/reused upstream
sources.
