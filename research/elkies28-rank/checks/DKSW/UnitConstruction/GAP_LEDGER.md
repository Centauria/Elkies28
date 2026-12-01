# DKSW source/axiom review and first-unproved-arrow ledger

> **Integration update after the original m2 audit.** The m5 full-ray
> transport and m7 direct raw/split component have since been accepted after
> independent rebuilds (see `../RayTransport/` and `../DirectAnnihilation/`).
> The analytic targets whose cache absence is described in §7 are now built;
> `../AnalyticDictionary/` has the successful eleven-declaration axiom audit.
> The normalized nonsplit input, genuine full-dual away-two relation, literal
> endpoint assembly, and general classical theorem remain open. The historical
> record below is therefore a component audit, not the current cache report or
> a proof of the endpoint.

**Direction L, member m2.** This is an audit, not a proof of DKSW Theorem 1.1,
Theorem 2.4, or `ERHLiteratureInputs.DKSWDyadicUnits`. Source paths below are
relative to `.scratch/dk-sw-layer-36/source/lean/` unless stated otherwise.
The retained primary text is
`.ultramath/smx4g9qm5/m4/sources/dksw.txt`, arXiv:2310.16399v1.

## 1. Exact source statement being matched

* DKSW Theorem 1.2 (text lines 200--233) is
  `Fitt (Nabla^Σ'_Σ) = (Θ_{Σ,Σ'} / 2^t)`, with
  `t = #(S_infty ∩ Σ')`. This is the normalized, odd-character
  Stickelberger element; raw integral smoothed coefficients do not by
  themselves supply this element.
* Theorem 2.4 (lines 378--444) converts its dyadic RW/Selmer calculation
  and the away-from-two Strong Brumer--Stark result into
  `Θ^#/2^(n-1) ∈ Ann((Cl^T(H)^-)∨)` (8), equivalently
  `Θ/2^(n-1) ∈ Ann(Cl^T(H)^-)` (9). The two localizations are used on the
  same class module. The dyadic argument uses a one-real-place choice with
  `t=n-1`, transpose/Selmer Fitting calculations, Lemma 4.21 and
  Proposition 4.7.
* The proof of Theorem 1.1 (lines 446--464) writes
  `P^(Θ/2^(n-1)) = (z) a^(1+c)` (10), then applies `1-c` and obtains
  `P^(Θ/2^(n-2)) = (u)` (11), `u=z^(1-c)`. It requires `n≥2` and cites
  classical Stickelberger separately for `n=1, F=Q`.
* A necessary final arithmetic step is implicit in the last two sentences
  of that proof: (11) has character readings `L/2^(n-2)`, whereas Theorem
  1.1(3) and the literal Lean endpoint have unscaled readings. For `n≥2`,
  replace `u` by `u^(2^(n-2))`. This preserves the congruence and archimedean
  conditions and multiplies every additive valuation/character reading by
  `2^(n-2)`. It is not optional normalization noise.
* `New/LiteratureInputs/DyadicUnitStatement.lean:45-60` asks for an actual
  `u : Hˣ` and four clauses: off-`p` finite valuations `1`, norm `1` under
  every complex embedding, the inverse-orbit character identity with
  `layerEulerReading`, and the congruence at every place above `q`.
  `DyadicUnitCoefficients` and `DyadicUnitAdapter` consume this predicate;
  neither produces it. The occurrence log is `SourceSearchEvidence.txt`.

## 2. New narrow checks by this member

### 2.1 Final-power arithmetic on actual finite places and smooth units

`FinalPowering.lean` proves
`DKSWAudit.exists_pow_smoothUnit_of_scaled_readings`. For an actual
`u : New.BrumerStark.smoothUnits H T`, an exponent `N`, exceptional finite
places `B`, and complex character readings `a,L`, it produces `u^N` with:

* membership in the same unchanged `smoothUnits H T`;
* valuation `1` at every finite place outside `B`;
* norm `1` under every complex embedding;
* character reading `L`, provided the input reading is `a` and
  `(N : ℂ) * a χ = L χ`.

The proof uses `WithZero.log_pow`, subgroup closure under powers, and finite
sum distributivity. It does not assume an annihilation theorem or the desired
unscaled unit. `FinalPowering.log` is a successful true Lean 4.36.0 build;
`#print axioms` reports exactly `propext`, `Classical.choice`, `Quot.sound`.
For the DKSW application take `N=2^(n-2)`. Member m4 independently obtained
the more explicit inverse-reading version in
`.ultramath/smx4zbdnr/m4/RefinedUnitPower.lean`; its log is also standard-only.
The overlap is acknowledged rather than counted as two independent advances.

### 2.2 The odd-prime strong-BS predicate is vacuous at two

`New/Congruences/FirstOrder/OddClasses.lean:1814` defines
`StrongBrumerStarkStatement ℓ E b` with an outer arrow `ℓ ≠ 2 → ...`.
Therefore `StrongBrumerStarkStatement 2 E b` has no dyadic mathematical
content. `SourceScopeAudit.lean` kernel-checks this by eliminating `2 ≠ 2`;
its successful log again has only the three standard axioms.

This is a **negative scope control**, not an annihilation result. In
particular `StrongBrumerStarkStatement.of_fitt`, `.of_fitt_rayClass`, and the
odd-prime `BrumerStarkCofinal` producers cannot fill Theorem 2.4's genuine
away-from-two input merely because their names mention full ray duals or
Fitting ideals.

## 3. First unproved arithmetic arrows

### A. General nonsplit dyadic Ribet/Fitting inclusion -- still missing

The determinant construction is real, but it does not evaluate the Fitting
ideal on the required word.

1. `New/Congruences/FirstOrder/RitterWeissStageScalarCaller.lean:101-111`
   proves `layerKernelDeterminant_fitting`, a `GeneratesFitting` statement
   for a genuine computed determinant `δ`.
2. The next theorem nevertheless assumes
   `hdiv : KernelWordDivisibility` (lines 118-134). This says precisely that
   `δ` divides `algebraMap ℤ[G] A word(θ)` for every admissible smoothed word.
3. `RitterWeissArchJoinMinus.lean:191-219`,
   `kernelWordDivisibility_iff_unmarked`, converts this to the equivalent
   unmarked-real-place Fitting membership. Its header explicitly says this
   Ribet inclusion is **not proved**.
4. `LayerGroupRingIndex.dyadic_fitt_markedEmpty_eq_span_of_le` takes
   `hle : fitt ≤ span θ`. Its class-number/length comparison can upgrade an
   inclusion to equality, not produce the inclusion. The same distinction
   applies to `RibetIndexComparison.span_eq`: it has an explicit `upper`
   divisibility premise.
5. `kernelWordDivisibility_of_split` is a genuine special proof when a
   depleted dyadic place splits completely: the word is zero in the minus
   ring. It does not cover a general nonsplit layer. A stale comment naming
   `kernelWordDivisibility_of_character_word_count` has no matching
   declaration; nonvanishing is not divisibility.

This matches the paper's division of labour. DKSW Theorems 2.15--2.16 and
§3 supply the inclusion using generalized Ribet, Hilbert cusp families,
Galois representations, local ordinary/irreducibility data and the
annihilator test. Theorem 2.7 then uses analytic class numbers to upgrade
inclusion to equality. The independent accepted J audit is in
`.ultramath/smx4zbdnr/m1/FittingCoreAudit.md`; in particular it identifies
`StabilizedGlobalInput` and its ordinary/irreducibility provisions as data
with definitions/consumers but no constructor in this source snapshot.
Presenting bases, Fitting base change, and character nonvanishing do not
fill this input.

**First missing edge:**
`nonsplit layer + raw smoothed θ  --[DKSW §2.7/§3 arithmetic]-->  KernelWordDivisibility`.

### B. Genuine away-from-two equation on the same class element -- missing

Theorem 2.4's `Z[1/2]` step is the full-dual Strong Brumer--Stark Fitting
result from DK13. It is not the odd-only guarded predicate discussed in
§2.2, and it is not the `S_2`-localized character conclusion of
`localizedAnnihilation_of_idelic`.

The exact coefficient consequences are already known:
`DyadicIntegralKernel.lean` says `Z_2`-tensor zero is equivalent to odd scalar
torsion; `AwayTwoIntegralKernel.lean` extracts a power-of-two scalar from
`Localization.Away 2` tensor zero; together they recover integral zero. The
`ZMod 3` control explains why the dyadic statement alone cannot remove the
odd factor. Direction D is developing the finite Pontryagin-dual transfer,
but the arithmetic full-dual membership feeding it remains an independent
input, not something derivable from the tensor equivalence itself.

**First missing edge:**
`DK13/full away-two strong BS on Cl^T(H)  -->  Away(2)-tensor zero for the same q`.

### C. Normalized full ideal/ray-class (9) -- not supplied by raw idelic annihilation

`dyadic_idelic_annihilation` correctly transports an assumed cone
annihilation to a `Z_2`-tensor-zero statement on an actual idelic minus
quotient. `localizedAnnihilation_of_idelic` then gives a dual/character
statement. Neither is yet integral `(9)`, nor does either construct the
normalized `δ = Θ/2^(n-1)` as an element of the required minus ring acting
on fractional ideals.

The normalization audit must retain all three distinctions:

* raw `word(θ)` versus normalized `Θ/2^(n-1)`;
* the full group ring acting on ideals versus its `(1+c)` quotient acting on
  the class-minus module;
* the one-real-place/Selmer source module behind Theorem 2.4 versus the
  all-archimedean or no-archimedean marked cones used in determinant/base
  change calculations. The factor `2^r` in
  `fitt_minus_layer_markedArch_univ` does not, by itself, identify the
  source's class module or the exact `n-1` normalization.

The new checked `m6/work/DyadicNormalization.lean` closes two genuine
algebraic pieces of this boundary. `exists_normalized_of_fitt_mul_two_pow`
extracts an actual `δ` in the unscaled Fitting ideal with
`δ * 2^k = θ` from the raw product membership. On the native minus ring it
proves `(1-c)δ=2δ` and, for `n≥2`, that `δ*2^(n-1)=Θ` implies
`((1-c)δ)*2^(n-2)=Θ`. Its six axiom rows are standard-only. This does not
prove the raw Fitting membership or choose the source class module, but it
confirms the exact scalar needed by the refined-unit power.

After both scalar-local inputs have been proved on the **same** element,
`DyadicMinusIntegral`/`DyadicRayClassIntegral` describe the required
integral lift and smooth-principal correction. They are not substitutes for
either input.

### D. `S_2` localization to the full DKSW class equation -- still an arrow

The checked transport in `.ultramath/smx4zbdnr/m5/IdeleIdealTransport.lean`
handles the full ray group with `S=∅`. The additional
`LocalizedRayCorrection.lean` proves that forgetting `S` is surjective and,
when a full divisor has localized class zero, returns

`d = principalDivisorOff(z) + s`, with `s` supported on `S`.

For `S=S_2`, this is exactly why the localized statement is not immediately
DKSW (10). An `S_2`-supported divisor remains and can affect the off-`p`
valuation conclusions. It cannot be discarded without the genuine
full/one-infinite-place argument (or a newly proved cancellation).

The newer `m5/FullRayPrincipalCorrection.lean` substantially closes the
**full-ray** transport after such an input is available. Given full idelic
`S=∅` dyadic annihilation, it constructs a representative `Dθ` of the exact
weighted Galois twist sum, an odd `m`, original smooth `z`, and divisors
`a,ca` with `[ca]=[a]^c` and
`m•Dθ = divD z + (a+ca)`. Given additionally a power-of-two zero on that same
transported minus class, `exists_smooth_principal_correction_of_idelic_and_two_pow`
returns the unscaled full divisor correction. All five printed declarations
have standard axioms only. Thus the remaining feed is specifically a full-
ray dyadic input plus the same-class away-two relation; the currently broad
source theorem is `S_2`-localized and cannot simply be substituted for the
former.

## 4. Checked downstream components and what they consume

These components materially narrow the remaining work, but none removes the
preceding arithmetic inputs.

| Edge | Exact checked result | Remaining input |
|---|---|---|
| full idelic dyadic zero to full divisor correction | m5 `FullRayPrincipalCorrection.lean`: exact transported twist-sum representative, odd-scalar `m•Dθ=divD z+(a+ca)`; same-class two-power zero upgrades to unscaled `Dθ=divD z+(a+ca)`. Standard-only log. | Full `S=∅` idelic dyadic input and genuine away-two relation on the same class; current `S_2` input is not enough. |
| raw product membership to normalized scalar | m6 `DyadicNormalization.lean`: actual `δ∈I`, `δ2^k=θ`; `(1-c)δ=2δ`; normalized `(11)` scale for `n≥2`. Standard-only log. | Raw Fitting membership and the correct source module/class descent. |
| literal `(9) → (10)` | m8 `LayerPrincipalCorrection.lean`: on actual dyadic fractional ideals, the two-stage minus annihilation gives original smooth `z` and ideal `a` with `δ•P=(z)+(1+c)•a`. Standard-only log. | Genuine normalized full-class `h9`; `P` must be the selected ideal. |
| `(10) → refined unit/(11)` | m12 `UnitFromPrincipalCorrection.lean`: constructs `u=z/cz`, proves the principal-ideal equation, pointwise `-log valuation` formula, all complex norms `1`, and smooth congruence; specializes to actual layer conjugation. Standard-only log. | Actual `(10)`, not a generic principal ideal. |
| raw divisor to characters | m9 `ThetaDivisorReading.lean`: identifies the explicit word with `inverseClassTheta`; on a free orbit, an honest `divMap u = word(θ)•P` gives all orbit coefficients and the character sum; also proves the trivial zero from `c`-evenness. Standard-only log. | The honest raw-word principal equation and analytic Euler dictionary. |
| refined to unscaled reading | m4 `RefinedUnitPower.lean` and the independent generic m2 check above. | The refined unit and the exact scale `2^(n-2)`. |
| raw coefficients to Euler value | Source `DyadicLValueDictionary.dyadic_theta_all_complex_readings` proves the raw finite character sum equals `layerEulerReading`, including the trivial dyadic depletion zero. | This module is not in the current object cache; see §7. The unit-side equation still has to be assembled. |

The local finite-place/archimedean/congruence work is therefore no longer a
conceptual obstruction. The obstruction is supplying the true global
principal equation with its exact scalar and then joining it to the literal
quotient group and analytic statement.

## 5. Residual literal-endpoint dictionaries (not deep inputs, but not completed)

The new unit/divisor components mostly use `GAL = RibetLayerGroup`, the actual
finite automorphism group. `DKSWDyadicUnits` instead sums over the profinite
quotient `Q = RibetLayerQuotient` and acts by `layerQuotientRestriction`.
Final assembly must:

1. reindex characters and the finite sum through
   `layerQuotientEquiv`/`layerQuotientRestriction`, using
   `layerLabelEquiv_layerQuotientRestriction` for the raw coefficients;
2. transport `principalIdealOff`/`idealDivisorOff` to the `divMap` equality
   consumed by m9;
3. identify `w ∈ layerPlacesAbove 2 E b q`, defined by the tower
   `(w.below E).below F = q`, with the endpoint's direct `w.below F = q`
   under `layerBaseAlgebra`;
4. obtain off-`p` valuations from the raw word divisor's support, not just
   from an abstract support-zero lemma;
5. retain the premise order `HasUnitSubStar → ∀q ... → ∀p ... → ∀P ...` and
   the trivial-stabilizer condition without moving it into an instance.

These are genuine assembly obligations. They are much smaller than A--D but
should not be hidden in a claim that a unit lemma in a different group is
already `DKSWDyadicUnits`.

## 6. `n=1` versus the specialized `HasUnitSubStar` endpoint

The source-general theorem still needs classical Stickelberger for
`n=1,F=Q`; the current Jacobi-family work is not yet that complete theorem.
However, it is not a missing case of the **literal specialized endpoint**.
`New.HasUnitSubStar.two_le_numInfPlaces`
(`Lib/General/NumberTheory/LatticeCovolumes.lean:1280`) gives at least two
infinite places of `E`. Combining

`[E:Q] = 2 * #InfinitePlace E` and `[E:Q] = 2 * [E^+:Q]`

yields `[E^+:Q] ≥ 2`. Thus `n=1` is impossible under the endpoint's initial
`HasUnitSubStar E` premise. The `n≥2` power normalization can therefore be
used throughout the specialized assembly. This does not eliminate the
requested source-general classical case.

## 7. Cache and axiom boundary

* Freshly compiled here: `FinalPowering.lean`, `SourceScopeAudit.lean`, both
  through `compile.sh` under Lean 4.36.0 and the Lake-derived pinned path.
  Their logs contain successful standard-only axiom reports.
* Focused source scans found no `sorry`, `admit`, new `axiom`, `opaque`,
  `unsafe`, or `native_decide` in the reviewed DKSW source areas. The same
  scan is clean for the downstream files listed in §4.
* Direct elaboration of the literal endpoint is presently blocked by absent
  objects `New/LiteratureInputs/DyadicUnitStatement.olean` and its direct
  imports `New/Congruences/FirstOrder/RibetLayerEuler.olean` and
  `RelSymbolUnramified.olean`. `Probe.log` records the original failure.
  `RitterWeissStageScalarCaller`, `RitterWeissArchJoinMinus`, and
  `BrumerStarkTheta` are also source-read here, not claimed as fresh builds.
  The quotient-equivalence API is in `DyadicWordNonvanishing`, likewise not
  among the two required-layer artifacts. These modules are genuinely needed
  for a literal endpoint/axiom build; no independent closure build was
  launched.
* Other members' logs and source terms were inspected for the components in
  §4, but this report does not claim that m2 independently replayed every
  member's full local dependency set. Each coordinator integration still
  needs its own build and `#print axioms` check.

## 8. Condensed DAG

```
raw smoothed integral θ and character values                         [proved/source]
        |
        +-- nonsplit unmarked Ribet/Fitting inclusion                [MISSING A]
        |          -> KernelWordDivisibility -> raw dyadic idelic zero
        |
full raw dyadic idelic zero ------+                            (feed still missing)
DK13 full-dual Strong BS away from 2 --> same-class two-power relation [MISSING B]
                                   |
                                   +--> full divisor correction [m5 conditional proof]
normalized class descent -----------------> integral full (9)  [MISSING C,D]
raw product membership -> δ and exact powers of two             [m6 proved]
                                                              |
normalized h9 -> (10) -> refined u=(z/cz)                  [m8,m12 proved]
                                                              |
             +--> local norms, congruence, support/readout  [proved pieces]
             +--> raw orbit coefficients/characters       [m9 + Euler dictionary]
             +--> final ^2^(n-2) and Q/GAL assembly       [power proved; assembly open]
                                                              |
                                                DKSWDyadicUnits (NOT proved)
```

No conditional implication in this DAG is being marketed as the unit
theorem, and no desired `h9`, `hfit`, normalized `δ`, or unit is assumed by
either new checked declaration.
