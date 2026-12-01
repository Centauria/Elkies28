# Formal-layer audit of the conditional Elkies28 delivery

m2, swarm `smx4h0ntw`, direction d2. Audit time: after `checks/TotallyRealERHInterfaces/`
was written; `research/elkies28-rank/conditional-report.md` **did not exist** while this
audit ran, so nothing below reviews that file.

Method: source reading plus my own Lean 4.33.1 compiles of six existing modules against
the VM's Mathlib oleans and the existing `.scratch/descent-export` cache (dependencies
loaded from olean, the audited modules rebuilt from source into
`.ultramath/smx4h0ntw/m2/build/`). No 4.36 build, no class-group/`bnfinit` run, no rank
search, no matrix rerun. Raw output: `recompile.log`.

## 1. What I verified myself (compiled from source, axioms only standard)

Every module below exited 0 and every printed declaration has axiom list exactly
`[propext, Classical.choice, Quot.sound]`. Since `sorry` would surface as `sorryAx` and
`native_decide` as `Lean.ofReduceBool`, the axiom print also excludes those; an explicit
grep for `opaque`/`sorry`/`admit`/`native_decide` in these files returns 0 hits.

| module | declarations axiom-checked |
|---|---|
| `formal/RealKummerKill.lean` | (dependency of the next line) |
| `formal/RealSignClosure.lean` | all 10 `#print axioms` in the file, incl. `exists_pairSignFunctional_killing_normMu`, `twenty_nine_le_dimNormSel`, `thirteen_le_localized_class`, `localized_class_not_le_twelve`, `rank_elkies28_le_28_of_localized_class13`, `rank_elkies28_eq_28_of_localized_class13` |
| `checks/TotallyRealERHInterfaces/sources/CriticalStripCertificate.lean` | `dedekind_criticalStrip_of_right_halfplane_and_reflection`, `dedekind_xi_factors_ne_zero`, `dedekind_criticalStrip_of_report_data` |
| `.../sources/ERHGenerationApplication.lean` | `finrank_le_thirteen_of_surjective_of_ker_eq` (+ quotient form) |
| `.../sources/LocalizedThirteenInterface.lean` | `inducedMap`, `inducedMap_surjective`, `classTorsionRank2_le_thirteen_of_localization_certificate` |
| `.ultramath/smx49f8oy/m1/ClassCharacterDimTwo.lean` (sha256 `c74aabc51d8f…`) | `independent_pair_of_character_evaluations`, `finrank_span_three_eq_two_of_character_evaluations` |
| also re-checked | `Elkies28.E28Norm.dimNormSel_le_sixteen_add_localized_class_of_26_places`, `Elkies28.E28Norm.rank_elkies28_eq_28_of_26_places_and_localized_class13_of_kummer_kill` |

## 2. The strongest conditional statement that actually exists

Verbatim `#check` (whitespace flattened):

```
Elkies28.RealSignClosure.rank_elkies28_eq_28_of_localized_class13 :
  SelmerUnitClass.classTorsionRank2
      ↥((Elkies28.NormalFactor.FactorPrimesAbove ElkiesDescent.e28Normal
            (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) Elkies28.E28Norm.e28Factor).integer
          (AdjoinRoot ↑Elkies28.E28Norm.e28Factor)) ≤ 13 →
    Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkies28.Point = 28
```

**One** hypothesis. Discharged inside, with the same standard axioms:

* the 26-place count — `Elkies28.PrimeAbove26.ncard_primesAbove_eq_26`, a theorem
  (no hypothesis), assembled from eleven fibrewise `card_primesOver` results;
* the nonzero Kummer-killing functional — `exists_pairSignFunctional_killing_normMu`
  (built from ordered real roots of the monic RHS cubic and the normalized derivative);
* the lower bound `28 ≤ finrank` — `OMA.solution`, a real theorem at
  `checks/LowerBoundLocal.lean:8170` (not an axiom, not the target statement);
* everything else algebraic.

Its unconditional companion is `thirteen_le_localized_class : 13 ≤ (the same
classTorsionRank2)`. Hence:

1. the single hypothesis is equivalent to `classTorsionRank2 (S_B.integer K28) = 13`;
2. `localized_class_not_le_twelve` **refutes** the older `g_S ≤ 12` target
   unconditionally (given `OMA.solution`);
3. the constant `16` in `dimNormSel ≤ 16 + g_S` is not fitted:
   `16 = 29 − 13`, where `29 = dimE28UnitSquare` comes from the 26-prime count
   (`UnitSpaceBridge.lean:39`) and `13 ≤ dimUnitNormRange` from the 12 rational
   bad primes (`HimClosed.lean:33`, `ScalarNormImage`). Both are Lean theorems.

The system is tight and consistent: `29 ≤ dimNormSel ≤ 16 + g_S` with `g_S ≤ 13` forces
`dimNormSel = 29`, `g_S = 13`, `dimUnitNormRange = 13`.

## 3. Fidelity of the four objects the brief flagged

**(a) `hgen` → `g_{S0}`, no object slip.** `LocalizedClassInterface.lean:87-113` takes
`hgen` about `Additive (ClassGroup R)` with `R` the plain ring of integers, `hkill` for
the deleted columns, a relation matrix on the *full* ordinary factor base, and concludes
about `S.integer K`. The numeric payload form
(`classTorsionRank2_integer_le_fifteen_of_restricted_payload`, `:115`) fixes
`n = 92621, m = 92638, k = 92606`. So "15" is provably a statement about the
S₀-localized class group, never the ordinary one — the 15/20 conflation flagged in
`LocalizedAudit.md` §4 is really avoided in Lean. The 17 removed columns are legitimately
handled by `hkill` only; the 3 cubic inertial small primes stay in the kept set, so no
generation is lost.

**(b) exact kernel `W`, not `dim W` alone.** `LocalizedThirteenInterface.lean:39-56`
requires **both** `LinearMap.ker ((inducedMap e).toZModLinearMap 2) = W` and
`finrank W = 2`, and `ERHGenerationApplication.lean:29-38` proves the quotient bound from
`ker = W`. There is no dim-only shortcut in any statement I read. Correct as designed.
Caveat: `W` is a *hypothesis*, and the field-theoretic content (two characters of
`Cl(O_{K,S0})/2` with Frobenius parities `(1,1,0)`,`(1,0,1)`, the derivative relation
`[r₁]+[r₂]+[r₃]=0` after localization) is external exact arithmetic; Lean holds only
`finrank_span_three_eq_two_of_character_evaluations`. The localized relation is sound
because `(h'(θ)) = J_small·r₁r₂r₃` and `J_small` is S₀-supported.

**(c) degree-two reductions.** The cubic degree argument is correct: `f_P = 2` forces the
second fibre to have `e = f = 1`, so `[P]+[P'] = [(p)]` and `[P] = [P']` in `C/2C`; the
case only occurs at unramified `p` (since `e·f ≤ 3`). In the *localized* step this needs
`p ∈ S₀`, which holds for the small primes (7, 11, 13, 2) where it is used; at the three
big primes the operative relation is `(p) = r²u`, giving `[u] = −2[r] = 0` in `C/2C`.
No defect found.

**(d) raw `LSeries` vs continuation.** Handled honestly. `CriticalStripCertificate.lean`
proves an implication with `hPZ : P s = (s−1)·Z s` (`s ≠ 1`), `hΞ` (exact eq. (1.2)
normalization with `Gammaℝ`, `Gammaℂ`) and `hfe` as explicit premises; it does not
identify Mathlib's raw `NumberField.dedekindZeta` with `Z`. `ERHAudit.md` §2 states the
hazard itself. Two premises remain open: `P_F = (s−1)Z_F` and the identification of
`exists_completedDedekindZeta_fe`'s `Λ` with that same `Z_F` on a connected domain.

**(e) normalization of the curve.** No object error. `ElkiesDescent.e28Normal`
(`NormalDescent.lean:7-9`) *is* `elkies28.toCharNeTwoNF • elkies28`, so
`e28Normal.Point` is definitionally the target of `Point.equivVariableChange`; the
finrank transfer is proved, not assumed. The RHS cubic is monic by construction
(`rhsCubic = ⟨1,a₂,a₄,a₆⟩`, `Cubic.toPoly = W.f`), so "monic model" is accurate. The
class-group side is the **cubic** field (`AdjoinRoot e28Factor`, degree 3) bridged to
`K28Cubic.K` by `cubicX_algEquiv_K`; "K28" is the rank-28 curve's cubic field, not a
degree-28 field — worth saying explicitly in a public report.

## 4. Concrete corrections (file:line)

**C1 (must-fix before publication).** About ten conditional interfaces still carry a
`g_S ≤ 12` hypothesis, which `RealSignClosure.localized_class_not_le_twelve` now refutes
unconditionally: `ScalarNormConsumer.lean:48`, `NormUnitFullAdapter.lean:49`,
`HimClosed.lean:55`, `BadPrimeFibreProgress.lean:62,93`, `RemainingTwoInputs.lean:52,75`,
`NormUnitClosingAdapter.lean:70,83,95,108,123`, `UnitSpaceBridge.lean:95`,
`LocalizedClassInterface.lean:162-173` (the three-extra-relations route) and
`LocalizedClassNoGo.lean:174-178` naming the obstruction. A conditional theorem with a
false hypothesis is vacuously true and carries *no* information about the curve. A
delivery must cite only the `≤ 13` form; citing `rank_elkies28_eq_28_of_localized_class13`'s
`≤ 12` siblings would be a real logical error, not a stylistic one.

**C2.** `checks/ClassCharacterDimTwo/Claim.md` says the final step "is compiled in
`ClassCharacterDimTwo.lean`", but that directory contains **no** `.lean` file; the only
copies are `.ultramath/smx49f8oy/m1/` and `.../m3/` (identical sha256 `c74aabc51d8f…`).
A public reader cannot compile the claim from the checked directory.

**C3.** `checks/TotallyRealERHInterfaces/README.md` (combined-evidence paragraph)
compresses the chain as `ERH → BDF/mod-two generation → g_{S0} ≤ 15`. In fact `15`
needs the *external* restricted rank certificate (rank ≥ 92606 in 92621 columns, matrix
149155 × 92638) plus `hkill`; ERH + BDF alone give generation, not the number. The
ordinary `g ≤ 20` (rank 92618, nullity 20) is an intermediate that is not on the final
chain at all. Recommend spelling the two finite inputs out separately.

**C4.** Five different `classTorsionRank2` definitions exist in the corpus
(`SelmerUnitClass` ring-level `2`-torsion; field-level ones in `ClosedSelmerAssembly`,
`K28Cubic`, `UpperGapUnified`). The final chain uses only the ring-level one, and its
statement matches `dimNormSel ≤ 16 + …` term for term. Any report quoting `g ≤ 20` from a
field-level version must also cite `FieldTransport`/`K28NormalClassAdapter`; mixing them
silently would be an object error.

## 5. Category verdicts

* **Completed Lean, re-verified by me:** the six modules of §1. Everything they state is
  machine-checked with standard axioms only.
* **Computation-only external arithmetic (accepted, not re-run by me):** 149155 × 92638
  matrix, rank 92618/nullity 20 (`FullMatrix/PackedRank.log`); restricted rank 92606 in
  92621 columns; 92945 labels → 92638 kept, 307 dropped with min norm 504817; 18106 small
  prime ideals, 18103 degree-one reductions, 3 inertial; BDF sum margin
  `0.10435377885002731…` with 18300 summands; the two class characters and their parity
  rows; the derivative relation. None of this is in Lean.
* **Literature / unformalized:** `External.averagedColmez` (= hAvg), `External.dasguptaKakde`,
  `External.dkswDyadicUnits`; the critical-strip reflection that the Axiom paper itself
  excludes (Appendix A.4, printed p.71) from its seven public theorems.
* **Unbuilt / unreviewed:** Axiom at commit `c578e9b1…` (`lean-toolchain` 4.36.0) and its
  whole development. I did not build or review it.

## 6. Defensible public wording

> Assume GRH for the Dedekind zeta functions of K28 and of its everywhere-unramified
> quadratic extensions (all totally real), and accept the pinned exact finite
> computations listed above. Then `dim_{F2} Cl(O_{K28,S})[2] = 13` and the Mordell–Weil
> rank of Elkies' curve is 28. The final implication `g_S ≤ 13 ⟹ rank = 28` is
> machine-checked in Lean 4.33.1 with only `propext`, `Classical.choice`, `Quot.sound`.

Not licensed by anything I saw: an unconditional rank statement; an all-field ERH claim;
`Hasse–Weil`/`BSD` as a substitute; "proved in Lean" for the ERH or the class bound; or
any citation of the `≤ 12` interfaces.

## 7. Direct review of `research/elkies28-rank/conditional-report.md`

The file appeared at 09:10 UTC (19,752 bytes) after §1–§6 was drafted; I read it in full.
Verdict: the mathematical claim and its separation into analytic hypothesis / finite
computation / Lean-checked implication match what I verified independently. Four
corrections, one of which is a wording defect that would mislead a reader.

**R1 (wording, fix before circulation).** §1 line 5-6: "the unconditional `OMA.solution`
remains unproved". In this repository `OMA.solution` is *the lower bound theorem*
`theorem OMA.solution : 28 ≤ Module.finrank ℤ …elkies28.Point` at
`checks/LowerBoundLocal.lean:8170`, and it *is* proved (its axioms are the three
standard ones; I re-derived this transitively through
`rank_elkies28_eq_28_of_localized_class13`). Read literally the sentence denies a proved
theorem. Say instead "the unconditional *equality* target remains unproved", and
distinguish it explicitly from the Lean constant `OMA.solution`. The same collision
recurs in `checks/RealSignClosure/README.md:48-49`, which gets it right, so the master
report is the one to fix.

**R2 (traceability).** §3 Step D line 198: "At 7,11,13, `(p)` makes the degree-two
partner redundant mod 2". The Lean fibre counts are: 2 → 2 primes
(`K28PrimeTwo.lean:261`), 3 → 3, 5 → 3 (`K28PrimeFive.lean:289`), 7 → 2
(`K28PrimeSeven.lean:314`), 11 → 2 and 13 → 2 (`K28PrimeElevenThirteen.lean:105,180`),
17 → 2, 19 → 2 (`IntermediateFibres.lean:88,103`), 48463 → 2
(`K28RepeatedRoots.lean:95`), each big prime → 2; sum 20. For 11 and 13 the proof
exhibits an explicit linear × quadratic factorization, so "one degree-one plus one
degree-two prime" is genuinely proved there. For **7** (and 17, 19) the module proves
only "2 primes above `p`"; whether the shape is `(1,2)` or `(2,2)` is not recorded in the
module I read. Consequently the number **17** (degree-one small-bad columns) is *not
derived* in any audited receipt: from the proved counts it can only be bounded,
`12 + n₁(7) + n₁(17) + n₁(19) ∈ [15,18]`, so 17 is attainable but unverified without a
per-prime shape receipt. Recommended: cite the factorization shape per prime, or drop
the "17" to "the degree-one small-bad columns, 15–18 by the proved fibre counts" and
recompute the restricted rank accordingly. This is a traceability gap, **not** a
contradiction — the counts as printed are mutually consistent.

**R3 (wording).** §3 Step C line 159: "The original KSW factor base has 92,945
degree-one prime columns". The receiving report says "92,945 saved column labels", and
nothing in the audited files shows all labels are degree-one. Recommend the second
wording; the load-bearing number is 92,638 kept / 307 dropped, which is verified.

**R4 (citation hazard).** The report links `formal/LocalizedClassInterface.lean` as "the
abstract consumer" (§3 Step D) and `checks/LocalizedClass/README.md`. The first contains,
besides the sound `≤ 15` payload interface, a `classTorsionRank2_integer_le_twelve_of_three_extra_relations`
(`:162-173`) whose numerical premise is now impossible; and roughly ten `≤ 12`
hypotheses remain across `formal/` (§4 C1 of this audit). The master report's own
sentence "the remaining unconditioned numerical input is precisely `gS≤13`, not
`gS≤12`" (§3 Step F) is correct and should be the only such statement a reader carries
away; the linked files should be annotated or the links narrowed.

**Confirmed against my own checks** (no correction needed): the single-premise endpoint
(§3 Step F, §4 table, §5.7); `dim NormSel ≤ 16 + gS` with `16 = 29 − 13` and its use in
`rank ≤ dim NormSel − 1 ≤ 28`; `gS ≥ 13` unconditional; the 26-place count as a Lean
theorem; the continuation/reflection gap as stated in §5.3 (identical to what
`CriticalStripCertificate.lean` actually assumes); "no BSD, no Hasse–Weil GRH" (§1);
γ-factor normalization `Ξ(s)=s(1−s)D^{s/2}Γℝ^{r₁}Γℂ^{r₂}Z` (§3 Step A) which is exactly
the `hΞ` of the checked certificate; and the explicit statement that the Axiom
development was neither rebuilt nor fully reviewed (§5.1).
