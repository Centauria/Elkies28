# Descent proof: statement, Lean and scope audit

**Status: a compiled, scoped descent theorem, not a proof of `rank_elkies28` or an unconditional upper bound.** The source is `formal/DescentToSelmer.lean`; this is independent of all failed exploratory drafts in `.scratch/descent-assembly/`.

## What is proved

1. For a finitely generated integer module A and a finite F2-vector space M, an additive map A→M whose kernel is exactly 2A gives
   `Module.finrank ℤ A ≤ Module.finrank (ZMod 2) M`.
   No freeness, torsion-freeness or Mordell–Weil upper bound is assumed.
2. For an elliptic curve W over a number field F, with the exhibited elliptic and IsCharNeTwoNF instances, and a Dedekind-domain/fraction-field parameter R, the descent map lands in the actual subgroup W.selmerGroupA R S defined in LowerBoundLocal. Given the theorem's two local conditions on every place outside S, finiteness of S and the listed finiteness/finitely-generated-units hypotheses for all factors of the curve cubic, the conclusion is
   `finrank ℤ W.Point ≤ finrank (ZMod 2) (Additive (W.selmerGroupA R S))`.
   The scalar-module instance is made explicit with `letI` in both statement and proof, rather than assumed as a free parameter elsewhere.

This is a real descent step with standard Lean dependencies, but it identifies neither this finite closed Kummer approximation with the global Selmer object in the precise Brumer–Kramer/KSW count nor K with the required cubic 2-division subfield. Those are still substantive inputs, as are `Selmer ≤ g+8` and `g≤20`.

## Checks performed by the coordinator

### Generic cardinality argument

- The kernel hypothesis is converted into the first quotient isomorphism between ModN A 2 and the image. Unlike an arbitrary injection, this uses the supplied complete kernel statement, so no quotient dimension is lost.
- The image cardinality is bounded by that of M by its subtype injection. The target is finite via Fintype, so its cardinality is `2^(finrank (ZMod 2) M)`.
- `ModN.natCard_modN` supplies `|A/2A| = 2^(finrank ℤ A) |A[2]|`. Only positivity of the torsion factor is used: `2^r ≤ 2^r |A[2]|`. The argument does not need the stronger, initially troublesome equality between the torsion subgroup's dimension and rank A.
- Positivity uses a finite target based on the supplied finitely generated Z-module structure. No infinite-cardinality zero can silently destroy the required positivity of the torsion factor. Conclusion then follows from injectivity of powers of two.
- A check in a separate scratch assembly gave the same generic proof with no native_decide or custom assumptions. The exported copy was built from the actual original lower-bound source.

### Concrete descent map

- `additiveMu` uses Stoll's original μ, not an invented period or unit map. Range inclusion in selmerGroupA is supplied by `range_μ_le_selmerGroupA` under precisely the two local hypotheses in the theorem signature.
- Both directions of the kernel statement are checked: a zero additiveMu output implies the μ kernel; `ker_μ_eq` and the additive-to-multiplicative subgroup conversion then produce an element of 2W.Point, and the reverse implication constructs a zero output directly. The map_zero and map_add obligations are also checked on the same multiplicative law.
- The unwieldy conversion recurrence is not merely described by a comment: the Lean statement itself retains these requirements and is checked by elaboration.
- The subtype Selmer target inherits a genuine F2 structure because every ambient unit-square-class element has square one, by `WeierstrassCurve.Affine.M.sq_eq_one` (equivalently mul_self). Transport through Additive.toMul/ofMul and the subgroup coercion was compiled, not assumed from a name.
- Mordell–Weil finite generation comes from the locally compiled `fg_point_of_numberField`, not the upstream `mordell_weil` left as sorry. The finite Selmer approximation from hS and the group/module finiteness hypotheses remains explicit in the theorem's premises.

### Independent module build and axioms

- The original lower-bound file hash is `8b7d3ca7368f7c58c365682d8ac91e8f28272bf1221c7b1d3f459d1ccf814a19`. It was compiled unchanged to a separate olean: 34.36 seconds, maximum RSS 7,900,724 KiB. The scratch exploratory file was verified to retain the original file as an exact prefix.
- The 137-line exported module has hash `6b82c1cc282179fe4382c8a736ab7d18afb3655d000e9fa5f68d51de3dd2f12f`. It took 2.78 seconds and 6,827,100 KiB maximum RSS to compile against the original olean.
- `checks/DescentToSelmer.log` reports exactly `[propext, Classical.choice, Quot.sound]` for both core theorems.
- No axiom declaration, sorry or native_decide appears in the final source. The only diagnostics are local style suggestions that let could replace letI in proof-only propositions, not elaboration failures or proof axioms.

## What remains to be checked or proved

- This does not set F=ℚ, W=Elkies28 and R=Z, choose and verify the finite bad-place set S, and discharge its two local and factor-unit hypotheses at that instantiation. The theorem is valid with those conditions available; producing them for the actual model and the intended Selmer/KSW identification is separate work.
- It does not prove Brumer–Kramer in any form, nor link the closed Kummer approximation to the actual dimension used in the precise `dim Sel₂ ≤ g+8` Brumer–Kramer count.
- It does not construct K28, prove its cubic-degree and 2-division identification, translate C/2C into this exact Lean classTorsionRank2 object, or prove g≤20 in Lean.
- The finite matrix computation remains a mathematical computational certificate, not an end-to-end kernel verification of the full classical arithmetic geometry. Quadratic Dedekind GRH is still needed for the small-ideal generation step, with its own accepted source limitations and three External literature axioms.
- A model-family check of this newly written module was requested separately. Until it has been read and judged, the checks recorded here are compilation, recomputation and the coordinator's statement audit, not an independent model endorsement.

The original target still has no `OMA.solution`, and these facts do not change the ledger gate from `NOT YET`.


## Follow-up: actual Elkies normalization and iteration boundary

The original curve has `a₁=a₃=1`, so the normal-form hypothesis is false for it. `checks/NormalFormTransport.lean` verifies that contradiction directly and also compiles the explicit canonical normalization and the integer-finrank equality supplied by `Affine.Point.equivVariableChange`. Thus a model-isomorphism is genuinely required; the gap is not avoided by a name substitution.

The new `formal/NormalDescent.lean` completes that adapter rather than merely suggesting one. It constructs `e28Normal` from the canonical `toCharNeTwoNF`, supplies normal-form and instance data, uses the finite bad-prime set and its standard local hypotheses, and transports integer finrank through the explicit additive equivalence. `rank_elkies28_le_normalSelmer` therefore applies to the original point group, with a closed normal-form Selmer approximation. It printed only `propext`, `Classical.choice` and `Quot.sound` and compiled in 2.12 seconds (6,780,728 KiB maximum RSS).

This addition still makes no numeric dimension claim and no Brumer–Kramer or K28 identification. In particular, an attempted direct application to the pinned non-normal model would be invalid, but the separate normal-form transport above is now compiled rather than merely outstanding. The state of the target is unchanged.
