# Coordinator review of the final four reports from `smx3a2pac`

**Review status: accepted only in the explicitly bounded scopes below. This is not a review certifying `rank_elkies28`.** All four submissions were judged by reading their mathematical claims and replaying their controls in fresh `.scratch/coordinator-review-smx3a2pac/` copies. No source files in member directories were edited by these replays.

## m3 — scoped totally-real ERH compatibility/source audit

- Replayed `python3 scripts/test_audit_import_closure.py` and `audit_import_closure.py` in a copy. The output JSON is byte-identical: 8,120 local modules, three External axioms, no `Challenge`/`Solution` in the import closure, and 1,028 unexpanded Mathlib imports.
- Read the actual `totallyReal_poleRemovedZeta`, `normRayClassChar`, `entireRayHeckeL`, entire-continuation and completed-zeta functional-equation declarations. Taking the norm character of the trivial modulus-1 Dirichlet character is the claimed pole-removed Dedekind zeta specialization; it is not the full critical-strip statement without the functional equation.
- Checked the mathematical compatibility: K is totally real, so an unramified quadratic extension at finite and infinite places is also totally real. The trivial-character conclusion on K and L, followed by the completed-zeta functional equation, supplies the quadratic Dedekind-GRH input used by the BDF generation argument.
- This is a static source and statement audit, not a Lean 4.36 build, `#print axioms`, a comparison-kernel check or an independent audit of the 73-page proof. The three External literature axioms remain and rule out direct use under the exact target's no-extra-axiom requirement.

**Verdict:** accepted as the scoped compatibility and source audit; rejected any interpretation as the final rank or Lean theorem.

## m6 — odd-numerator criterion and finite Tate-2 controls

- Independently checked the valuation argument: if the reduced nonzero B has odd numerator, its 2-adic valuation is strictly less than 1, regardless of denominator parity; the error term 2H of A29 has valuation at least 1. Their sum is therefore nonzero. Zero or even numerator leaves the possible cancellation inconclusive.
- Replayed the exact four-symbol controls in Sage/eclib. The stored per-curve log is byte-identical: 179 models in 132 isogeny classes, all with the same-index congruence; 74 models in 54 classes have odd reduced numerator. This is a finite control set, not an Elkies value or statistical evidence.
- Replayed and compared the four integer cusp certificates and JSON. They have determinant Q, the stated cusp-to-infinity equations, and no attempted numerical modular-symbol value.
- The isolated Fourier-tail estimate remains roughly 2.81665e74 terms at the unrounded unit-error calibration. Pollack–Stevens still requires a classical eigensymbol. Neither was used as a false shortcut.

**Verdict:** accepted as the stronger parity criterion, finite positive controls and integer cusp inputs. No Elkies B, mathematical rank upper bound or Kato Lean formalization was obtained.

## m7 — exact model/parser/norm certificate and sampled ideal identities

- Re-ran `sha256sum -c EVIDENCE_SHA256SUMS` and the complete `./reproduce.sh` in a copy. Exit status 0, approximately 23.6 seconds. Canonical relations, generated prime lists, model/parser JSON and sample input/manifest files match the stored files byte for byte.
- Checked the exact polynomial change of variables and discriminant calculations. The two expressions for the reduced norm were checked over all 149,155 final retained inputs; every reduced denominator divides the leading coefficient.
- The generated completely-split prime sets are identical to m1's after allowing for their different treatment of the special prime 3. All 133,640 nonrational input pairs also match.
- Replayed the exact 8,225 principal-ideal HNF identities and 106,261 non-index root checks. m7 does not claim to have checked all ideals or computed a full nullspace.

**Verdict:** accepted in that finite scope. A later coordinator computation, reported separately in `FullMatrix/README.md`, extended the principal-ideal check to all retained relations.

## m8 — conditional Brumer–Kramer/BDF assembly

- Re-ran the complete `checks/run_all.sh`. The local bad-prime and Belabas interval logs, plus the ideal-decomposition TSV, are byte-identical to the submitted files.
- Checks include all twelve bad primes, minimality/reduction types, u=2 and n=6 from the three degree-one primes at 3, 18,021 small rational primes, 18,013 independently recomputed unramified splitting types, and a directed interval lower bound approximately 0.10435377885 for S(200440)-D.
- Examined the class-field direction: a quadratic quotient character gives zeta_L/zeta_K, and small primes generate Cl/2Cl under the relevant quadratic-character zeros hypothesis. Restriction to degree one preserves generation in this cubic field by the f=2/f=3 argument.
- Verified that a right-nullspace bound requires generation. Deleting nonempty relation columns without first deleting incident rows would be unsound. Deleting only empty columns above the generating threshold is safe once those norms are certified.

**Verdict:** accepted as the conditional assembly and finite interval/local certificates. It does not instantiate GRH or the matrix by itself. Direct Brumer–Kramer access was blocked by a human challenge, as explicitly disclosed; KSW Proposition 3.1 and the modern Das–Jha restatement were used instead, without access-control bypass.

## Remaining boundary

All four accepted results are partial. They do not supply an exact `OMA.solution`, a Lean proof of the original theorem, an Elkies four-symbol value or a no-extra-axiom totally-real Dedekind ERH package. The finite matrix advance is recorded separately and does not remove the quadratic Dedekind-GRH hypothesis needed for ideal-class generation.
