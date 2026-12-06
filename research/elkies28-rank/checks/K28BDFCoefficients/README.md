# Direction E: exact BDF constant and prime-coefficient components

## Scope

This is **not** a proof of the full `S(200440) > D(K28)` inequality, ordinary
class generation, integral kernel exactness, or a class number. It discharges
the non-prime-sum numerical constants and proves semantic coefficient identities
for the literal prime-power sum. The full 18,300-term finite evaluation remains
open.

## Fresh declarations verified

`src/K28BDFConstantCertificate.lean` defines Catalan's constant by its standard
alternating series and proves:

* `catalanConstant_lt_twentyThree_twentyFifths : catalanConstant < 23 / 25`.
  Seven alternating terms and the library's alternating-series bounds suffice.
* `log_K28_discriminant_upper : Real.log K28Cubic.Dfield <
  395725724441 / 1250000000`.
* `eulerConstant_lower : 141324747 / 250000000 <
  Real.eulerMascheroniConstant`, using the harmonic sequence at `n = 50`.
* `k28_bdfDiscriminantConstant_lt :
  bdfDiscriminantConstant K28Cubic.K < 30051 / 100`.
* `k28_bdfRealPlaceCorrection_lt :
  bdfRealPlaceCorrection 200440 < 53 / 25`.
* `k28_bdf_nonPrimeConstants_lt :
  bdfDiscriminantConstant K28Cubic.K +
    bdfRealPlaceCorrection 200440 < 30263 / 100`.

The definitions are the genuine
`log |discr| - n * (gamma + log (8*pi)) - r1*pi/2` and
`(3*pi^2/2 + 12*G)/log T`. The specialization rewrites the actual
`NumberField.discr K28Cubic.K` by the accepted maximal-order equality
`Dfield_eq_numberField_discr`, uses `finrank_K`, and uses the freshly recompiled
`K28TotallyReal.nrRealPlaces_eq_three`.

`src/K28BDFPrimeCoefficient.lean` works with the actual `New.vonMangoldtK` and
`Elkies28.BDFExact.bdfPrimePowerSum`. It proves:

* the natural-number inertia coefficient identity at every prime power;
* its scaled form `(coefficient / e) * log (p^e)`;
* the corresponding exact weighted-summand formula;
* nonnegativity of every grouped term below the cutoff; and
* `sum_le_bdfPrimePowerSum_of_pointwise`, which converts any supplied
  pointwise real minorants into a lower bound on the literal BDF sum.

At exponent one the coefficient retains only degree-one places. An attempted
uniform `3 * log p` first-power shortcut was mathematically wrong and was
removed before verification; it must not be revived.

`src/K28BDFFactorCoefficient.lean` further reindexes that exact coefficient by
Kummer--Dedekind. Its main theorem, with `p ∤ exponent θ`, is

```lean
coefficient K p e = polynomialCoefficient θ e
```

where `polynomialCoefficient` is the filtered sum of `natDegree` over the
actual `RingOfIntegers.monicFactorsMod θ p`. The proof establishes the
finite-place/normalized-factor injection and surjection explicitly, so this is
not an assumed factor-list or coverage theorem.

`src/K28BDFAudit.lean` imports all new modules successfully and records their
expanded signatures and raw axiom reports. Thus these particular import layers
are compatible. This is not a claim that the separately reported rank-bridge
collision has been resolved.

## Exact remaining gap

No Lean theorem here evaluates all 18,300 summands or proves the final
`S(200440) > D(K28)`. Such a proof still needs the complete splitting and
prime-power coefficient data, followed by an exact numerical lower certificate.
The existing Python/interval replay reports approximately `302.676168493` for
the prime-power sum, but that is supporting evidence only, not a Lean theorem.
Its higher-residue-degree contribution is approximately `3.149163030`, so
those terms cannot simply be discarded within the narrow positive margin.
The retained `Column` abstraction also does not itself expose an absolute-norm
field; the alternate `RawRoot92928` family does expose norm and inertia proofs.
Neither observation is used to smuggle in a coverage or duplicate-freeness
assumption.

## Verification

Clean replay (five modules) completed at `2026-12-06T17:40:34Z`:

```text
TotalRealK28                 rc=0  136 seconds
K28BDFConstantCertificate    rc=0   11 seconds
K28BDFPrimeCoefficient       rc=0   18 seconds
K28BDFFactorCoefficient      rc=0    8 seconds
K28BDFAudit                  rc=0    2 seconds
AXIOMS_OK 32 standard-only reports
```

All 32 raw reports are exactly subsets of
`{propext, Classical.choice, Quot.sound}`. There is no `sorry`, `admit`,
`native_decide`, custom axiom, `opaque`, `unsafe`, or `External.*` declaration
in the new sources. `verification/status.tsv`, `verification/environment.txt`,
`verification/axioms.json`, and `verification/logs/` hold the real replay
records and expanded signatures. `Receipt.sha256` covers stable source,
dependency, status, and log files; evolving console streams are deliberately
excluded.

To replay with the pinned Lean 4.36.0 and 14-entry `LEAN_PATH`:

```bash
REPLAY_OUT="$PWD/replay4" bash replay.sh
```

`TotalRealK28.lean` is an adopted, byte-identical canonical source freshly
compiled in this directory. The other accepted olean caches are read-only
adopted dependencies, identified in `DEPENDENCIES.txt` and anchored by
`DEPENDENCY_OLEANS.sha256`; they were not falsely reported as rebuilt here.
