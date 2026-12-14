# Retained residue detection: scope and verification

## Delivered components

`proof/K28RetainedResidueLocalSquare.lean` defines a genuine ring equivalence

```text
Datum.completionResidueEquiv d :
  New.ResField d.primeIdeal ≃+* ZMod d.rationalPrime
```

and proves compatibility with the integer and integer-casting maps. Its main
theorem is the exact equivalence

```text
IsSquare (d.residueMap x) ↔
  IsSquare (algebraMap K28Cubic.K (New.LocField d.primeIdeal) (x : K28Cubic.K))
```

under the explicit hypotheses `(2 : 𝓞 K) ∉ d.primeIdeal.asIdeal` and
`d.residueMap x ≠ 0`. The proof uses the actual quotient by the datum prime,
the genuine completion residue field, and the existing Hensel/local-square
lemmas. It does not add a dyadic exception to the conclusion; it retains the
odd-place hypothesis. Neither zero residues nor a global class character is
silently handled.

`proof/K28RetainedResidueCertificate.lean` identifies twenty particular
retained coordinates with actual root-certified ordinary primes by
`ordinaryPrime_at_retainedCoordinate`. These use the source block's genuine
`FullData.keep` and global raw-tree membership proofs, not a numeric label or a
global raw-prime injectivity assumption. In particular, the last item involves
raw 65015 and retained 64964; this is not a general raw=retained identity.

The retained coordinates are

```text
18, 19, 29, 40, 47, 52, 57, 94, 153, 156, 188, 225, 419, 1057,
3617, 4476, 5932, 17088, 23984, 64964.
```

The file also contains a literal 20 by 22 matrix over `ZMod 2`. The chosen
short columns are `{0, …, 17, 19, 20}`. An explicit two-sided matrix inverse is
checked by `decide+kernel`. `minor_isUnit` and `minor_rank_eq_twenty` give the
minor rank, and `residueDetectionMatrix_rank_eq_twenty` gives the exact rank of
the full 20 by 22 matrix. These are literal GF(2) linear-algebra statements,
not claims of independence in the ordinary ideal class group.

## Discovery and source provenance

- `rank20-selected.json` is a compact, source-linked extraction from the raw
  root search. The selected prime is odd, congruent to 1 modulo 4, and all
  evaluated short elements have nonzero residues.
- `emit_summary.py` replays the literal 22 square and Bézout identities and
  revalidates the source datum, raw-root, keep and retained-coordinate records.
  The compact file has SHA256
  `4BE00A049645FCBC385B8EA27C28A814BA6A4473C9A9106124461BADA37857A5`.
- `emit_lean.py` calculates the selected minor and its GF(2) inverse before
  emitting the candidate certificate source. The Lean source performs its own
  kernel checks; the Python output is never an imported axiom.
- `rank20-Lean-provenance.json` records the chosen matrix data and the eight
  needed source blocks. Together with `NonScalar/GeneratedColumns/Common.lean`,
  all nine source files were confirmed to have exactly the same Git blobs as
  commit `e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb` in the read-only parallel
  repository. No unrelated full-branch import was used.
- `python research/elkies28-rank/generation/retained-character-verification/replay.py --check --file research/elkies28-rank/generation/retained-character-verification/rank20-selected.json`
  rechecks the compact file directly against the Lean source data. The optional
  `--file` argument avoids requiring the large raw discovery dump.
- `result.json` is the uncommitted raw discovery table, not a Lean input or a
  class-group computation. It was obtained from the complete literal raw-root
  source scan, and does not include a proof of ordinary retained generation.

Do not confuse this rank-20 short-element residue matrix with the earlier
first-20-coordinate Nmod restriction of rank 8. They are different matrices
and different mathematical objects.

## Build and axiom receipts

The production local-square module was checked in the joint registered build
whose log is `registered-certificates.stdout.log`. Its three exported results
used only `[propext, Classical.choice, Quot.sound]`. That invocation exposed a
namespace error in the newly emitted certificate and did not validate it.

After qualifying `Elkies28.K28CompactRoot.RootCert` and `primeOfCert`, and fixing
the final equality proof to use `le_antisymm`, the registered command

```text
lake build K28RetainedResidueCertificate:leanArts
```

returned 0 in 28926.9457 ms. Its source SHA256 is
`23AA2D557F50554BC93A19D8174DB122575E407EC1842FE2C3F1F292706C2664`.
All twelve strict assertions in `registered-gf2-certificate.stdout.log` passed
with the standard three axioms. The separate local-square source SHA256 is
`52293F911662CF84299598F6BC1B0DFF4A5EB80E524D70908807A85EAB30F76C`.

The large compiler transcripts and all replay `.txt` records remain local and
are not part of this commit. The final production SHA values above distinguish
the successful source from the emitted pre-repair candidate.

## Remaining mathematical work

The literal residue bits still need a fully audited connection to the actual
`shortUnit` values at the retained completions. More importantly, a supported
ordinary quadratic class character must have the genuine positivity,
odd/even-valuation, S-local-square and whole-Galois-character inputs. A
`shortIdeal_sq` identity alone does not establish those conditions, and
`shortUnit : Kˣ` is not automatically an algebraic-ring unit.

Consequently this component does **not** supply ordinary modulo-square
generation, one-span cover of the correction classes, zero localized evaluation
defect, the complete required localized-row family, or the original rank 28
theorem. Those remain separate arithmetic goals in the A+B program.
