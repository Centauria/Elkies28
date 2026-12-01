# BDF × retained KSW factor base: what the new report adds

**Status: independently replayed finite/computational evidence and a checked
mathematical interface. The full Axiom ERH argument and its three external
mathematical inputs remain additional conditions. This is not an unconditional
Elkies28 proof, a full Lean import, or a proof of the all-field ERH target.**

## New useful input from the other agent

The supplied response is the audit in project
`p-554bf076cab44af7bc478375dfbd9889`, `results/totally-real-erh-audit/`.
Its report and original interval output are preserved here as `SourceAudit.md`
and `SourceBDFInterval.out`. The other agent's working-tree files were only
read; they were not changed.

It computes BDF's *actual finite prime-ideal-power sum*, rather than inferring
generation from the scalar $2(\log|D|)^2$. The original 200-bit interval
script has SHA-256
`7777432a0b21900096849fbafd7b0bf5303553051efe2b4888b3bc5cfcfa6caf`.
It reports
$$S(200440)-D(K_{28})
 >0.1043537788500273131331202241630929966.$$
This positive lower endpoint is the numerical certificate. The old KSW
`GRHBound=200439` and the new $200440$ are usable thresholds; neither is a
prime power, so strict/non-strict threshold differences do not remove a
prime-ideal norm here.

## Fresh coordinator checks on 2026-12-01

No K28 class-group/unit search, `bnfinit`, large Lean build, HNF rerun, or
Magma computation was launched in this continuation.

1. **Independent interval replay.** `bdf-200440-certificate.py` was copied
   verbatim, then only `SymPy.primerange` was replaced by an upfront integer
   sieve to avoid per-prime requests. The mathematical sum, constants,
   exceptional-prime rules, and 200-bit interval calculation are unchanged.
   Its fresh lower endpoint is
   `0.1043537788500273131331202241630929966464166789345224108537983272 > 0`.
   There are 18,300 BDF summands.

2. **Matrix and kernel replay.** A relocated scratch copy of the existing
   `FullMatrix/ReconstructMatrix.py` (only its filesystem root was changed)
   reran all valuation-to-integer-matrix comparisons. All 149,155 rows match,
   including repeated controls, and all three matrix hashes match. Fresh
   Python checked every one of the 20 right-kernel vectors against every
   original row. This did not recalculate the large M4RI elimination: the
   existing `PackedRank.log` receipt records rank 92,618 and nullity 20 in
   389.485 seconds. The full 149,155 HNF replay is the existing accepted
   receipt, not a current-turn rerun.

3. **Factor-base completeness.** `VerifyFactorBase.py` directly parses the
   92,945 saved column labels and derives empty $\mathbb F_2$ columns from
   `RelationInteger.csr`. It proves that all 307 removed columns are above
   200440, with minimum 504817, leaving the correct 92,638 columns. It also
   obtains the BDF independent prime-norm list and checks each generic
   degree-one root label and the separately certified exceptional-prime
   fibres. At these prime ideals, emptiness means **empty mod 2**, not empty
   as an integer vector; only the mod-2 assertion is used.

The fresh logs are `FactorBaseCoverage.log` and `LocalMatrixReplay.log`.
The verifier reports:

```text
prime ideals over rational primes <= bound: 33053
small prime ideals with norm < 200440 : 18106
small norms whose classes reduce to degree-one ideals: 18103
all generic degree-one root labels present and all special fibres present: PASS
retained columns: 92638
every empty column lies above BDF threshold: PASS
```

The remaining three small ideals are cubic inertial (degree three), hence
principal. For a cubic field, if a degree-two prime $J$ occurs above $p$,
the other fibre is a degree-one prime $I$ with $IJ=(p)$ in the class group,
so $[J]=[I]^{-1}$ at the unramified degree-two fibres. The exceptional
$2^2$-norm case at $48463$ has two degree-one primes. Thus all BDF-needed
classes survive in the degree-one retained factor base. The exceptional
$20$-place decomposition is independently present in
`checks/ClassGenerationSurvey/VerifyFibres.log`; it was not rerun merely for
confirmation.

Run, from the project root:

```sh
PYTHONPYCACHEPREFIX=.scratch/pycache \
  python3 research/elkies28-rank/checks/TotallyRealBDF/VerifyFactorBase.py
```

This reconstructs its interval check and saves no imports or state outside
scratch bytecode. The full matrix replay uses local scratch data assembled
via hard links under `.scratch/elkies-current-checks/`; its source wrapper
is there, and output is already preserved above. No previous artifact was
rewritten by that scratch replay.

## Exact conditional consequence

Assume the Axiom totally-real ERH report, its exact external literature
specializations, and the classical interface checks (these are *not* proved
here). Then:

1. BDF's positive finite inequality and the checked retained-column
   completeness imply that the retained classes generate $C/2C$, where
   $C=\mathrm{Cl}(K_{28})$. The verified principal-ideal relations and
   $92,638-92,618=20$ nullity therefore give $\dim_{\mathbb F_2}C/2C\le20$;
   lower bounds give equality in the completed chain.
2. The separately checked degree-one $S_0$ localization, integer relations,
   and rank 92,606 in 92,621 columns give $g_{S_0}\le15$ under that
   generation input. This is **not** inferred from nullity alone.
3. The independent true-class Kummer certificates give $\dim W=2$ for the
   three large ramified classes, hence $g_S\le15-2=13$.
4. Existing `PrimeAbove26` and `RealSignClosure` then lower the normalized
   Selmer bound to 28 via the proved genuine nonzero real-sign functional.
   With the lower bound, this is conditional mathematical rank 28. It
   avoids using Hasse--Weil GRH as input on this route.

The local Lean theorem remains exactly
`Elkies28.RealSignClosure.rank_elkies28_eq_28_of_localized_class13`.
Its premise has not been discharged unconditionally by this audit.

## What remains genuinely open

The unconditional Lean equality, and even unconditional mathematical
$g_S\le13$, remain open. Axiom's published-main theorem still depends on
`External.averagedColmez`, `External.dasguptaKakde`, and
`External.dkswDyadicUnits`; its seven public statements need no-extra-axiom
replacements for those inputs, plus source-admitted reflection and all
finite imports to satisfy the original formal target. The coordinator has
not independently re-proved those three theorems or the entire million-line
Axiom development. The current live swarm is a focused independent boundary
audit, not evidence that this condition is already discharged.

This new report should therefore replace **“retained factor-base
completeness, relations, and nullity are not available”** with **“these
finite inputs have been replayed and the conditional downstream chain is
coherent.”** It must not replace the Root problem's unresolved status.
