# Third-party mathematics, provenance, and licenses

This document records the origin and licensing status of the mathematical and
source materials incorporated into the rank-28 integration. It does not select
a license for the project's own original code. No project-wide `LICENSE` file
was present in the reviewed `origin/main`, A, B, or E worktrees; the only
third-party license file shipped by the research worktrees was E's
`proof/OAI/LICENSE-OpenAI`.

The rank-28 candidate is assembled from:

- `origin/main` commit `e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`;
- B repository commit `0d629b8bea848f013f3694a077ef3bf7a67ac9b9` (branch
  `local/k28-ab-localized-mod2`), whose merge base with main is
  `de48962e4b8bc27e00208b98b5d31e635f6d30c3`;
- E repository commit `94d1bd37f2d0009974b86ad7dda66956ed1db2c6` for the OAI,
  Route E, and three BDF source updates;
- A repository commit `a447f78fbafc6e9dfb08e966f5ac0c02fc56ebaa` for the
  algebraic component port adopted by B.

E's later commit `b3453eeba9986b3a3af8f2558e69d0721397d759` (additional true
integer generation) is not part of this rank release.

## OAI / OpenAI ERH formalization

The directory `proof/OAI/` contains 1,080 Lean source files and the Apache
License 2.0 file `LICENSE-OpenAI`. The E port records:

- upstream repository: `https://github.com/openai/math`
- upstream commit: `0a7d702ba75db81ba09de7600adeefcd637588c1`
- upstream license: Apache License 2.0
- upstream Lean/Mathlib: Lean 4.34.1 / Mathlib
  `d13f23b723b8a846827a245b89c10fc7d3f11612`
- port target: Lean 4.36.0 / Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- OAI `Main` closure: 1,080 modules; the port has 1,082 files in total
  (`FormalConjectures.lean` and the local helper `MinimalMain.lean` are not in
  B's 1,080-file delivery)

The E port modified **77 files in 105 hunks** for Lean/Mathlib API drift and
restored the four upstream Artin modules that were absent from the local
analysis baseline. No `sorry`, `admit`, or `native_decide` was introduced by
that port. The complete patch and machine-readable provenance are preserved
here:

- [`docs/provenance/oai-port.patch`](provenance/oai-port.patch), SHA256
  `4CADD87E9FCE86CDC8F505C8080BD7D7A1502E7316783C5AFEE98561387DEC0F`
- [`docs/provenance/oai-port-provenance.json`](provenance/oai-port-provenance.json)

The original E port record, including the per-file patched list and the four
restored modules, is in that JSON. B's 1,080 OAI Lean files and 549 Route E
files were independently compared with E commit `94d1bd37...` and have zero
content differences on the common files. B's delivery omitted
`LICENSE-OpenAI`; this integration copies it from the E tree. The OAI source
headers sometimes refer to "the file LICENSE"; in this repository the
corresponding license copy is `proof/OAI/LICENSE-OpenAI`, with an additional
copy at [`docs/licenses/Apache-2.0.txt`](licenses/Apache-2.0.txt). No separate
upstream `NOTICE` file was found.

### Distribution note

Apache License 2.0 section 4 requires, among other things, a copy of the
license, retention of applicable notices, and prominent notices on modified
files. This integration preserves the license, all upstream headers, and the
complete central record of the 77 modified files. Most of E's modified files
do not contain a per-file "modified" marker (the E port recorded the changes
centrally in the patch/provenance instead). That property of the port was left
unchanged so that the accepted B/E source remains reproducible. Before
redistributing the OAI tree externally, the maintainers should consider adding
per-file modification notices to those 77 files; this is a compliance follow-up,
not a Lean proof issue.

## Route E and B-delivered root modules

`proof/RouteE/` contains the 549-file Route E port from E commit
`94d1bd37...` (E's full tree has 551 files; the B delivery excludes E-local
`GenerationWiring.lean` and `RootProductCoverage.lean`). The Route E analytic
assembly consumes the proved OAI ERH theorem; it does not introduce ERH as an
axiom. The 1,680 files newly supplied relative to `origin/main` are:

- 1,080 OAI files (license above);
- 547 Route E files in the rank closure, plus two additional files included
  with the B port (`CoveragePilot` and `TreeMembership`, not imported by the
  rank target);
- 53 root-level K28 modules from B's audited localized/ordinary development.

The selected A algebraic components were copied by B and are byte-identical to
A commit `a447f78f...`. The selected files and their A last-modification
commits are:

| file | A last-modification commit |
| --- | --- |
| `proof/K28AB1Final.lean` | `cc96a9724c92520c5701b02bbedb17c1c3c6a287` |
| `proof/K28HiddenCharacterBasis.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28HiddenDimension.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28HiddenKummerData.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28HiddenProduct.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28JointIndependence.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28ResidueLocalBridge.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28RetainedLocalRank.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |
| `proof/K28RetainedQuadratic.lean` | `778b9df1daef345561c6e7d91719f061adacf73b` |
| `proof/K28SquareProduct.lean` | `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c` |

A's `K28AB3ModTwoExact.lean` (last modification
`671ef923ca144d77afc0a714ad26474eef47a55c`) is not in the rank closure and is
included only if a later separate audit needs it; it is not part of this
integration. The above ten included files carry no per-file license header,
and no root license file was present in the reviewed A/B worktrees.

The B root modules added here have no per-file third-party license header and
were treated as project-authored research code. The three BDF files
(`K28BDFPrimePower`, `K28BDFQuadraticSelector`, `K28BDFQuadraticZeroFree`) and
`RawKummer` are modifications of project/main files for the rank development;
their changes are part of the integrated B commits.

## Pre-existing `LowerBoundLocal` attribution and GPL-3.0

`proof/LowerBoundLocal.lean`, which defines the original Elkies curve `elkies28`
and proves the lower bound used by the final rank theorem, is pre-existing
`origin/main` source and is unchanged by this integration. Its header states
that it was adapted from:

- `github.com/b-mehta/EllipticCurveRank` commit
  `9cb92e9a7ddf28666d89cb221a89fb35de75b4d3`, (c) 2026 Bhavik Mehta,
  **GPL-3.0** (rank certificate checker, descent characters, F2 matrix inverse,
  and data of curves 11, 273, and 302);
- `github.com/MichaelStollBayreuth/EllipticCurves` commit
  `2164fb57f067b75cd515029cddb2be50fd059983`, (c) 2026 Michael Stoll,
  **Apache-2.0** (Mordell-Weil, weak Mordell-Weil, Selmer groups);
- Mathlib v4.36.0 (Apache-2.0), for the naive height and approximate
  parallelogram law, backported to the pinned Mathlib revision.

Because of the GPL-3.0-derived portion, a distributor needs to comply with
GPL-3.0 for that adapted file and with Apache-2.0 for the other portions. The
project's reviewed root has no GPL-3.0 license file; this integration adds a
verbatim copy of the GNU GPL v3 text at
[`docs/licenses/GPL-3.0.txt`](licenses/GPL-3.0.txt) and the Apache-2.0 text at
[`docs/licenses/Apache-2.0.txt`](licenses/Apache-2.0.txt) for distribution
transparency. This is not a relicensing of the project. Maintainers should
obtain appropriate legal advice and decide the project-wide license before any
public redistribution.

## Summary checklist for redistribution

- Keep `proof/OAI/LICENSE-OpenAI` and its copy in `docs/licenses/`.
- Keep the OAI headers and the central patch/provenance record.
- Keep the GPL-3.0 and Apache-2.0 texts and the `LowerBoundLocal` attribution.
- Add per-file modification notices to the 77 OAI-patched files if the
  distributor requires strict Apache-2.0 section 4(b) file-level marking.
- Keep the research provenance and build/acceptance documentation with the
  release.
