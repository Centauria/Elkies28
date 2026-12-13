# Actual K28 short two-torsion lower bound

**Bounded component: PASS. Public replay completed with exit code 0 on 2026-12-12.**
The root independently repeated this entry point as `pwsh-8ce58ca1dcb745af`,
UTC 2026-12-13T03:37:04.9824720Z–03:37:34.9297445Z, exit 0. It checked all 43
public declarations and the raw terminal axiom list again. New public theorem
and helper proof objects were built in the earlier receipt below; this repeat
correctly does not relabel their cache acceptance as another cold build.

This is a proof of the displayed lower bound only, not of the exact ordinary
class number or the requested global Lean presentation.

## Result and scope

The mathematical target is contained in the real public module
`proof/K28ActualTwoTorsionShort.lean`. Its terminal declaration is:

```lean
Elkies28.K28ActualTwoTorsionShort.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber :
  20 ≤ ClassCount.twoRank
    Elkies28.K28IntegralKernelObstruction.OrdinaryClassGroup28 ∧
  2 ^ 20 ∣ NumberField.classNumber K28Cubic.K
```

A direct private elaboration, raw axiom report and allowed-axiom assertion of
this exact declaration completed successfully in
`2026-12-12T07:23:04Z`--`2026-12-12T07:35:26Z`. Its raw axiom list is precisely
`[propext, Classical.choice, Quot.sound]`.

A subsequent authoritative public replay, its raw reports, and its expanded
consumer audit are recorded below. All 16 public declarations of the main
module **and all 27 public declarations of its five new helper modules** have
allowed-axiom assertions (43 total). Helper declaration extraction respects
Lean named-section endings and includes the public `abbrev` `T`; it does not
mistake a section end for a namespace end. Comment/docstring text is excluded
from forbidden-token scans rather than treating prose as executable code.
The replay parses the actual terminal signature in full and the real raw axiom
output; it does not infer success from compiler exit status alone.

## What is actually constructed

`witnesses.txt` contains 22 exact tuples `(z,u,v,a,b)` in the coordinates of
the actual maximal-order generators `1, theta, eta`. The separate Python checker
and the Lean kernel independently establish:

1. `u^2 = z*v` and `a*z+b*v = 1` in that integer ring;
2. nonzero residue images of `z`, so `z` is a genuine nonzero field element;
3. a true fractional ideal `J` with underlying ideal `(z,u)`, satisfying
   `(z)=J^2`;
4. 22 independent degree-one residue-character rows on `z`, including all
   binary powers and their explicit left dual in `ZMod 2`;
5. for each nonzero coefficient vector, both positive and negative non-square
   conclusions after multiplication by a suitably chosen genuine ring unit.

The two real-unit Dirichlet coordinates and the sign at the other real place
lose at most four signed unit square classes. With `ClassCount` applied to the
actual ordinary class group, this yields the displayed bound. Nothing in the
proof assumes the exact class number or a candidate class-group presentation.

The underlying `K28ClassTwoTorsionBridge` statement has the right direction:
a principal square-rooted ideal implies an equal unit-square-class
representative; it does not assert the converse over an arbitrary carrier.
The local carrier is the actual valuation-unit subgroup at a checked datum,
square closed and containing the global ring units. It is not a nonexistent
characteristic-zero-field-to-finite-field homomorphism.

## Latest expanded replay (43 declarations)

After the initial 16-declaration public replay below, root expanded the same
entry point to the five new helper modules. A failed development run,
`pwsh-15420f24a04a40d1`, correctly stopped before Lake because its parser had
taken the prose words `class group` for a declaration. Comments/docstrings are
now excluded before declaration extraction. The real no-axiom report format
(`does not depend on any axioms`) is also parsed, without weakening the actual
terminal theorem's exact three-standard-axiom check.

The authoritative expanded run was `pwsh-34707df8e69a4d77`, native PowerShell
with `PYTHONUTF8=1` and `LEAN_NUM_THREADS=2`, from `D:\Spaces\Lean\Elkies28`:

```text
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion/replay.py --output .scratch/k28-short-two-torsion-final-05
```

- Whole command: `2026-12-12T08:18:21.7314070Z`--
  `2026-12-12T08:20:55.7857806Z`, return code **0**, 154.0543736 seconds.
- Main receipt: `.scratch/k28-short-two-torsion-final-05-main.txt`.
- `03-lake-publish.txt`: `Built K28ZModBinaryPower (6.5s)` and
  `Built K28ActualTwoTorsionShort (114s)`; exit **0**. These named proof modules
  were freshly built. Other imported modules replayed existing fixed-version
  diagnostics; the 21993-job graph is not a cold whole-project compilation.
- `04-expanded-audit.txt`: exit **0**, with signatures and raw grown axiom
  reports for every one of the **43** expanded declarations (16 main and 27
  helper declarations), plus `assert_axioms_only` for all 43. The parser accepts
  an empty axiom set when that is what the kernel reports. Every reported set
  is a subset of `{propext, Classical.choice, Quot.sound}`.

Individual UTC ranges (2026-12-12) and return codes:

| stage | start UTC | end UTC | return code | direct-child peak RSS (MiB) |
| --- | --- | --- | ---: | ---: |
| exact Python arithmetic | 08:18:21.858413 | 08:18:22.077280 | 0 | 14.71875 |
| generated-source byte comparison | 08:18:22.078288 | 08:18:22.382068 | 0 | 18.23046875 |
| real public Lake build | 08:18:22.454278 | 08:20:37.673672 | 0 | 11.84765625 |
| independent 43-declaration `lake env lean -j1` audit | 08:20:37.692194 | 08:20:55.731710 | 0 | 11.9296875 |

As above, the Lake measurement is only its direct Windows child peak working
set, not a sum over its Lean workers. Earlier 16-declaration measurements below
remain retained history; the final same-source replay can be cached but is not
mislabelled as another cold elaboration.

### Source and key-input SHA-256

These hashes are for the final reviewed bytes, not a private candidate file.
Versions are also locked by Git; no global source-tree digest or generated JSON
manifest is committed.

```text
d398e9622580c97b05c2c3470dcd3050c17c2be6e15b9f364ba6be9143a59a3b  research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion/witnesses.txt
815266f87d8a8632ce6543687e893c25d4385b4542a568feaf6e45c827479674  research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion/verify_short.py
fe894f63268b01cb269cdfa49e0557e5545cfc31a076a3e9ae48ed3facbf0598  research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion/generate_lean.py
e25c63995c40643c0d36ebd0beb56406b4eddacade886e8c8c59513feb32cea1  research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion/replay.py
f1a179fbc4a5a08b9a2461e74902473abaee6ecbb9c1eb48cf2ca732eb91e1a2  proof/K28ActualTwoTorsionShort.lean
1a6c9a77206d55ee1da15978accfe3c36cf50c610065f8d44e1f13f27457a8aa  proof/K28CheckedCharacterPrimes.lean
8c1bb5213218b9018def36f6afc6a5ebdd332a92ea138e90ff72b31b09b6a3af  proof/K28SquareIdealPair.lean
f0f9d6a5e59ceb002dd4a1cd32a5db1ff7edcda4fa37122e510a2a5224ec80a5  proof/K28IntegralTriple.lean
8aad30e9c70da3359dee5961695f72be29e38f2d93d8943491bd878d906d699a  proof/K28ShortCharacterRank.lean
2595c56c3594d81cf46d895a5c48c30794035d63b1238457a193c540c30e5595  proof/K28ShortSquareRank.lean
97a9944ce978ced2702561a84cf547c01574c99c79ccb14edad8553766e9fa75  proof/K28ZModBinaryPower.lean
2e14eec5ae95be12efdba7caffc4bdbbdf9e27a99f8aed622173ec1597c27d79  proof/K28Cubic.lean
dd0cd351a0fcc2a1392b6a8fcfa5e844e43f4dd50691e1b8e833fc5e3b4b3407  proof/K28EtaGenerator.lean
098e66771dc0db1bb11f2ee26d94fdfd4385f6955e3e3f44431aa87a97c1cd96  lean-toolchain
```

## Earlier 16-declaration public replay and protocol

Run, with a new private output directory:

```text
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/ShortTwoTorsion/replay.py --output .scratch/k28-short-two-torsion-replay-NEW
```

Replace `-NEW` with a genuinely fresh name. The driver deliberately rejects
an existing output path, so no receipt is silently overwritten.

The successful invocation was a native PowerShell foreground command with
`LEAN_NUM_THREADS=1`, from `D:\Spaces\Lean\Elkies28`. It began at
`2026-12-12T08:02:57.4400497Z` and ended at
`2026-12-12T08:03:32.9534169Z`, return code 0 (35.5133672 seconds).
Its private transcript is
`.scratch/k28-short-two-torsion-public-final-03-main.txt`; individual outputs
and the independent `Audit.lean` are in the supplied `--output` directory.
The entry point is `replay.py`; there is no auxiliary fallback-shell command.

The entry point verifies the exact arithmetic without reading GP output,
recomputes the datum values, compares the committed generated Lean source,
checks forbidden escape constructs, makes a fresh explicitly named public
Lake build, and then expands all public declaration signatures, raw axiom
reports and `assert_axioms_only` checks in an independent audit consumer.
The actual terminal signature is matched in full, including the real K28
ordinary class group and the real `NumberField.classNumber`.

Successful stages, with the instrumented Windows **direct-child** peak working
set (not an aggregate process-tree or machine-RSS measurement):

| stage | start UTC | end UTC | seconds | peak (MiB) |
| --- | --- | --- | ---: | ---: |
| exact Python verification | 08:02:57.559225 | 08:02:57.765724 | 0.206499 | 14.730469 |
| generator byte comparison | 08:02:57.765724 | 08:02:58.019497 | 0.253773 | 18.281250 |
| explicit public `lake build K28ActualTwoTorsionShort` | 08:02:58.050113 | 08:03:16.403088 | 18.352975 | 11.937500 |
| all-16-declaration independent audit, `lake env lean -j1` | 08:03:16.418611 | 08:03:32.929488 | 16.510877 | 11.929688 |

All four dates are 2026-12-12. Every return code is 0. Raw stdout is retained in
files `01-arithmetic.txt` through `04-expanded-audit.txt`. For the Lake stage,
the measured child is Lake; the table does not pretend that it adds its Lean
worker processes' memory.

The actual first successful explicit public build, in the retained failed
wrapper `pwsh-94dbceccd0cc4ab1`, ran from `2026-12-12T07:50:26.869177Z`
through `07:53:17.271230Z` with return code 0. Its log says
`[21992/21993] Built K28ActualTwoTorsionShort (106s)`; the total step includes
build graph traversal and supporting modules. This is the **fresh public**
elaboration receipt. The final 18.35-second explicit build above was
**accepting a same-source public cache and replaying diagnostics**, not a second
cold elaboration. The earlier private 07:23--07:35 elaboration has a distinct
private object path and is never claimed as a public cold build.

Earlier public entry-point failures remain private and are not success receipts:
a wrong helper module path in `pwsh-376cdcbc2cb94066`, and the generator's
then-missing `--check` option in `pwsh-0a49fbb07dd94f6a`
(`2026-12-12T07:48:33.1260137Z`--`07:48:33.5902841Z`). In
`pwsh-94dbceccd0cc4ab1`, the build succeeded but the wrapper failed while
counting cached imported declarations' axiom logs. In
`pwsh-7ba8b72ef8f44f31`, its child `Lean` rejected mistakenly unqualified
names (`Unknown constant shortIdeal`). Those are development-script errors,
later corrected by selecting the exact full declaration and parsing all 16
full names. No failed wrapper is relabelled as a completed replay.

## Cache and software boundary

The pinned project versions remain Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Arithmetic discovery and exact
checking use the bundled ordinary CPython 3.12 standard library, with asserts
enabled. Quadratic characters are proved in Lean using explicit binary-power
multiplication steps, not `native_decide`, finite-field enumeration, GP guesses,
or assumptions about a class-number database.

The explicitly named Lake build is fresh for the public new proof object and
its not-yet-public supporting modules. Imported foundational `.olean` artifacts
are the existing fixed-version caches. The full graph/cache traversal count,
if printed, must not be reported as a cold whole-project rebuild. The extra
audit consumer imports the public object and does not refold mathematics into
an auxiliary `Fact` or `Datum` structure.

No generated certificate blob, object cache, private witness discovery input,
JSON output, giant unit-weight array, or log is committed. The small decimal
witness text and the full generated Lean source are source data, accompanied by
independent checkers. Git is the source-of-truth for committed versions.

## Explicit NOT YET

This component proves only the displayed lower bound. It does **not** establish:

- an exact ordinary class number or `classNumber K28Cubic.K = 2^20`;
- a numeric Lean value for `Nat.card (V ⧸ R)`;
- the full Smith/invariant-factor presentation or a Lean odd-primary proof;
- `R = LinearMap.ker ordinaryPi`, full `hrows`, or ordinary surjectivity;
- a complete unit basis, exact regulator, or saturated unit index;
- `rank_elkies28`.

The existing long native determinant and class-group searches are not inputs
to this theorem. Their unfinished status is not converted into any exact
class-number claim. Consequently the project-wide red nodes and this task's
ultimate deliverables remain open despite this independently proved increment.
