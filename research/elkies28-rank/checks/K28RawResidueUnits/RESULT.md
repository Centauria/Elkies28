# Replay result — raw residue and unit-cover interfaces

## Current full replay: strengthened supplied-pair cover

The lead executed the final [replay.py](replay.py), ordinary CPython 3.12.14,
from UTC `2026-12-12T04:07:17.3320207Z` to
`2026-12-12T04:08:54.7801739Z`; outer return code **0**. The exact command was

```
python -B research/elkies28-rank/checks/K28RawResidueUnits/replay.py --output .scratch/k28-raw-units-cover-main-20261212-040717-330
```

All four source modules were freshly elaborated into the new private `build`
directory, one Lean `-j1` worker at a time. The final 365-line
`proof/K28ConcreteUnitSquareCover.lean` was included, not merely the earlier
208-line draft. Its new standalone compilation ran from
`2026-12-12T04:08:00.385936Z` to `2026-12-12T04:08:14.734850Z`, return code 0.
The subsequent signature/axiom audit ran until `04:08:27.816230Z`, and the
focused four-target Lake build from `04:08:27.816230Z` until
`04:08:54.763485Z`; every return code was 0 and Lake ended
`Build completed successfully (21977 jobs).` These dependency jobs are not
claimed to be a cold whole-repository replay.

The root receipt is `.scratch/k28-raw-units-cover-main-20261212-040717-330.txt`.
Raw signatures and axiom results are in that output's `Audit.stdout.txt`.
The counts are **25 + 11 + 8 + 10 = 54 public declarations**. The latest file
has ten public declarations and three private helper lemmas; the latter were
compiled in its module, but the external audit does not invent unqualified
names for Lean-private identifiers.

Every raw axiom report and the `assert_axioms_only` checks for all 54 public
names are contained in `{propext, Classical.choice, Quot.sound}`. The file
uses only bounded `decide` arguments on `ZMod 2` helper facts, not
`native_decide` or a large arithmetic decision computation. The wrapper does
not claim an unmeasured host or Lean-subprocess peak memory value.

New explicit results are:
- `K28_neg_one_not_isSquare` and its field-unit formulation, using a genuine
  real embedding of K28;
- `binaryFieldSquareIndependent`, requiring all nonzero signed binary products
  to be non-squares in the field, including sign cross cases;
- `binaryUnitSquareCover_signedUnitFamily_of_binaryFieldSquareIndependent`;
- `freeUnitSquareClassSpan_of_binaryFieldSquareIndependent`, using
  `exists_algebraUnit_eq_of_fieldUnit_sq` rather than silently treating a
  field square root as an algebraic-unit square;
- `binaryFieldSquareIndependent_signedUnitFamily_of_pair_and_cross`,
  `binaryUnitSquareCover_signedUnitFamily_of_pair_and_cross`, and
  `freeUnitSquareClassSpan_of_pair_and_cross`, all retaining the three sign
  cross conditions as explicit premises.

The four unsigned classes alone do **not** establish these hypotheses: a pair
could contain the class of `-1`. The real finite-character data, separately
verified as described in the raw-unit and two-torsion character reports,
exclude every such cross case using `q ≡ 1 (mod 4)`, but this wrapper does not
construct their literal ring-unit objects or instantiate these premises.
There is no fundamentality, exact unit index, regulator or class-number
premise/result here.

## Earlier three-module record

The replay below remains the valid earlier source audit for the first three
modules, but is not a receipt for the fourth strengthened-cover module.
It was executed with the then checked-in [replay.py](replay.py), under ordinary CPython 3.12.14, using the pinned native Lean/Lake dependencies.

```text
python -B research/elkies28-rank/checks/K28RawResidueUnits/replay.py --output .scratch/k28-raw-units-full-20261212-020056-485
```

- Outer record: UTC `2026-12-12T02:00:56.4877015Z`–`2026-12-12T02:02:06.1923504Z`; return code **0**.
- Three new files were separately elaborated, in dependency order, with `lean -j1 -M14000 -s65536`, creating nonempty `.olean` files only in the new private output's `build/` directory.
- Source-elaboration and signature/axiom audit: UTC `2026-12-12T02:00:58.617657Z`–`2026-12-12T02:01:52.527822Z`; all return codes **0**.
- Focused Lake consumer build: UTC `2026-12-12T02:01:52.527822Z`–`2026-12-12T02:02:06.179742Z`; **0**, with `Build completed successfully (21975 jobs).`
- The 21975-job number is the focused target's ordinary dependency graph, **not** 21975 fresh certificate compilations. No claim of a cold replay of the complete repository or all literal leaves is made. The three newly added source files really were re-elaborated.
- This focused wrapper did not record a whole-machine memory maximum. It does not present a child-process observation as a peak for unrelated GP/BNF searches.

Raw signatures, raw `#print axioms`, and the full `assert_axioms_only` output are retained in the private output. All **44** declarations from the actual nested source namespaces, including declarations preceded by `@[simp]`, were included:

| File | Declarations | Genuine results included |
|---|---:|---|
| `proof/K28DatumRawResidue.lean` | 25 | Integral and raw local-unit constructions, exact `a+b*rawRoot` character values, signed powers and finite products. |
| `proof/K28UnitSquareCover.lean` | 11 | Dirichlet fundamental-system square-class cover, with a separate sign/torsion coordinate. |
| `proof/K28RealUnitSquareCover.lean` | 8 | K28 Dirichlet rank two, torsion `±1`, signed-fundamental-system cover, and the explicit supplied-pair span bridge. |

Every raw axiom list observed in the final audit is contained in:
`{propext, Classical.choice, Quot.sound}`. There is no `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, new axiom, or `implemented_by`.

An earlier successful compilation had only `[11, 11, 8]` declarations in the wrapper's audit because its extractor omitted `@[simp] theorem` declarations. That is an **incomplete wrapper receipt**, not accepted as a full 44-declaration audit. The corrected extractor and final output are those described above. No mathematical counterexample was encountered or concealed.

The concrete formal statements use the actual K28 field and maximal order:

- `Elkies28.K28RootDatum.Datum.rawResidueUnit`, `rawResidueUnit_mem`, and `localResidueCharacter_eval_rawResidueUnit`: a literal raw element, with `rawAlpha=-(theta+k)/c1`, enters the canonical height-one-spectrum carrier. Its local character is computed by `a+b*d.rawRoot`. There is no extra `/dn` and no fictitious unital hom from characteristic-zero `K` into a finite field.
- `localResidueCharacter_eval_rawResidueFamily`: products with arbitrary signed integer exponents evaluate as the corresponding finite-field signed-product quadratic character.
- `Elkies28.K28RealUnitSquareCover.K28_units_rank_eq_two`: the real K28 Dirichlet unit rank is **2**, proved from its three real infinite places.
- `K28_finrank_modTorsion`: integer rank two modulo torsion is an ordinary proof term of the displayed proposition, not a stored numerical datum.
- `K28_torsion_eq_one_or_neg_one`: the actual torsion units are `±1`, via the odd-degree theorem.
- `binaryUnitSquareCover_K28_rankTwoFundSystem`: an unconditional cover for the genuine signed fundamental-system family.
- `binaryUnitSquareCover_signedUnitFamily_of_freeUnitSquareClassSpan`: a supplied pair of **algebraic-ring units** is covered when its explicit `freeUnitSquareClassSpan` premise is proved. A raw field-unit or a finite-character file is not silently substituted for that premise.

## NOT YET / independent missing inputs

1. Literal K28 `u3/u4` ring-unit objects and their `freeUnitSquareClassSpan` proof remain missing. This component does not call them fundamental, compute the actual unit index, or identify a full regulator.
2. The unit cover of the actual signed **fundamental system** is not a claim that arbitrary exterior candidate units are fundamental or cover all square classes.
3. Numeric raw prime residues, the complete character-separation data and the explicit square-ideal assumptions still must be connected to the arithmetic files by separately checked statements.
4. No actual ordinary `NumberField.classNumber K28Cubic.K = n`, numerical global index in Lean, full odd-primary conclusion in Lean, ordinary generation, or final kernel equality with only `hrows/hpi` is obtained here.

No JSON receipt, log, `.olean`, cache, archive or private build directory is committed. The [lakefile.toml](../../../../lakefile.toml) glob registrations cover the three source modules; the private replay output is not a source artifact.
