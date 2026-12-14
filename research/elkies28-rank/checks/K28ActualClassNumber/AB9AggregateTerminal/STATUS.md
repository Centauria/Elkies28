# AB9 terminal consumer: verification status

`proof/K28AB9AggregateTerminal.lean` is written and contains the only import of
the generated non-scalar aggregate:

```lean
import NonScalar.GeneratedAggregates.R000000R133640
```

It instantiates `K28AB8AggregateConsumer` at
`Elkies28.NonScalar.GeneratedAggregates.R000000R133640.ordinaryPiOn_0_133640`
and defines 23 unconditional aliases (AB3 mod-two exactness, AB4 actual
two-primary injections/splits/retractions, AB5 with `hgen` only, and AB6 with
`hcard` only).

Status: **source written, not yet verified**.  No
`NonScalar.GeneratedAggregates.R000000R133640.olean` exists under
`D:\\Spaces\\Lean` at the latest checks; B's generated-shard cache was still
being rebuilt, with active `lean.exe` shard-build processes.  Do not treat AB9
as verified, do not postulate `hrows`, and do not duplicate B's aggregate
closure.

The independent audit source is `Audit.lean` in this directory.  It imports
`K28AB9AggregateTerminal` and prints/audits all 23 declarations.

## Parameterized plumbing check (not terminal verification)

The terminal file's aliases were typechecked with the aggregate theorem
replaced by an explicit variable
`(hfull : Elkies28.NonScalar.OrdinaryPiOn 0 133640)` in the scratch file
`.scratch/k28-ab9-plumbing-01/ScratchAB9b.lean`.  This checked the 21 alias
declarations other than `ordinaryPiOn_0_133640` and `ordinaryRows_all`
(those two are direct wrappers of the import/AB8 application).  The fresh
scratch elaboration is recorded in
`.scratch/k28-ab9-plumbing-01/build3.log`: return code 0, peak job memory
`22,526,672,896` bytes, elapsed `26.444 s`; all audited aliases reported only
`[propext, Classical.choice, Quot.sound]`.  This confirms the alias plumbing
under an explicit parameter, but it is **not** a verification of the actual
AB9 import and must not be reported as such.

## Required verification once the aggregate olean exists

1. Confirm the real `NonScalar.GeneratedAggregates.R000000R133640.olean` and
   the complete generated closure exist and their source identities match.
2. Create a fresh private output directory and set `LEAN_PATH` to include it,
   the AB8/AB7 replay caches, the AB3--AB6 caches, the A `NonScalar` overlay,
   the B NonScalar generated directories, the historical literal/split caches,
   and the project base path.
3. Elaborate `proof/K28AB9AggregateTerminal.lean` fresh with
   `lean -j1 -s65536 -M14000 --root proof -o ...`.
4. Independently elaborate `Audit.lean` into a new directory and inspect the
   raw `#print sig`, `#print axioms`, and `assert_axioms_only` output.  Every
   declaration must report only `[propext, Classical.choice, Quot.sound]`.
5. Only after that inspect the audit log and record the result in `RESULT.md`.

Use the 24 GiB Job Object cap and 20% CPU cap; AB8 consumed about 22.5 GiB.
