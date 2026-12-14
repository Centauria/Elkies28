# Route E3 coverage manifest (task-23, cert-eng)

Final status: complete, all 508 generated modules compiled with oleans and
axiom-audited. `lakefile.toml` globs `"RouteE.Cert.+"` / `"RouteE.Coverage.+"`
(lead) cover all modules.

## Artifacts

| group | files | source bytes | olean bytes |
|---|---|---|---|
| root chunks `proof/RouteE/Cert/Cover000..Cover445.lean` | 446 | 86,710,772 | 2,127,883,880 |
| special chunks `CoverSpecial00/01.lean` | 2 | 1,978 | 141,840 |
| block covers `proof/RouteE/Cert/BlockCover00..58.lean` | 59 | 89,955 | 658,624 |
| `proof/RouteE/Coverage/AllSmallPrimes.lean` | 1 | 9,052 | 219,920 |

Oleans are under `.lake/build/lib/lean/RouteE/...`; all produced with
`lake env lean <file> -o <olean>` (`LEAN_NUM_THREADS=2`), except the pre-existing
`Cover000..033` oleans that were already on disk before the driver ran
(`Cover000` was refreshed with `-o` at 01:37:35). Generated sources contain no
`sorry`, `admit`, `native_decide`, or `axiom`; logs under
`cert/scratch/buildlogs_root` and `cert/scratch/buildlogs_block` are empty
success logs (err logs all 0 bytes).

## Batches and timings (wall, concurrency 6 unless noted)

1. Root chunks: 34 pre-existing oleans (`Cover000..033`). Driver
   `compile_root_chunks.ps1 -From 1 -To 445 -Concurrency 6 -SkipExisting`
   compiled the remaining **412** files (`Cover001..010`, `Cover034..445`) in
   **1706.99 s (28.5 min)**, `failed=0`; per-file 18–34 s under load; waves of
   6 in 20–29 s. First driver attempt was killed after 27 files (to raise
   concurrency from 6 after initial tests); those were recompiled by the second
   run. Peak observed: 6 lean procs WS 3.3–4.3 GB each (~20–26 GB total); host
   free RAM stayed 47–54 GB of 93.6 GB; no OOM.
2. `CoverSpecial00` 20.13 s, `CoverSpecial01` 20.11 s (2-way).
3. BlockCovers: 06..58 (53 files) **173.04 s**, `failed=0`; 02/03/04 19.05 s
   (3-way); 00/05 19.45/19.26 s; 01 23.08 s (1-way test).
4. `AllSmallPrimes`: **exit 0, 18.99 s**; loads 8 PrimeBlock oleans (~78 MB
   each, ~620 MB total) + 59 BlockCover oleans.

Baselines: `Cover001` standalone 15.6 s (earlier, light load); `BlockCover01`
standalone 14.15 s; `BlockCover03` 20.61 s with 6 root compiles running.

## BlockCover naming (fixed)

Block `b` is `RouteE.Coverage.PrimeBlock{b // 8:02d}.ps_{b:02d}` (chunks of 8
blocks: pb00=00..07, …, pb07=56..58). `BlockCover{b}` imports
`RouteE.Coverage.PrimeBlock{b//8:02d}` + its chunks and proves
`covered_ps_{b:02d} : Covered RouteE.Coverage.PrimeBlock{b//8:02d}.ps_{b:02d}`
by `have h : ps = <right-nested concat of chunkPrimes> := rfl; rw [h]; exact
covered_append ...`. Block 0 includes `CoverSpecial00`; block 5 includes
`CoverSpecial01`.

## Final theorem signatures (verified, `#print sig` output)

```
theorem RouteE.Coverage.covered_allPrimes : Covered allPrimes
theorem RouteE.Coverage.primeCover_of_prime_lt : ∀ p < 501264, Nat.Prime p → PrimeCover p
theorem RouteE.Coverage.allSmallPrimeCover : ∀ (v : HeightOneSpectrum (𝓞 K28Cubic.K)),
  Ideal.absNorm v.asIdeal < 501264 → Nat.Prime (Ideal.absNorm v.asIdeal) → ∃ j, ordinaryClass j = ordinaryClassOfPrime v
```

Axioms: all three depend only on `[propext, Classical.choice, Quot.sound]`
(`assert_axioms_only` output "axioms ok").

## Regeneration commands

Python:
`C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe -B research/elkies28-rank/generation/route-e/gen_lean_certs.py cover ...`

- `--roots A B` : `Cover{A:03d}..Cover{B:03d}` (0..445)
- `--special` : `CoverSpecial00/01` (needs `RouteE.Cert.Specials`; coverage-audit)
- `--blocks A B` : `BlockCover{A:02d}..BlockCover{B:02d}` (0..58)
- `--assemble` : `proof/RouteE/Coverage/AllSmallPrimes.lean`
- `--pilot` : only Cover000; no flags: full pipeline.

Compile:
`C:\ProgramData\scoop\apps\pwsh\current\pwsh.exe -NoProfile -ExecutionPolicy Bypass -File cert/compile_root_chunks.ps1 -From 1 -To 445 -Concurrency 6 -SkipExisting`
`... -File cert/compile_modules.ps1 -Modules "RouteE.Cert.BlockCover00,RouteE.Cert.CoverSpecial00" -Concurrency 6 -SkipExisting`

Determinism (full set, 2026-12-15 02:07): `gen_lean_certs.py cover` (no flags)
regenerated all 508 files in 3.8 s and every file's SHA-256 matched
`cert/SHA256SUMS` (508 entries, 0 mismatches; total 86,811,757 B = 82.79 MiB).
Earlier sample checks (Cover000/034/100/250/445, BlockCover01) also matched.

## Open item for lead

Oleans were written directly with `lake env lean -o` (no `.trace`). Verification
of Lake trace/glob registration (`lake build RouteE.Cert.Cover034`,
`lake build RouteE.Coverage.AllSmallPrimes`) waits for the root
`lake build K28OrdinaryRankGeneration` to finish; `lake build` will rebuild
modules lacking traces (sources are deterministic and current). Lead will run
`lake build -j 12 RouteE.Coverage.AllSmallPrimes` after the root build ends.
