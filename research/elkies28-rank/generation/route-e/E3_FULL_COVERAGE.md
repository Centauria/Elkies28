# E3 full coverage report (task-23, cert-eng)

Status: **complete and axiom-audited** (2026-12-15 01:35; determinism re-verified
02:07). All 508 generated modules compile (exit 0), the final E3 theorem is
proved with only `[propext, Classical.choice, Quot.sound]`, and a full no-flag
regeneration of all 508 files matches `cert/SHA256SUMS` byte-for-byte. Open
item: formal `lake build` of the generated modules (no `.trace` yet) — lead
runs `lake build -j 12 RouteE.Coverage.AllSmallPrimes` after the root
`lake build K28OrdinaryRankGeneration` finishes.

## 1. Result: E3 coverage theorem

`proof/RouteE/Coverage/AllSmallPrimes.lean` (9,052 B; compiled in 18.99 s,
olean 219,920 B) exports, in root namespace `RouteE.Coverage`:

```lean
theorem RouteE.Coverage.covered_allPrimes : Covered allPrimes

theorem RouteE.Coverage.primeCover_of_prime_lt :
    ∀ p < 501264, Nat.Prime p → PrimeCover p

theorem RouteE.Coverage.allSmallPrimeCover :
    ∀ (v : HeightOneSpectrum (𝓞 K28Cubic.K)),
      Ideal.absNorm v.asIdeal < 501264 →
      Nat.Prime (Ideal.absNorm v.asIdeal) →
      ∃ j, ordinaryClass j = ordinaryClassOfPrime v
```

(`∃ j` is `j : Fin 92638`; the `#print sig` output prints
`∃ j, ordinaryClass j = ordinaryClassOfPrime v`.)

Axiom audit (in-file `assert_axioms_only` during compilation, and an
independent scratch import `cert/scratch/CheckImportAllSmallPrimes.lean`):

```
'RouteE.Coverage.covered_allPrimes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteE.Coverage.primeCover_of_prime_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RouteE.Coverage.allSmallPrimeCover' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, `admit`, `native_decide`, or `axiom` occurs in any of the 508
generated source files (grep count 0). No new axioms.

## 2. Artifacts (all generated; sources for lead to commit, oleans not)

| group | files | source bytes | olean bytes |
|---|---|---|---|
| `proof/RouteE/Cert/Cover000..Cover445.lean` | 446 | 86,710,772 | 2,127,883,880 |
| `proof/RouteE/Cert/CoverSpecial00/01.lean` | 2 | 1,978 | 141,840 |
| `proof/RouteE/Cert/BlockCover00..58.lean` | 59 | 89,955 | 658,624 |
| `proof/RouteE/Coverage/AllSmallPrimes.lean` | 1 | 9,052 | 219,920 |

Oleans live under `.lake/build/lib/lean/RouteE/...`. `cert/SHA256SUMS` lists
SHA-256 of all 508 generated sources; group digests (concatenated file bytes,
sorted by name):

- root chunks: `53ECB163701CF30D1B9D60485D5FB5FF1A86FB017CA7AE34261A79E5D79F8940`
- special chunks: `ED9A380978BA59BE2896CBAA488E45A8D0A299C3049B5DC7CDDB8474DB73D36D`
- block covers: `D366564101A1A57E5BF285A063376880ADCA805C3F5BD1CA45830EC1AA4616D4`
- `AllSmallPrimes.lean`: `9D5092959AA7D65401947A754446CC082E68BD87E3A9DC81E0EFCD94C1F554C2`
- `Cover000`: `E99276BEBBB083604907688DA0C5566EDF2D1E760F33100C85399B2EE64792CC` (matches the pre-task-23 pilot)

Generation is deterministic: a full no-flag `gen_lean_certs.py cover` run
(02:07) rewrote all 508 files in 3.8 s and every SHA-256 matched
`cert/SHA256SUMS` (0 mismatches); earlier sample checks (Cover000/034/100/250/
445, BlockCover01) also reproduced identical bytes.

## 3. Pipeline and logical audit

1. **Prime enumeration** (`proof/RouteE/Coverage/PrimeCompleteness.lean`,
   pre-existing task-8 output): `PrimeBlock00..07.ps_{b}` are the primes in
   each block of 8,496 integers; `ds_b` are smallest-prime-factor codes;
   `check_b` is `decide +kernel`; `allPrimes` is the concatenation of the 8
   `PrimeBlock*.primes` (41,643 primes); `mem_allPrimes_of_prime_lt` splits
   `[0,501264)` into 8 chunks and applies the kernel-soundness theorem.
   **Kernel-verified**: every `p < 501264` with `p.Prime` is in `allPrimes`.
2. **Root branches**: 41,634 `cover_<p> : PrimeCover p` theorems
   (41,643 primes − 9 specials). `cover_plan` assigns every non-special prime
   either `zero` (no root of the cubic mod p: `frobCert` check + `no_root_of_frobenius`
   gives a contradiction with `exists_primeOfRoot_of_absNorm_prime`), `one`
   (unique root via `root_unique_of_euler`), or `split` (three roots via
   `mem_threeRoots_of_roots`). Each root is tied to a literal root-module
   datum via `mem_rawData_of_mem_cXXX` tree lift, `rawPrime_of_mem`/
   `rawClass_ofDatum_of_mem`, `FullData.keep` identity on raw indices
   `< 41782` (`keep_eq_self` / `keepCode_eq_self_of_lt`), and
   `ordinaryClass_eq_primeOfRoot_of_datum`. All 41,634 theorems have the exact
   shape `intro hp v habs; letI : Fact (Nat.Prime p) := ⟨hp⟩` (verified by
   script across all 446 chunks: 41,634 `cover_`, 41,634 `intro hp v habs`,
   41,634 `Fact … ⟨hp⟩`, matching 41,634 sum of `chunkPrimes.length`).
   Root certificates cover 41,513 retained root incidences (raw index =
   retained index ≤ 41,529).
3. **Special branches**: 9 primes `{2,3,5,7,11,13,17,19,48463}` go through
   `CoverSpecial00` (block 0, first 8) and `CoverSpecial01` (block 5), which
   dispatch to `Elkies28.RouteE.Cert.Specials.cover_{p} : PrimeCover p`
   (coverage-audit, task-22). Each `cover_p` is `intro hp v habs; letI : Fact
   (Nat.Prime p) := ⟨hp⟩`, puts `v` into `(Ideal.span {(p:ℤ)}).primesOver`
   (`liesOver_span_of_absNorm_prime`), exhausts `primesOver` by the special
   columns (cardinality + distinctness for 2/3/5, explicit pair/triple
   exhaustion for 17/19/48463, pair plus inertia-2 exclusion via
   `inertiaDeg_eq_one_of_absNorm_prime` for 7/11/13), and maps each column to
   a retained ordinary index: 2→{0,1}, 3→{2,3,4}, 5→{5,6,7}, 7→{8}, 11→{9},
   13→{10}, 17→{11,12}, 19→{13,14}, 48463→{4899,4900}. Thus `v` ranges over
   **all** `HeightOneSpectrum` with prime absolute norm p; the inertia-2
   ideals above 7/11/13 are excluded by the *norm* hypothesis, not incorrectly
   retained.
4. **Assembly**: `BlockCover{b}` proves
   `covered_ps_{b} : Covered RouteE.Coverage.PrimeBlock{b//8:02d}.ps_{b}`
   (block `b` lives in `PrimeBlock{b//8:02d}`, chunks of 8 blocks); `rfl`
   checks the exact chunk-prime partition, including `CoverSpecial00` in
   `BlockCover00` and `CoverSpecial01` in `BlockCover05`. `covered_allPrimes`
   splits `p ∈ allPrimes` into 8 chunk lists × 8/3 block lists (no large `rfl`)
   and applies the block covers. `primeCover_of_prime_lt` applies
   `mem_allPrimes_of_prime_lt`; `allSmallPrimeCover` instantiates
   `p := v.asIdeal.absNorm` and supplies `hprime` twice (for the lemma and for
   `PrimeCover`), then `v` and `rfl`.
5. **`Fact` completeness**: `PrimeCover p := p.Prime → ∀ v, v.asIdeal.absNorm = p → ∃ j, …`
   has no `[Fact p.Prime]` argument at the API boundary; the `p.Prime`
   hypothesis is supplied by `allSmallPrimeCover`'s `hprime`, and every
   `cover_p` (root and special) internally constructs
   `letI : Fact (Nat.Prime p) := ⟨hp⟩` from that hypothesis. No missing
   instance path.
6. **Coverage scope**: any `v : HeightOneSpectrum (𝓞 K28Cubic.K)` whose
   absolute norm is a prime `< 501264` (equivalently, every degree-one
   prime-norm prime ideal below norm bound 501264) gets
   `∃ j : Fin 92638, ordinaryClass j = ordinaryClassOfPrime v`. This includes
   the special branches (explicitly, via blocks 0 and 5) and all root
   branches. (Note the theorem is stated in norm form, so it also covers
   prime-norm ideals over any rational prime < 501264, not just degree-one
   over ℚ; the inertia-2 special ideals are handled inside `Specials`.)

## 4. Compilation timings, memory, disk

All builds `LEAN_NUM_THREADS=2`, `lake env lean <file> -o <olean>`, run via
`pwsh`; drivers `cert/compile_root_chunks.ps1` and `cert/compile_modules.ps1`.

| batch | files | wall | notes |
|---|---|---|---|
| root chunks 001..010, 034..445 | 412 | **1706.99 s (28.5 min)** | concurrency 6, `failed=0`, 18–34 s/file, 20–29 s/wave |
| CoverSpecial00 / 01 | 2 | 20.13 s / 20.11 s | 2-way |
| BlockCover 06..58 | 53 | **173.04 s** | concurrency 6, `failed=0`, 18–24 s/file |
| BlockCover 02/03/04 | 3 | 19.05 s | concurrency 3 |
| BlockCover 00/05 | 2 | 19.45 s / 19.26 s | 2-way |
| BlockCover 01 | 1 | 23.08 s | 1-way test |
| AllSmallPrimes | 1 | 18.99 s | loads 8 PrimeBlock + 59 BlockCover oleans |

Baselines: `Cover001` alone 15.6 s; `BlockCover01` alone 14.15 s; `BlockCover03`
20.61 s under 6 root compiles. 34 root oleans (`Cover000..033`) existed before
this task's main driver. Per-process WS 3.3–4.3 GB; 6-way ~20–26 GB; host free
RAM 47–54 GB of 93.6 GB throughout; no OOM. Driver logs
(`cert/scratch/buildlogs_root`, `cert/scratch/buildlogs_block`) are empty
success logs (`.err` files 0 bytes).

Disk: sources 86.8 MB; root oleans 2,127.9 MB; special oleans 141.8 KB;
block-cover oleans 658.6 KB; `AllSmallPrimes.olean` 219.9 KB. Peak transient
during 6-way compile: ~30 GB RAM + oleans; no swap pressure observed.

## 5. Reproduce from scratch

From repo root `D:\Spaces\Lean\Elkies28-line2`:

```powershell
$py = 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe'
# 1. Generate all 508 modules (needs RouteE.Cert.Specials source for specials):
& $py -B research/elkies28-rank/generation/route-e/gen_lean_certs.py cover
# or stepwise:
& $py -B research/elkies28-rank/generation/route-e/gen_lean_certs.py cover --roots 0 10
& $py -B research/elkies28-rank/generation/route-e/gen_lean_certs.py cover --special
& $py -B research/elkies28-rank/generation/route-e/gen_lean_certs.py cover --blocks 0 58
& $py -B research/elkies28-rank/generation/route-e/gen_lean_certs.py cover --assemble
# 2. Compile root chunks (6-way), then specials/block covers, then AllSmallPrimes:
& 'C:\ProgramData\scoop\apps\pwsh\current\pwsh.exe' -NoProfile -ExecutionPolicy Bypass -File `
    research/elkies28-rank/generation/route-e/cert/compile_root_chunks.ps1 -From 0 -To 445 -Concurrency 6
& 'C:\ProgramData\scoop\apps\pwsh\current\pwsh.exe' -NoProfile -ExecutionPolicy Bypass -File `
    research/elkies28-rank/generation/route-e/cert/compile_modules.ps1 -Modules `
    ((0..58 | % { "RouteE.Cert.BlockCover{0:d2}" -f $_ }) + 'RouteE.Cert.CoverSpecial00','RouteE.Cert.CoverSpecial01','RouteE.Coverage.AllSmallPrimes' -join ',') -Concurrency 6
```

`--roots A B` takes chunk indices 0..445; `--blocks A B` block indices 0..58.
`--pilot` generates only Cover000. Full generation without flags also runs
`gen_block_covers`/`gen_all_small_primes`; `.lake/build/lib/lean` must already
contain `RouteE.Cert.Specials.olean` (from coverage-audit's task-22) and the
root/primeblock oleans.

Artifacts for review: `cert/MANIFEST_cover.md`, `cert/SHA256SUMS`,
`cert/CHECKPOINT_cover.md`, `cert/scratch/CheckImportAllSmallPrimes.lean`
(independent import + axiom check, exit 0, 18.13 s).

## 6. Open integration item

Oleans were produced with `lake env lean -o` (no `.trace`; only `Core`,
`Cover000`, `CoverBase`, `TreeLift` carry traces). Once the root
`lake build K28OrdinaryRankGeneration` finishes, lead runs
`lake build -j 12 RouteE.Coverage.AllSmallPrimes`, which rebuilds the
generated modules through Lake and verifies glob registration/traces. Sources
are deterministic and current, so the rebuild should reproduce the same bytes.

## 7. E3 commit file list (for lead)

Verified against `git status`/`SHA256SUMS` at 02:08:

1. Generated Lean sources (new, 507 files, 86,616,815 B = 82.60 MiB; all in
   git, not ignored):
   - `proof/RouteE/Cert/Cover001..Cover445.lean` (445 files, 86,515,830 B)
   - `proof/RouteE/Cert/CoverSpecial00.lean`, `CoverSpecial01.lean` (2 files, 1,978 B)
   - `proof/RouteE/Cert/BlockCover00..58.lean` (59 files, 89,955 B)
   - `proof/RouteE/Coverage/AllSmallPrimes.lean` (1 file, 9,052 B)
   `proof/RouteE/Cert/Cover000.lean` is already tracked and unchanged.
2. Support Lean sources (new, coverage-audit's task-22, 2 files, 29,279 B;
   imported by special chunks / shared helpers, must land with or before the
   generated files): `proof/RouteE/Cert/Shared.lean`,
   `proof/RouteE/Cert/Specials.lean`. Total generated + support sources:
   86,646,094 B = 82.63 MiB (509 untracked files).
3. Modified in E3 scope: `research/elkies28-rank/generation/route-e/gen_lean_certs.py`,
   `research/elkies28-rank/generation/route-e/cert/CHECKPOINT_cover.md`;
   `lakefile.toml` (lead's globs `"RouteE.Cert.+"`, `"RouteE.Coverage.+"`).
4. Research artifacts (new): `research/elkies28-rank/generation/route-e/E3_FULL_COVERAGE.md`,
   `cert/MANIFEST_cover.md`, `cert/SHA256SUMS` (508 entries, 50,550 B),
   `cert/compile_modules.ps1`, `cert/compile_root_chunks.ps1`
   (`cert/compile_chunks.ps1` is an earlier superseded driver, optional).
5. Already tracked, unchanged, needed in closure: `Core.lean`, `CoverBase.lean`,
   `TreeLift.lean`, `Coverage/PrimeSieve.lean`, `Coverage/PrimeBlock00..07.lean`,
   `Coverage/PrimeCompleteness.lean` (plus coverage-audit's bridge modules
   `RouteE/PrimeIdealRootBridge.lean`, `RetainedPrefix.lean`, `TreeMembership.lean`).
6. Kept out of git via `.gitignore`: `cert/lean_data.json` (22 MB),
   `cert/certificates.jsonl`, `cert/certificates.txt`,
   `cert/prime_composites.u16le`, `cert/scratch/` (logs/build logs), oleans
   (`.lake/`), and other agents' `erh-port/` artifacts (`patches.diff`,
   `provenance.json` modifications, `E2_*.md`, `SPECIALS_HANDOFF.md`,
   `E3_audit_check.lean` are not part of the E3 commit).
