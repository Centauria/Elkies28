# Route E3 cover pipeline checkpoint (cert-eng, task-9)

Status: checkpoint after lead m00935 scope narrowing. `Cover000` pilot generated,
compiled, and axiom-checked. No full 400+ chunk generation run yet.

## Generated/verified in this step

- `proof/RouteE/Cert/Cover000.lean` (194,942 bytes; 4,286 lines; 97 primes
  `23..571`, 98 root certificates, block 0).
- `research/elkies28-rank/generation/route-e/gen_lean_certs.py` now contains the
  cover-generation functions (`cover_plan`, `gen_cover_chunk`,
  `gen_block_covers`, `gen_all_small_primes`, `gen_cover`; CLI commands
  `cover [--pilot]`, `all`).
- Scratch only: `cert/scratch/CheckCover000.lean`, `cert/scratch/cover000_build.log`,
  `cert/scratch/check_cover000.log`.
- No other source files changed in this step (besides this checkpoint and
  scratch; `lakefile.toml`, `PROGRESS.md`, `proof/RouteE/*.lean` untouched).

## Commands

Python (no `python` in PATH):

```
C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe -B research/elkies28-rank/generation/route-e/gen_lean_certs.py cover --pilot
```

(From repo root `D:\Spaces\Lean\Elkies28-line2`.)

Compile pilot:

```
$env:LEAN_NUM_THREADS='2'; lake env lean proof/RouteE/Cert/Cover000.lean
```

Axiom/signature check (same content + `#print sig`/`assert_axioms_only` appended;
direct `lake env lean` writes no olean, so import check waits for lakefile
registration of `RouteE.Cert.Cover000`):

```
$env:LEAN_NUM_THREADS='2'; lake env lean research/elkies28-rank/generation/route-e/cert/scratch/CheckCover000.lean
```

## Pilot measurements

- Generation: 0.2 s (97 primes, 98 roots, 194,942 bytes).
- Compilation: **exit 0, 15.09 s wall** (`LEAN_NUM_THREADS=2`), clean output
  (empty log). Check-copy compile: exit 0, 15.02 s wall.
- Axioms: `Elkies28.RouteE.Cert.Cover000.covered` depends on
  `[propext, Classical.choice, Quot.sound]` only.
- Imports of the chunk: `RouteE.Cert.CoverBase`, `RouteE.Cert.TreeLift`,
  `RouteE.RetainedPrefix`, `roots.K28R000`, `Mathlib.Tactic.ReduceModChar`.
  Root-module oleans are already present in `.lake/build/lib/lean/roots` (208
  oleans), so importing them is cheap; the 15 s is mostly elaboration of the
  certificate proofs (98 roots + 97 primes).
- Exact public signatures:
  - `def Elkies28.RouteE.Cert.Cover000.chunkPrimes : List ℕ`
  - `theorem Elkies28.RouteE.Cert.Cover000.covered : Elkies28.RouteE.Cert.Covered Elkies28.RouteE.Cert.Cover000.chunkPrimes`
  (private helper `getCover : (i : Fin chunkPrimes.length) → PrimeCover (chunkPrimes.get i)`,
  plus `cover_<p> : PrimeCover p` for each prime and
  `theorem chunkPrimes_length : chunkPrimes.length = 97 := rfl`.)

## Full pipeline plan (not run yet)

`gen_lean_certs.py cover` (no `--pilot`) writes:

- 446 ordinary root chunks `proof/RouteE/Cert/Cover000..Cover445.lean`
  (446 chunks; 41,513 roots; each chunk ≤ 100 roots except a handful of
  block-end chunks with fewer roots: root counts 1..100; 1..120 primes/chunk;
  total ~85 MB estimated at ~195 KB per ~100-root chunk).
- 2 special-fibre chunks `CoverSpecial00.lean` (block 0: 2,3,5,7,11,13,17,19)
  and `CoverSpecial01.lean` (block 5: 48463); these import
  `RouteE.Cert.Specials` (not generated yet) and dispatch to
  `Specials.cover_<p>`.
- 59 block covers `proof/RouteE/Cert/BlockCover00..58.lean`: each exposes
  - `covered_ps_<bb> : Covered RouteE.Coverage.PrimeBlock<bb>.ps_<bb>`
  - `covered_primes_<cc> : Covered RouteE.Coverage.PrimeBlock<cc>.primes`
  assembled from the chunk `.covered` lemmas with `covered_append` (ordering
  matches `ps_<bb>` via `rfl`).
- `proof/RouteE/Coverage/AllSmallPrimes.lean` (requires `Specials.lean` to
  exist first): namespace `Elkies28.RouteE.Coverage`:
  - `theorem covered_allPrimes : Covered RouteE.Coverage.allPrimes`
  - `theorem primeCover_of_prime_lt (p : ℕ) (hp : p < 501264) (hprime : p.Prime) : PrimeCover p`
  - `theorem allSmallPrimeCover (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (hlt : v.asIdeal.absNorm < 501264) (hprime : v.asIdeal.absNorm.Prime) : ∃ j : Fin 92638, ordinaryClass j = ordinaryClassOfPrime v`
  - `#print sig` + `assert_axioms_only` for all three.

Expected full-run cost: 448 chunks; pilot suggests ~15 s/chunk with 2 threads
(wall may rise for chunks importing several root modules, but root oleans are
prebuilt). Serial ≈ 110 min; 8-way parallel ≈ 15–20 min. Each chunk is
independent; `BlockCover*`/`AllSmallPrimes` are tiny. Kernel memory per chunk
not separately measured (process finished within 15 s, no OOM; host 93 GB).

## Specials design (for next stage; not written)

- Special columns: `K28Special.column000..column014` (leaf C000 k=0..14) and
  `column4899`, `column4900` (leaf C024 k=99,100); retained indices all
  `< 41782` (raw < 41782), so `keep_eq_self` applies.
- Link: `K28RawPrimeLookup.rawPrime_of_mem` + `ordinaryClass` /
  `ordinaryClassOfPrime` (or existing `rawClass_ofDatum_of_mem` for Datums);
  for 48463 the two roots have Datums; for the 15 low specials the columns are
  literal `Column` entries in `K28Special.specialData`.
- Exhaustion: use `special_coverage.json` set-equality/pair/triple theorems
  plus showing `v.asIdeal ∈ (Ideal.span {(p:ℤ)}).primesOver`; for p=7,11,13
  the pair contains one degree-1 and one degree-2 ideal, so norm p selects the
  degree-1 branch (needs inertia-degree/absNorm argument); for p=2,5,17,19,48463
  the degree-1 ideals are the pair/triple members.

## Remaining work

1. Lead registers `RouteE.Cert.Cover000` in `lakefile.toml`; then
   `lake build RouteE.Cert.Cover000` and an import-based `assert_axioms_only`
   check can be run without the scratch copy.
2. Write `proof/RouteE/Cert/Specials.lean` (special-prime coverage).
3. Full generation + parallel compile of 446+2 chunks, BlockCovers, and
   `AllSmallPrimes.lean`; final `assert_axioms_only`.
