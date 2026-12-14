# Route E3 cover pipeline checkpoint (cert-eng, task-23)

Status (2026-12-15 02:08): **Phase-2 full retained coverage complete**
(508 generated Lean modules compiled and axiom-audited; full-set deterministic
regeneration re-verified). Final artifact table, timings, signatures and audit
details are in `MANIFEST_cover.md` and `E3_FULL_COVERAGE.md`; this file records
the closing checkpoint and the one remaining integration item (owned by lead).

## Final state

- Generator: `research/elkies28-rank/generation/route-e/gen_lean_certs.py`
  (`cover` command). Full no-flag run regenerates all **508** generated files in
  **3.8 s** (`448 chunks`, 41,643 primes, 41,513 roots; 59 BlockCovers;
  AllSmallPrimes). Re-run at 02:07 rewrote all 508 files; every SHA-256 matched
  `cert/SHA256SUMS` (0 mismatches).
- Root chunks: `proof/RouteE/Cert/Cover000..Cover445.lean` (446 files;
  86,710,772 B; 41,634 non-special prime cover theorems). `Cover000` is
  already tracked in git; the other 445 are untracked, 86,515,830 B.
- Special chunks: `CoverSpecial00.lean` `[2,3,5,7,11,13,17,19]`,
  `CoverSpecial01.lean` `[48463]` (2 files, 1,978 B); dispatch to
  `Elkies28.RouteE.Cert.Specials.cover_{p}` (coverage-audit).
- Block covers: `proof/RouteE/Cert/BlockCover00..58.lean` (59 files, 89,955 B);
  block `b` proves `covered_ps_{b:02d} : Covered PrimeBlock{b//8:02d}.ps_{b:02d}`.
- Assembly: `proof/RouteE/Coverage/AllSmallPrimes.lean` (9,052 B): namespace
  `RouteE.Coverage`; `covered_allPrimes : Covered allPrimes`,
  `primeCover_of_prime_lt : ∀ p < 501264, Nat.Prime p → PrimeCover p`,
  `allSmallPrimeCover : ∀ v, Ideal.absNorm v.asIdeal < 501264 → Nat.Prime
  (Ideal.absNorm v.asIdeal) → ∃ j : Fin 92638, ordinaryClass j =
  ordinaryClassOfPrime v`. All three: axioms `[propext, Classical.choice,
  Quot.sound]` only (`assert_axioms_only` in-file and independent import
  `cert/scratch/CheckImportAllSmallPrimes.lean`, exit 0, 18.13 s).
- Oleans present under `.lake/build/lib/lean/RouteE/...`: 446 root (2,127.9 MB),
  2 special (141,840 B), 59 BlockCover (658,624 B), AllSmallPrimes (219,920 B).
  Produced with `LEAN_NUM_THREADS=2 lake env lean <file> -o <olean>` (drivers
  `cert/compile_root_chunks.ps1`, `cert/compile_modules.ps1`); `Cover000` was
  refreshed with `-o` at 01:37:35.
- `lakefile.toml` (lead) has globs `"RouteE.Cert.+"`, `"RouteE.Coverage.+"`;
  `proof/RouteE/Cert/Shared.lean` and `Specials.lean` (coverage-audit,
  untracked) are imported by the special chunks.
- Audit: 508 generated sources contain no `sorry`/`admit`/`native_decide`/
  `axiom`; all 41,634 root `cover_<p>` and 9 special `cover_p` use the
  `intro hp v habs; letI : Fact (Nat.Prime p) := ⟨hp⟩` shape; no missing
  `Fact` path. `cert/SHA256SUMS` has 508 entries and matches current files
  byte-for-byte (total 86,811,757 B = 82.79 MiB).

## Remaining item (lead)

Oleans were written directly with `lake env lean -o` and have no `.trace`
(only `Core`, `Cover000`, `CoverBase`, `TreeLift` carry traces), so a formal
`lake build` will rebuild the 500+ modules. Lead will run
`lake build -j 12 RouteE.Coverage.AllSmallPrimes` after the root
`lake build K28OrdinaryRankGeneration` finishes; sources are deterministic and
current, so that rebuild should reproduce these oleans. Do not start a
competing lake build.

## Earlier checkpoints (superseded)

- 01:17: root chunks mid-compile, BlockCover 01..04 compiled, Specials pending.
- 01:35: 446 root oleans + specials + 59 BlockCovers + AllSmallPrimes compiled;
  axioms audited; sample determinism checks passed (Cover000/034/100/250/445,
  BlockCover01).
- 01:38: `cert/SHA256SUMS`, `MANIFEST_cover.md`, `E3_FULL_COVERAGE.md` written.
- 01:37:35: `Cover000.olean` refreshed after source regeneration.
- 02:07: full 508-file deterministic regeneration verified against SHA256SUMS.
