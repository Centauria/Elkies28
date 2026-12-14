# RESULT: actual retained quadratic data

## Status and exact result

This bounded component is complete and independently replayed. It proves the actual retained character/non-square statement below, without `hrows`, `hpi`, a class-number hypothesis or a global-index hypothesis:

```lean
Elkies28.K28RetainedQuadratic.retained_short_nonsquares :
  ∀ (c : Fin 22 → ZMod 2), c ≠ 0 →
    ¬ IsSquare ↑(binaryElement shortUnit c) ∧
      ¬ IsSquare (-↑(binaryElement shortUnit c))
```

The certificate has rank 22. The actual raw/retained indices are

```text
[18, 19, 29, 39, 40, 42, 44, 45, 46, 47, 52, 57, 60, 61, 65, 69, 71, 72, 77, 80, 84, 85]
```

with rational primes

```text
[41, 41, 101, 137, 137, 157, 173, 181, 193, 197, 229, 257,
 269, 269, 281, 317, 337, 337, 353, 373, 397, 409]
```

`retained_rawPrime`, `retained_ordinaryPrime`, `retained_ordinaryClass` and `retained_eta_coordinate` attach these values to the actual `FullData`, root datum and ordinary presentation objects.

## Replay receipt

Branch: `local/k28-odd-primary-index`. The replay began with HEAD `120f8c69a9dfa773838f0e766863c93da1a0816c`; the session's original recorded main base was `de48962e4b8bc27e00208b98b5d31e635f6d30c3`.

The root agent ran the single replay entry with plain native Python 3.12.14:

```powershell
$python = 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe'
& $python research/elkies28-rank/checks/K28RetainedQuadratic/replay.py `
  --out .scratch/k28-retained-quadratic-replay-02
```

Overall UTC: `2026-12-14T05:29:04.162411Z` to `2026-12-14T05:30:14.288668Z`, followed by the local axiom/static checks. Overall return code: **0**.

| Step | Return code | UTC start | UTC end |
|---|---:|---|---|
| candidate screen `--check` | 0 | 05:29:04.162411Z | 05:29:04.834884Z |
| independent verifier | 0 | 05:29:04.835885Z | 05:29:04.960508Z |
| Lean generator `--check` | 0 | 05:29:04.961509Z | 05:29:05.043218Z |
| `lake build K28RetainedQuadratic` | 0 | 05:29:05.044217Z | 05:29:16.225454Z |
| `lake env lean -j1 proof/K28RetainedQuadratic.lean` | 0 | 05:29:16.226454Z | 05:30:14.288668Z |

Verifier output:

```text
RETAINED_QUADRATIC_CERTIFICATE_OK rows=22 rank=22 all_shortZ_nonzero=True
RAW_PRIME_SOURCE_MAPPING_OK K28C000 -> K28R000.datum*
EXACT_PRIMALITY_ROOT_ETA_AND_STAGED_EULER_OK
```

Environment: Lean 4.36.0, pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, native CPython 3.12.14. No PARI, Sage, network access or runtime `uv` was used. The direct Lean step freshly elaborated the source; imported dependency oleans were accepted from the existing build cache. This was not a cold whole-project build. Peak RSS was not sampled for this small bounded replay.

Full commands, stdout/stderr, per-step UTC receipts and the parsed axiom audit are retained privately under `.scratch/k28-retained-quadratic-replay-02/`, not committed. Git tracks the source and candidate data; generator `--check` authenticates the complete generated source against the committed scripts and candidate file.

## Axiom and declaration audit

The direct source printed `#print sig` and raw `#print axioms` for all 16 public declarations. `assert_axioms_only` also passed. The terminal theorem depends on exactly:

```text
[propext, Classical.choice, Quot.sound]
```

The small data definitions use only `propext`; no declaration has an additional axiom. The replay parser found exactly the 16 intended declarations and rejected no allowed result. It also checked declaration-anchored absence of `sorry`, `admit`, `native_decide`, `opaque`, `unsafe`, custom `axiom` and `implemented_by`. There are no `hrows/hpi` premises.

Earlier failed attempts are not success receipts: the first source build missed an `end`, and replay-01 used an incorrect expected-declaration list. Both were corrected and rerun from the actual commands above.

## What remains NOT YET

- This is the A-side retained rank certificate, not the A+B hidden-Kummer theorem.
- No reverse Kummer generator for a hidden class character is constructed here.
- No `allRows`, ordinary surjectivity, unconditional integer-kernel equality or `rank_elkies28` theorem is claimed.
- No exact ordinary class number or numerical Lean global-index/full odd-primary result is claimed.
- Proof-flow red nodes were not changed.
