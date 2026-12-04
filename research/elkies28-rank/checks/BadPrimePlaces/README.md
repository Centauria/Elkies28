# Elkies 28, direction D: kernel certificates for the twelve rational bad places

## Result

This directory closes two genuine arithmetic components; it does **not** declare or replace
`OMA.solution`.

1. `PrattCertificates.lean` proves, without external primality hypotheses,
   `ElkiesBK.P1.Prime` and `ElkiesBK.P2.Prime` for
   - `P1 = 315574902691581877528345013999136728634663121`;
   - `P2 = 376018840263193489397987439236873583997122096511452343225772113000611087671413`.
   It also derives `Elkies28.Pratt.prime_dvd_ΔZ`, dropping the two hypotheses of
   `ElkiesBK.prime_dvd_ΔZ`.
2. `BadPrimePlaces.lean` proves the literal set-level result
   ```
   Set.ncard (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ)) = 12
   ```
   and the corresponding `.Finite` theorem. This concerns the actual
   `HeightOneSpectrum (𝓞 ℚ)`, not a list of twelve numerals alone.
3. `HimClosed.lean` combines that exact cardinality with m4's independently checked
   `ScalarNormImage` and proves, with no numerical parameter,
   `13 ≤ dimUnitNormRange` for the actual `FactorPrimesAbove` map. Its consumer keeps only
   `hU : dimE28UnitSquare = 29` and the actual localized class bound `g_S ≤ 12` in the
   conditional finrank-28 arrow.

The last two statements are **not** an unconditional main theorem. Still open are the actual
26-primes-above/unit-space statement needed for `hU = 29` and the genuinely localized
S-integer class-group rank bound `g_S ≤ 12`, together with their external generation/GRH
boundary. No claim about those inputs is made here. `ELKIES28.Point` is not assigned a new
`OMA.solution` by any file in this directory.

## Proof architecture and trust boundary

### Large-prime certificates

`generate_pratt.py` asks PARI/GP for factorizations and candidate primitive roots, then emits
19 recursive Lucas (Pratt) certificate nodes. PARI is only a discovery tool. For every emitted
node, Lean proves:

- the displayed factor list multiplies to `p - 1`, by `norm_num`;
- every listed factor is prime, recursively;
- `a^(p-1) = 1` and `a^((p-1)/q) ≠ 1` in `ZMod p`.

`Mathlib.Tactic.ReduceModChar` constructs binary modular-exponentiation proof terms; the last
small numeral comparisons are ordinary `decide`. `lucas_primality_of_list` packages Mathlib's
`lucas_primality` with a generic prime-divisor-of-product lemma. Small primes are proved by
`norm_num` in the emitted source, not accepted from PARI. Rerunning the generator and comparing
hashes checks that the source and `pratt_tree.json` agree, but PARI output is never an axiom or
an imported Lean fact.

### Actual place count

`BadPrimePlaces.lean` uses `Rat.HeightOneSpectrum.primesEquiv` and
`valuation_equiv_padicValuation` to prove
```
v.valuation ℚ (n : ℚ) = 1 ↔ ¬ Rat.HeightOneSpectrum.natGenerator v ∣ n.
```
Together with `ElkiesBadPrimes.mem_badPrimes_iff`, this identifies membership in the literal
bad set with `natGenerator v ∣ 2 * ElkiesBK.ΔZ`. An explicit twelve-element subtype list is
shown to be duplicate-free and exactly the prime divisors of `2 * ΔZ`; the two large entries
use the Lucas theorems. `Set.ncard_congr' badPrimesEquiv` transfers the cardinality to the
actual height-one bad set. There is no ordinary/localized class-group substitution here and
no cubic-field prime-splitting claim.

### Norm-range consumer

`HimClosed.lean` imports m4's `ScalarNormConsumer.olean` without modifying m4. `run_checks.sh`
validates all seven entries of m4's `SHA256SUMS`, including its source, logs and oleans. The
resulting `thirteen_le_dimUnitNormRange_actual` has no `hcard`, GRH, generation or class-rank
argument. Its only imported mathematical dependency beyond this directory is m4's scalar
S-unit/norm construction and the previously built project modules in
`.scratch/descent-export`.

## Reproduction

Run serially from this directory:

```bash
./run_checks.sh
```

The script reuses the supplied `.scratch/descent-export` oleans and m4's hash-checked build;
it does not launch parallel `import Mathlib` builds. It regenerates the Pratt source, deletes
only this directory's three output oleans, compiles the following files in order, and retains
full stdout/stderr plus `/usr/bin/time` exit/RSS lines:

```bash
export LEAN_PATH=".:../m4:../../../.scratch/descent-export:$LEAN_PATH"
lean -o PrattCertificates.olean PrattCertificates.lean   # log: PrattCertificates.log
lean -o BadPrimePlaces.olean BadPrimePlaces.lean         # log: BadPrimePlaces.log
lean -o HimClosed.olean HimClosed.lean                   # log: HimClosed.log
```

`AuditAxioms.py` parses every printed axiom block across wrapped lines and requires exactly
7, 9 and 3 blocks respectively. Every block must be a subset of
`propext`, `Classical.choice`, `Quot.sound`; `sorryAx` is rejected. The source scan rejects
actual `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, and `#error` constructs. Finally,
`SHA256SUMS` records all sources, regenerated data, logs, oleans and the cross-member hash
receipt. Earlier manually captured `*-build.log` files are retained as development receipts;
the three plain `.log` files are the canonical final-build logs from `run_checks.sh`.

## Exact remaining obligations

The new rank-28 adapter still has exactly the two mathematical numerical premises displayed in
its type:

```
hU : dimE28UnitSquare = 29
hg : classTorsionRank2
  ((FactorPrimesAbove e28Normal (e28Normal.badPrimes (𝓞 ℚ)) e28Factor).integer
    (AdjoinRoot (e28Factor : Polynomial ℚ))) ≤ 12
```

The former base-count/`him` premise is gone. In particular, this directory does not turn a
conditional instance into an unconditional final solution and does not address the full
`Module.finrank ℤ elkies28.Point = 28` theorem without those premises.
