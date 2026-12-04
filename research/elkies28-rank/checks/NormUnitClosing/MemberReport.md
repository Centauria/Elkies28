# Direction E: exact localized closing adapter

## Mathematical scope

This is a **bounded, conditional adapter**, not a solution of the original
Elkies28 main goal and not a replacement for `OMA.solution`.  It uses the
previously reviewed `NormUnitLocalized` module and leaves all three numerical
arithmetic inputs explicit:

* `hU : dimE28UnitSquare = 29`;
* `him : 13 ≤ dimUnitNormRange (factorNormMap ...) (FactorPrimesAbove ...)`;
* `hg : classTorsionRank2 (T.integer (AdjoinRoot e28Factor)) ≤ 12`, where `T`
  is the literal `FactorPrimesAbove` of `e28Normal.badPrimes (𝓞 ℚ)`.

No 26-place count, 12-prime count, generation statement, matrix-rank datum,
GRH statement, BSD statement, or localized class computation is introduced or
discharged here.  In particular `hg` is about the actual localized `T.integer`
ring, not the ordinary integral closure.  The canonical Selmer group is not
substituted for the norm-restricted closed model.

The source `NormUnitClosingAdapter.lean` proves:

1. `dimNormSel ≤ 16 + g_S` from `hU` and `him`, with `g_S` a transparent
   abbreviation for the exact localized class rank.
2. **Compatibility/sharpness:** `hU` and `him`, together with the existing
   lower bound `28 ≤ dimNormSel`, imply `12 ≤ g_S`.
3. From `hU`, `him`, and `hg`, both `dimNormSel ≤ 28` and
   `dimNormSel = 28`.
4. Under the same three inputs, `g_S = 12`; hence the residual class-rank
   upper bound cannot be relaxed to a strict bound below 12 compatibly with
   these unit-data hypotheses and the proved lower bound.
5. Under the same three inputs,
   `Module.finrank ℤ (WeierstrassCurve.elkies28 : Affine ℚ).Point = 28`.
6. A final fully explicit consumer repeats the `hg` type with the actual
   `FactorPrimesAbove ... .integer (AdjoinRoot e28Factor)` expression.  The
   independently imported declaration's printed type confirms no ordinary
   class-group substitution or type-level identification subsidy.

The three `local instance`s (irreducibility, Dedekind domain, fraction ring)
are the same algebraic instances used by `NormUnitLocalized`.  Imported
theorems do not export source-local instance declarations, so a client that
re-elaborates these expanded expressions must reconstruct them.  These are
proved structure instances, not new arithmetic premises.

## Build and independent import

Toolchain:

```text
Lean (version 4.33.1, x86_64-unknown-linux-gnu,
commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
```

From `.ultramath/smx456h43/m2/`:

```sh
export LEAN_PATH="$PWD/../../../.scratch/descent-export:$LEAN_PATH"
/usr/bin/time -v lean -o NormUnitClosingAdapter.olean NormUnitClosingAdapter.lean \
  2>&1 | tee NormUnitClosingAdapter.build.log

export LEAN_PATH="$PWD:$PWD/../../../.scratch/descent-export:$LEAN_PATH"
lean -o NormUnitClosingConsumer.olean NormUnitClosingConsumer.lean \
  2>&1 | tee NormUnitClosingConsumer.log
```

Final adapter build: **exit 0**, 2.64 s wall, 6,824,016 KiB maximum RSS.
Independent olean import/consumer: **exit 0**.  Exact exit receipts are in the
corresponding `.exit` files.  No concurrent Lean process was active for either
final build.

All seven main declarations print axiom dependencies contained in exactly

```text
[propext, Classical.choice, Quot.sound]
```

The complete outputs are in `NormUnitClosingAdapter.build.log` and
`NormUnitClosingConsumer.log`.  `NormUnitClosingAdapter.source-audit.log`
records a pass of the lexical check for prohibited proof shortcuts.
No `#error` or `sorryAx` occurs in the build or consumer output.

Final source and artifact hashes, together with the imported
`NormUnitLocalized` source/olean hashes, are in `SHA256SUMS`.

## Retained development history

The initial elaboration attempt failed because the expanded `FactorPrimesAbove`
and `dimUnitNormRange` expressions need the three source-local instances above,
and the pinned curve namespace also needed to be opened.  Its original Lean
failure output is retained as `NormUnitClosingAdapter.attempt1.log`; its exit was
1.  The first successful six-declaration build is retained as attempt 2, exit 0.
The final build adds the fully explicit localized consumer and remains clean.
Development source hashes printed before the respective builds were:

```text
attempt 1: 610ea7fea7642fda69f9584bfb42c901ea96ca1762590e6423046b189800e062
attempt 2: 314b536d5ee0c19fb8296323905c2708bd53b1454b2a25cb4cf0532e46e0b273
final:     1e12827dd70db5f643402655d6294ff2858fa9ee378134882eb2f963fc255e63
```

Nothing outside this member directory was modified.
