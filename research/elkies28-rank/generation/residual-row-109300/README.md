# Actual residual source row 109300 (k18)

## Result and exact theorem signatures

`proof/K28ResidualRow109300.lean` proves a genuine localized relation for source
row **109300**, residual index **18**, and transports it to certified position
**83436**.  This is one positive case only: it is not a family theorem, a
whole-matrix generation theorem, an ordinary integer relation, an ordinary
modulo-two surjectivity proof, or an `hgen`-based argument.

Namespace: `Elkies28.K28ResidualRow109300`.

```lean
residualRow109300OrdinaryPrime_eq : ∀ (i : Fin 14),
  ordinaryPrime (residualRow109300Retained i) = (residualRow109300Datum i).primeIdeal

localizedResidualRow109300 : ∀ (χ : Character),
  Amod.mulVec (characterEvaluation χ) (109300 : Fin 149155) = 0

certifiedRow_83436 : certifiedRow (83436 : Fin 92618) = (109300 : Fin 149155)

localizedResidualRow109300_at_certifiedIndex : ∀ (χ : Character),
  Amod.mulVec (characterEvaluation χ) (certifiedRow (83436 : Fin 92618)) = 0
```

The main relation invokes exactly
`K28LocalizedFiniteSparseSupport.Amod_mulVec_characterEvaluation_of_finite_bad_support`.
The index theorem reduces to `KrylovData.residualRow 18 = 109300`, proved by
`decide +kernel`.  No pending global mathematical hypothesis occurs in any of
these theorem statements.

## Actual input and exact semantics

The producer record is selected by exact source row from the existing
`research/elkies28-rank/generation/residual-relation-batch/worker-b/discovery.json`.
`verify_input.py` does not merely trust that JSON.  It replays the literal
`PackedCSR` slot, `ResidualRow` slot, targeted `invCode`/`keepCode`, relation
input, raw columns/raw leaves, actual `Datum` declarations, signed polynomial
norm, root and translated-root arithmetic, norm factorization, and coefficient
checks.  It rebuilds the record using `row-cert-data/generate.py` and also runs
worker-b's independent record checker; both comparisons passed and are recorded
in `semantic-replay.json`.

The actual `RelationInput.txt` line is **109301**:

```text
[8531390670796,3,-64350097230308850460210369660314961568992380424337297,6402312716800]
```

Thus `a = 8531390670796` and `b = 3`.  The integral scaling is the existing
`K28RowSixteen.scaledRaw a b`, with global `K28Cubic.c1 = 64023127168000`; the
fourth producer metadata literal is not substituted for that global constant.
The exact signed algebraic norm proved in the Lean source is

```text
-2637685268192287983680469669858306392259125306797468736857076960741624545280000000
```

`residual_norm_rowIntegral` and `residual_norm_scaled` retain the leading minus
sign.  Only the separate ideal absolute-norm theorem uses
`Ideal.absNorm_span_singleton` to identify the ideal norm with the positive
natural-number prime-power product.  Division by the decoded support primes
leaves cofactor exactly **1**.

There are **23** actual nonzero signed CSR entries: **9** explicit SmallNine
entries and **14** selected `Datum` entries.  No nonzero entry is deleted or
set to zero.  The selected coefficient valuation targets have the explicit
14-entry exponent vector `[1,1,1,1,1,1,1,1,1,1,1,1,1,1]`; the Lean proof uses
these exact valuations rather than assuming a generic all-ones lemma.
Selected-prime injectivity is finite and comes from pairwise-distinct rational
primes, not global raw-prime injectivity.

The selected quintuples `(raw, retained, prime, coefficient, datum)` are:

```text
15    15     29      1  Elkies28.K28R000.datum000
29    29     101     1  Elkies28.K28R000.datum014
31    31     107     1  Elkies28.K28R000.datum016
105   105    547     1  Elkies28.K28R000.datum090
174   174    947     1  Elkies28.K28R000.datum159
247   247    1433    1  Elkies28.K28R001.datum032
606   606    4517    1  Elkies28.K28R002.datum191
1232  1232   10139   1  Elkies28.K28R006.datum017
1755  1755   14951   1  Elkies28.K28R008.datum140
3259  3259   30347   1  Elkies28.K28R016.datum044
21202 21202  239527  1  Elkies28.K28Q009.datum185
24711 24711  283501  1  Elkies28.K28Q018.datum094
29285 29285  341597  1  Elkies28.K28Q029.datum268
47066 47062  573863  1  Elkies28.K28Q074.datum049
```

In particular, the last row is genuinely **raw 47066 → retained 47062**, proved
through actual `FullData.keep`, not an assumed raw/retained identification.
The nine SmallNine entries `(raw, prime, signedField, coefficient)` are
`(0,2,2,1)`, `(1,2,21,-10)`, `(6,5,7,-3)`, `(7,5,2,1)`,
`(8,7,5,-2)`, `(9,11,3,-1)`, `(10,13,5,-2)`, `(12,17,5,-2)`, and
`(13,19,3,-1)`.  Each has its literal raw-prime/primality/SmallNine witness in
Lean.

## Generator, replay, and compilation receipts

Run from `D:\Spaces\Lean\Elkies28-line1`, branch `local/k28-localized-mod2`,
with the bundled interpreter:

```powershell
$py = 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe'
& $py -B research/elkies28-rank/generation/residual-row-109300/verify_input.py
& $py -B research/elkies28-rank/generation/residual-row-109300/emit_lean.py --check
```

`emit_lean.py` is the cloned self-contained renderer.  It reads no existing row
proof and does not modify the input discovery record.  Its default input is the
existing worker-b discovery JSON and its default output is only the new owned
proof.  `--check` passed byte-for-byte on the final Lean source (`emit-check.log`).
`verify_input.py` writes only `semantic-replay.json` in this directory.

Exactly **one** whole-file Lean attempt was needed (of the permitted maximum
two).  It completed with real **RC 0**, not a timeout, in **83.943 seconds**:

```powershell
lake env lean -j1 `
  -o .lake/build/lib/lean/K28ResidualRow109300.olean `
  -i .lake/build/lib/lean/K28ResidualRow109300.ilean `
  proof/K28ResidualRow109300.lean
```

The exact machine receipt is `lean-attempt1-result.json`; compiler output is in
`lean-attempt1.stdout.log` (49 lines) and `lean-attempt1.stderr.log` (empty).
The only diagnostic is a non-fatal unnecessary-`simpa` linter warning at line
219 in the fixed `c1` factorization helper.  The process-wrapper peak-working-set
field is `null`, so no memory number is claimed; memory reporting was required
only for a failed attempt, and this attempt succeeded.

`assert_axioms_only` and `#print axioms` both passed in that same RC-0 compile:

- `residualRow109300OrdinaryPrime_eq`: `[propext, Classical.choice, Quot.sound]`;
- `localizedResidualRow109300`: `[propext, Classical.choice, Quot.sound]`;
- `certifiedRow_83436`: `[propext, Quot.sound]`;
- `localizedResidualRow109300_at_certifiedIndex`:
  `[propext, Classical.choice, Quot.sound]`.

There is no `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe`, or new axiom
in the finished certificate.  No second Lean attempt is needed merely to repeat
these successful audits.

## Final artifact hashes

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| `proof/K28ResidualRow109300.lean` | 22385 | `7b1b962041038e6bb7e72d182bb9c61c4f24f50db03104407a78f8a4c6206ba3` |
| `.lake/build/lib/lean/K28ResidualRow109300.olean` | 3428480 | `dd9a9ccd62fe31a167560ccf6ce8ca7a3ec3d23181e2ed5714ff093c1335992d` |
| `.lake/build/lib/lean/K28ResidualRow109300.ilean` | 94044 | `bebbfc1e6b8a0657f832a3cfd1f61c5ca8c3facb01f5a1c623f176c20b998fb4` |

The final source has 444 lines.  `artifact-hashes.json` additionally records
hashes of the emitter, verifier, and semantic replay.  The input worker-b
`discovery.json` replayed here has SHA-256
`14667e2599e8cda14895aea996ec17dd2887ef4cb0e48c0126b16cc5fb9caf44`.
No lakefile, shared proof, shared generator, documentation, or other worker
output was modified by the delegated producer, and no git commit was made by it.

## Lead verification and registry build

The lead independently replayed this exact proof, with source SHA-256
`7B1B962041038E6BB7E72D182BB9C61C4F24F50DB03104407A78F8A4C6206BA3`,
using `lake env lean -j1` and explicit outputs.  `lead-replay-result.txt` records
`RESIDUAL_109300_LEAD_RC=0` in `85096` ms, with the four assertions at the
permitted standard three axioms (the literal index uses `propext, Quot.sound`).

The lead also directly reran `verify_input.py`; its actual return code is recorded
as `SEMANTIC_REPLAY_LEAD_RC=0`, and `semantic-replay.stdout.json` reports
`status: pass`, cofactor `1`, a negative signed algebraic norm, and all 23 real
raw/retained prime-coefficient-datum entries.  `emit_lean.py --check` is a separate
alignment check against the proof's semantic producer inputs.

After registering only the new module in `lakefile.toml`, the lead ran
`lake build K28ResidualRow109300:leanArts`.  `registered-build.result.txt`
records actual `REGISTERED_RESIDUAL_109300_RC=0` and elapsed `94389` ms for
this same source hash.  The large dependency replay is not a tracked artifact;
`registered-build.stdout.log` locally retains the genuine named-build output.
Its `axioms ok` assertions match the direct compilation, including the original
localized row on `characterEvaluation χ` and its certified-index transport.
It ends `Build completed successfully (25797 jobs)`, where Lake's job count
includes dependency replay.  This fifth distinct source-row proof still supplies
neither the whole certified row family nor ordinary modulo-square generation.
