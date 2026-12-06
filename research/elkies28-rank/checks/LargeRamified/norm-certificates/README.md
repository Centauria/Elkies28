# Actual K28 off-small parity certificates

## Result actually established

`src/K28ActualEvenValuations.lean` proves both

```lean
∀ v ∉ smallKPlaces,
  Even ((v.valuation K28Cubic.K) chi110Unit.val).log
∀ v ∉ smallKPlaces,
  Even ((v.valuation K28Cubic.K) chi101Unit.val).log
```

in namespace `Elkies28.K28NormCert`. These are the real `heven`
inputs to `K28ActualFunctionals.lean`, not independence assertions or substitute
class groups. They do **not** assert any `smallKPlaces` local-square condition.
The terminal signature/axiom report is `runs/K28ActualEvenValuations.log`.
Both theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The two complete source trees `generated-tree-110-full/` and
`generated-tree-101-full/` contain 158 real witness chunks each, in 82
leaf/merge modules plus one root module, together with two shared core modules.
They use the existing definitions in `K28KummerWitnessData.lean` and
`K28KummerTotalPositivity.lean`, not a replacement data pack.

## Meaning of the certificate

For an actual relation factor `integralFactor a n = s - b θ`, where
`s = a*c1-(n+1)*k` and `b=n+1`, `K28LinearFactorNorm.lean` identifies the
absolute ideal norm with the literal integer `s^3+A*s*b^2+C*b^3`.
`K28AbsNormCount.lean` identifies valuation counts on a fibre with norm
multiplicity, under a verified unique-prime/memership condition.
`K28NormParityPrime.lean` obtains that condition from the real
Kummer–Dedekind ideal `(p,θ-r)` whenever the ordinary-prime nondivisibility
condition is available. Large-prime coprimality and the zero-membership case
are handled separately in `K28NormParitySoundness.lean`.

A generated row stores exact candidate factorization data, not an axiom. Lean
checks its integer norm equation. Arbitrary `Key → ZMod 2` weight functions
transport raw membership to the encoded `(p,r)` keys. Balanced merge trees
then prove key-pair cancellation. At the root, the explicit leftover stream is
empty for both complete character data sets. This is a mathematical proof of
all off-small valuation parities; it does not use the vector independence or
`dim W = 2` as an input.

## Reproduction and interrupted-run policy

`generate.py`, `generate_tree.py`, and `sources/scan_norm_parity.py` reconstruct
candidates from the actual Lean witness list and the checked-in
`FullMatrix/data/Valuations.tsv` export. That Python arithmetic is untrusted
scaffolding. `rowTest`, `rows_exact`, the finite key cancellation statements,
and their transport are decided or proved in Lean. No `native_decide` or
additional axiom is used.

`replay_tree.py` compiles one source module per Lean process using the pinned
Lean 4.36/mathlib dependency package. Its default plan is intentionally only a
smoke tree; replaying all character chunks requires `--all` for generation and
`--allow-full` for compilation. It may be parameterized explicitly:

```powershell
uv run --offline --no-project --python 3.12.14 python -I replay_tree.py `
  --plan generated-tree-110-full/build_plan.json `
  --jobs 2 --memory-mib 6144 --lean-threads 1 --allow-full `
  --build-dir <private-build-directory>
```

and analogously for `101`. The dependency-package path is a command-line
option. The current bootstrap runner uses the already compiled local base and
`norm-parity` objects; the separate final graph replay is responsible for
recompiling those base sources rather than silently asserting that bootstrap
objects make the whole proof independently replayed.

Every resumed module must have a receipt agreeing with its source SHA256,
olean SHA256, log SHA256, Lean version, and exit status. Compilation first
writes a `.partial.olean`; it is promoted to an `.olean` only after the Lean
process has returned successfully. The owned log is not treated as a lock, so
a Windows log-rename/viewer lock cannot cause a false failure. An orphaned
`.olean` after power loss is never a reuse credential.

`runs/110/logs/` and `runs/101/logs/` contain the independent per-module
successful compilation records, including the final roots. Corresponding
`runs/*/receipts/` carry the exact hashes. `runs/*/replay.log` is the original
replay transcript. The root report for `χ110` is
`runs/110/logs/K28NormCertTree110Root.log`; the analogous `101` report is also
included. No `.olean` or failed debugging log is committed as proof evidence.

## What is not claimed here

This checkpoint does not claim a global `hsq` hypothesis, the full functionals,
or the strict `dim W = 2` equality. Those require the remaining actual local
square certificates and a final clean dependency-graph replay. A conditional
assembly theorem elsewhere in `src/` is not a substitute for those proofs.
