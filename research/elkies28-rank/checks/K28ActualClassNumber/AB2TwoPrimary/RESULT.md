# AB2 two-primary result

## Proved component

Two source modules were added:

- `proof/K28FiniteTwoPrimarySurjection.lean`: `twoPrimaryMap` and
  `twoPrimaryMap_surjective`, proving that a surjection from a finite additive
  commutative group remains surjective on two-primary components.
- `proof/K28AB2TwoPrimary.lean`: the induced map from the actual signed
  presentation to the real ordinary class group and its two-primary restriction.

Under exactly the original independent premises

```
hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0
hpi   : Function.Surjective K28OrdinaryPresentation.ordinaryPi
```

the new terminal declarations prove

```
ordinary_twoPrimary_exp_two hrows hpi :
  ∀ x : AddCommGroup.primaryComponent OrdinaryClassGroup28 2, 2 • x = 0

ordinary_twoPrimary_card hrows hpi :
  Nat.card (AddCommGroup.primaryComponent OrdinaryClassGroup28 2) = 2 ^ 20

ordinary_twoPrimary_equiv hrows hpi :
  AddCommGroup.primaryComponent OrdinaryClassGroup28 2 ≃+ (Fin 20 → ZMod 2)
```

The upper bound is the presented two-primary surjection; the lower bound embeds
`ClassCount.twoTorsion OrdinaryClassGroup28` and uses the reviewed AB1 theorem
`twoRank = 20`. No exact class number, global presentation cardinality, odd-
primary statement, or exactness premise is hidden in these declarations.

`proof/K28AB1Final.lean` was also slimmed to import the actual mod-four theorem
rather than the much wider analytic conditional module, and its terminal rank
step was made explicit. Its mathematical statement is unchanged.

## Independent root replay

Command, from the repository root with native unoptimized Python 3.12.14:

```
python -B research/elkies28-rank/checks/K28ActualClassNumber/AB2TwoPrimary/replay.py \
  --out .scratch/k28-ab2-public-replay-01
```

Overall interval: `2026-12-14T09:40:59.143880+00:00` through
`2026-12-14T09:41:58.952548+00:00`. Every stage returned 0:

| stage | UTC start–end | peak Job bytes | return code |
|---|---|---:|---:|
| generic | 09:40:59.143880–09:41:03.766260 | 2,814,160,896 | 0 |
| AB1 source | 09:41:03.773144–09:41:21.404553 | 15,254,040,576 | 0 |
| AB2 source | 09:41:21.410553–09:41:46.090061 | 15,421,120,512 | 0 |
| independent import/audit | 09:41:46.098061–09:41:58.952548 | 14,697,336,832 | 0 |

The root read the raw `audit.lean.log`, not only the driver exit code. It contains
all 11 expected `#print sig` and raw `#print axioms` outputs. Every declaration
uses only `{propext, Classical.choice, Quot.sound}`; `assert_axioms_only` also
passed for all 11. The raw terminal signature has no class-number, global-index,
GRH, hidden-Kummer, or odd-primary premise.

Every Lean tree had a Windows Job Object memory hard cap (4 GiB generic, 24 GiB
AB1/AB2/audit), 20 percent whole-machine CPU hard cap and below-normal priority.
The environment fixed `LEAN_NUM_THREADS=1`; Lean received `-j1 -s65536 -M14000`.

### Cache boundary

The generic, AB1 and AB2 sources were freshly elaborated into the new private
replay directory. Other imports used the fixed local oleans and the explicitly
accepted historical validated caches:

- `.scratch/k28-odd-primary-index/literal-fresh-20261211-021215-611/build`;
- `.scratch/k28-odd-primary-index/four-assembly-20261211-014326-441/split`.

Thus this is a fresh component replay, not a cold rebuild of the 149155-row or
92638-column literal certificates. No broad `K28Arithmetic.Audit`/`K28Audit.All`
claim is made: no shared interface or existing numerical theorem was changed.
The actual new consumer is the independently generated audit importing the new
private AB2 object.

## Environment and source hashes

- Git head before this component commit: `42e23175aa23ef5ebcb30b3ad7a4faa82b684f4c`;
  original task base remains `de48962e4b8bc27e00208b98b5d31e635f6d30c3`.
- Lean `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, native Windows.
- Python `3.12.14`, standard library only; no `uv`, Bash, `native_decide`, or
  external numerical candidate is used by this pure proof component.

SHA-256:

```
bb9a774ae58c0cd247a9dbe97a4ac10502cc0f8b4562243c410574e6020e1077  proof/K28FiniteTwoPrimarySurjection.lean
151ab9163dd453664f0874bedf1210408cc03dee06834fc2585855e5a92af080  proof/K28AB2TwoPrimary.lean
059e2fcb3b7662e426d747bf623dfe52effe9caef563e3cc4226bd56a9d6f91f  proof/K28AB1Final.lean
c3998c392dcc11c9dd4b9c1863c6e022df0ffa702b056fb8da15ac4777aca7cb  proof/K28ActualModFourMath.lean
7e801f85be4658b0efa428f2a24906d6944c7d47fa6afeca2aed4cc7ed21d04e  proof/FullData/Matrix.lean
dd67ffb6c3b083758cf0049440146bd15ed781ea7317f26257d422866e56ceaa  research/elkies28-rank/checks/K28ActualClassNumber/AB2TwoPrimary/replay.py
13bf17106153169e0b8253165536c063872eabbb9c35ae4ff4ec7fb535cf17ec  research/elkies28-rank/checks/K28ActualClassNumber/AB2TwoPrimary/RunLimited.py
```

Private receipts and logs are under `.scratch/k28-ab2-public-replay-01/`.
Earlier failed attempts are retained separately in
`.scratch/k28-memory-limited-runner/` and `.scratch/k28-ab2-cached-deps-01`
through `-05`: they include process-setup errors, recursion/heartbeat limits,
ordinary Lean type errors, and a parallel Lake dependency-build memory failure.
They are not success receipts. The successful final direct run before the public
replay was `.scratch/k28-ab2-cached-deps-06`, return code 0.

## NOT YET / unchanged red nodes

- Producers for all 149155 actual row relations (`hrows`) and ordinary
  surjectivity (`hpi`) remain independent red nodes.
- `NumberField.classNumber K28Cubic.K = n` for a computed unique `n` is not
  proved here.
- `Nat.card (V ⧸ R) = n` and the complete numerical Smith/odd-primary Lean
  certificate are not proved here. The external global-index calculation and
  the one-column modular Lean certificate do not fill these gaps.
- The original integer-kernel equality connector still needs its two numerical
  inputs plus `hrows/hpi`; this AB2 component does not call it unconditional
  ordinary exactness and does not prove `rank_elkies28`.

Accordingly, no proof-flow red node was recoloured and no ledger completion claim
was made. No JSON manifest, log, cache, or build product is a source deliverable.
