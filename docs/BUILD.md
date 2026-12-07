# Building and auditing the K28 proof project

This branch turns the K28 large-ramified independence work into a single Lake
project rooted at this repository.  Every audited proposition is a separate
module under `proof/K28Audit/`, so it can be built and checked on its own.

## Requirements

- Lean 4.36.0 (`lean-toolchain` pins `leanprover/lean4:v4.36.0`, commit
  `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see
  `lake-manifest.json`)
- No Python, shell wrappers or external project installations are needed to
  check the theorem.  `lake` fetches the pinned dependencies itself.

## Commands

```bash
lake exe cache get          # once per machine: fetch mathlib olean cache
lake build K28Audit.All     # default target: build everything and assert axioms
```

Individual propositions can be checked in isolation:

```bash
lake build K28Audit.Core             # genuine objects, upper bound dim W <= 2
lake build K28Audit.CharacterInputs  # witnesses, positivity, evenness, small squares
lake build K28Audit.Frobenius        # actual Frobenius bits 110 / 101
lake build K28Audit.Independence     # new dim W >= 2 argument through the two functionals
lake build K28Audit.DimTwo           # the exact equality dim W = 2
```

`lake build K28FinalDimTwo` builds only the final theorem, without the audit
modules.

## What each audit module pins

| Module | Content |
| --- | --- |
| `K28Audit.AxiomCheck` | `assert_axioms_only` elaborator: whitelist {propext, Classical.choice, Quot.sound} and fail otherwise |
| `K28Audit.Core` | `ModTwoClassGroup`, `largeRamifiedClass`, `largeRamifiedW`, `largeRamifiedW_eq_span`, `finrank_largeRamifiedW_le_two` |
| `K28Audit.CharacterInputs` | `chi110_integral_ne_zero`, total positivity, `chi110_even_off_small`, `chi101_even_off_small`, `chi110_allSmallSquares`, `chi101_allSmallSquares`, and the `∀ v ∈ smallKPlaces` square conditions `chi110_hsq`/`chi101_hsq` |
| `K28Audit.Frobenius` | `largeRamifiedFrobeniusBits_chi110 = ![1,0,1]`, `..._chi101 = ![1,1,0]` |
| `K28Audit.Independence` | the two genuine additive functionals restricted to `W`, the 2×2 pairing matrix with determinants `0`/`1` on `(class 1, class 2)`, surjectivity, hence `2 ≤ finrank W` |
| `K28Audit.DimTwo` | `dimW_eq_two := le_antisymm finrank_largeRamifiedW_le_two two_le_finrank` plus the evaluation patterns |
| `K28Audit.All` | imports the above and runs `assert_axioms_only` on every published declaration |

`#print sig` and `#print axioms` commands are included in the audit sources, so
the fully expanded signatures and the axiom report are printed by the build
itself.

## Layout

```
lakefile.toml, lake-manifest.json, lean-toolchain   pinned build definition
proof/                       all proof sources (474 modules) + K28Audit/
docs/                        this documentation
research/                    removed; historical material is not needed for this target
```

`proof/` is the `K28Proof` library (`srcDir = "proof"`), with the historical
module names kept as roots so that `lake build <Module>` continues to work.
