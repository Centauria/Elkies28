# Dependencies

The rank-28 proof is a self-contained Lake project. `lakefile.toml`,
`lake-manifest.json`, and `lean-toolchain` at the repository root are the build
definition shared by every module.

- Lean toolchain: `leanprover/lean4:v4.36.0`
  (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (from `https://github.com/leanprover-community/mathlib4.git`)

Do not run `lake update` or replace either revision. The official Mathlib
Olean cache for the pinned revision may be fetched with
`lake exe cache get`; project sources must be elaborated from the candidate
checkout.

## Project sources

- `proof/NonScalar/`: the generated ordinary non-scalar tree from
  `origin/main` commit `e3fc753abaf6f5f56fb8b2fb8b05f11b57666feb`, used as the
  authoritative source (3,268 files, about 5.2 GiB, 1,337 Batches, 1,337
  BatchIntervals, 93 Blocks, 149 Aggregates). It is not regenerated here and
  is not duplicated from B.
- `proof/OAI/`: 1,080 Lean files from E commit
  `94d1bd37f2d0009974b86ad7dda66956ed1db2c6`, plus the Apache-2.0
  `LICENSE-OpenAI` from that port. The upstream OpenAI formalization commit is
  `0a7d702ba75db81ba09de7600adeefcd637588c1`.
- `proof/RouteE/`: 549 Lean files from the same E commit.
- The B-delivered root modules for the localized/ordinary development, the
  adopted A algebraic components, the BDF cutoff generalizations, and the
  `RawKummer` import repair.

All Lean source in the target closure is tracked in this repository. No
prebuilt project Olean, external project checkout, private temporary source
directory, or Python pipeline is required to check the final theorem. The
third-party origins and licenses are documented in
[THIRD_PARTY.md](THIRD_PARTY.md).

## Build products

`/.lake`, `.olean`, `.ilean`, native/IR output, logs, caches, and local
replay scripts are untracked. They are not part of the candidate commit and
must not be copied from another research repository for acceptance. A clean
checkout obtains only the pinned Mathlib cache and then builds the closure from
tracked project sources.
