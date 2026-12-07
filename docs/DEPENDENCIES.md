# Dependencies

The K28 proof is a self-contained Lake project: `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain` at the repository root are the only
build definition, shared by every module and every branch.

- Lean toolchain: `leanprover/lean4:v4.36.0`
  (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (fetched from `https://github.com/leanprover-community/mathlib4.git`)

Nothing else is required.  In particular, the proof does not depend on any
external project installation, prebuilt olean directory, helper executable or
Python pipeline: every module in the dependency closure is Lean source tracked
in this repository, and `lake build` resolves mathlib from the manifest.

The historical replay tooling and old research tree are not part of this
branch.  Build products (`/.lake`) and raw compiler logs are local to each
machine and are not tracked.  Every module needed by the final target is Lean
source under `proof/` and is built by Lake.
