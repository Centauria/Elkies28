# Coordinator verification record

`smx5n7aeg/m8`, direction d7, was accepted after independent replay and
mathematical review. The two new modules, signature inspector, replay script,
and local dependency copy are byte-identical to the submission. The local
`src/New/LiteratureInputs/BrumerStarkDual.lean` is also byte-identical to the
pinned upstream source. The submitted `sources.sha256` verifies all of them.

## Independent replay

From a separate source copy, the coordinator ran

```sh
bash .scratch/dk-sw-smx5n7aeg-m8-review/replay.sh
```

The unmodified replay script exited **0 in 10 min 33 s**. It used Lean 4.36.0,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, with the locked layer-36 Lake
library path and the shared compilation lock. It rebuilt the upstream dual
module, the five-declaration R32 transport, `PrimaryKernel`, `FullDyadicDual`,
and the signature/axiom inspection. The accepted R21/R32 dependencies otherwise
use the project's checked caches. Logs are in `replay-build/logs/` and the
library path is retained in `replay-lean-path.txt`.

The final receipt is

```text
M8_FULL_DYADIC_DUAL_REPLAY_OK: clean rebuild; 26 standard-axiom reports.
```

These divide as 5 (R32), 4 (PrimaryKernel), 7 (FullDyadicDual), and 10 (Inspect).
No axiom exceeds `propext`, `Classical.choice` and `Quot.sound`, and the new
source has no `sorry`, `admit`, custom axiom, `opaque`, `unsafe`, or
`native_decide`. Only nonfatal style warnings were emitted.

## Mathematical boundary checked

The primary-projection kernel argument uses the CRT on `ZMod (2^B * t)` and
requires the same finite-exponent bound obtained from `fullModulus`; no
unbounded exponent claim is made. Vanishing of the primary projected word hence
kills the original character by odd `t`, exactly where the accepted dyadic
integral-kernel theorem applies. Precomposition commutes with primary
projection and with the actual finite Galois twists. The twist/star proof uses
surjectivity of the actual ray-class projection and the source equivariance
theorem. `layerBoundedProjection` and `primaryCharacter_fullDualWord_apply`
therefore instantiate the real R32 word, not a newly defined parallel input.

The main signature retains R32's one-real, empty-finite-set covariant Fitting
input and quantifies over every unbounded anti-invariant Q/Z character. This is a
strengthening to full dyadic tensor annihilation, not Fitting membership on the
full dual, `AwayTwo`, a normalized unit, or a proof of `DKSWDyadicUnits`.
