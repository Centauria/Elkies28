# Coordinator verification record

`smx5td7ba/m5`, direction d5, was accepted as two independent checked packages:
finite-chain Selmer deletion after arbitrary coefficient extension, and exact
one-real residual replacement. It does not claim the full marked-to-one-real
covariant identification.

## Independent frozen replay

The three R39/R41/R43 source copies were checked to be byte-identical to the
accepted checkpoints. All source and library hashes were verified before
running

```sh
bash .scratch/dk-sw-smx5td7ba-m5-review/replay.sh
```

The replay exited **0 in 27 seconds** under Lean 4.36.0 and the pinned
Mathlib/DedekindZeta environment. It rebuilt all three dependencies, the two new
modules and `Inspect.lean`; no previously cached `.olean` from those accepted
components was used as a substitute.

All 39 specified axiom reports (15 from dependencies, 12 source reports and 12
inspection reports) contain only `propext`, `Classical.choice` and
`Quot.sound`. Source scanning rejects sorry/admit, custom axiom declarations,
opaque/unsafe definitions and native_decide. `build/axiom-audit.log` preserves
the receipt, while `Sources.sha256` pins new and reused Lean inputs.

## Mathematical scope audit

For the finite chain, `fitt_baseChange` is applied separately to every actual
Selmer module; the short exact sequence is not tensored. The Euler product is
mapped as a product, then individually converted to inverse signs by induction
using genuine units, with stage-specific square presentations retained. Initial
members need only exist in the arbitrary extended coefficient ring, so terminal
factor extraction does not manufacture an integral lift. The literal dyadic-minus
specialization uses the real minusScalarAlgebra.

For the residual replacement, the Unit-indexed square reindexing fixes the
actual distinguished real place. The common global/local fundamental cocycles
remain in place, and the native localized residual coefficient has exactly the
same range as R32's ray coefficient. `assembledEquivOfResidualRange` yields a
true group-ring linear equivalence of the Nabla modules, rather than merely
multiplying determinants. Fitting ideal invariance follows directly and after
ordinary base change.

Required commutation, stage stability and finiteness data are visible. There is
no fully marked-to-one-real roster transport in this result, no selRep-to-
AssembledModule identification, and no new hfit, normalized haw or unit theorem.
