# Selected-minor component: replayed status and boundary

## Status

This is a bounded **external arithmetic** component for the actual selected
minor of `FullData.A`. It is not a numerical Lean global-index theorem, a
class-number certificate, or a proof of ordinary row relations/surjectivity.
The whole certificate remains split into independently checked pieces.

## What is delivered

`replay.py` is the single plain CPython 3.12 entry. Python portions use only
the standard library and execute directly; no `uv`, Conda, third-party Python
package, or shell launcher is required. Native Windows `clang++` is required
for the sparse-unit producer; fresh large modular arithmetic additionally
uses the explicitly supplied FLINT 3.6.0 C ABI, DLL and import library.
Those native libraries are not fabricated as Python packages.

`export_primitive.py`, `unit_bridge.cpp`, `flint_mod_det.cpp` and the public
constant/test sources are included. `unit_bridge.cpp` includes the parent
component's actual `SparseUnitReduce.cpp`; there is no opaque private producer
binary. `flint-imports.def` enumerates only the native DLL ABI calls used here.

With `--source-inputs`, the command:

1. exports the current signed `149155 × 92638` `FullData.A` from Lean;
2. independently decodes the source matrix and compares every entry;
3. replays all 92638 selected rows and all 76892 exact unit pivots, with
   1418963 integral row additions, obtaining the checked `15746`-square,
   11987260-nonzero core and its original labels;
4. uses the existing full `GlobalWitness` integer checker to establish
   `c B = d A[4]`, exports its 78261 nonzero coefficients, `d` of 35579 bits,
   primitive gcd and integral Bézout identity (one nonzero coefficient);
5. independently rechecks the exported labels, primitive coefficients, Bézout
   identity and an exact modular-determinant receipt; and
6. applies a separately verified strict integer bound to the modular ratio.

The checked determinant transformation is `det(B) = −det(core)`. Both row
and column original labels and the core-local dense CSR axis are checked.
No row swaps are silently introduced, and original column labels are not
mistaken for the reduced dense indices.

## Root-verified public replay

Command form (all paths below are explicit arguments; replace `INPUTS` and
the named receipt/output by the actual files):

```text
python -B research/elkies28-rank/checks/K28GlobalIndex/ExactMinor/replay.py ^
  --private-output NEW_PRIVATE_OUTPUT ^
  --source-inputs INPUTS ^
  --verified-receipt exact-mod-det.receipt ^
  --threads 2 --strict-quotient-bound 2097152
```

The actual main-agent run was:

```text
python -B research/elkies28-rank/checks/K28GlobalIndex/ExactMinor/replay.py
  --private-output .scratch/k28-root-index-review/public-source-complete-20261211-183407-358
  --source-inputs .scratch/k28-odd-primary-index/inputs
  --verified-receipt .scratch/k28-index-determinant/real-20261211t2103/exact-mod-det.receipt
  --threads 2
  --strict-quotient-bound 2097152
```

Whole outer command exit code: **0**.
UTC: **2026-12-11T18:34:07.3601208Z** to
**2026-12-11T18:37:19.2291256Z**. The final scalar result's `end_utc` is
18:37:19.202989Z. Use `README.md` for the one-command form and the fresh
native alternative. The public receipt is the aggregate stdout text plus each
child's private `.command.json`, `.stdout.txt`, and `.stderr.txt` files.

- Environment: native Windows, native CPython 3.12.14, repo-pinned Lean
  4.36.0/Mathlib, native clang/clang++, reviewed FLINT 3.6.0 producer ABI.
  Python optimization is explicitly cleared, and `_base_executable` avoids
  measuring a virtual-environment forwarding process.
- Current Lean export and the independent source export/comparison each
  returned 0. Selection and compilation each returned 0.
- Unit replay: UTC 18:34:48.055354 to 18:35:12.911146, exit 0,
  536392 KiB direct-child peak. Its stderr is exactly the recognized
  numeric `audited_replay_complete` progress lines; it is not accepted as
  arbitrary emitted text.
- Full-matrix primitive replay: UTC 18:35:12.913648 to 18:36:48.765596,
  exit 0, empty stderr, 1087240 KiB direct-child peak.
- The subsequent raw 16-line modular-receipt parser, ratio and primitive/gcd
  checks returned 0. It explicitly records fresh modular determinant execution
  as **false** in this invocation; only that large native receipt is cached.
  Current matrix/core/relation execution is **true**, not a blanket
  "everything from cache" claim.
- Public source compilation also passed exact small integer/sign controls.
  The real FLINT DLL `det` and classical-LU results agreed on six nonzero
  sample cores. A separately run real singular core had rank 3, determinant 0
  and producer exit 3, so the zero-data rejection branch genuinely executed.

Receipt:
`.scratch/k28-root-index-review/public-source-complete-20261211-183407-358.txt`.
The `input-hashes.json` and other machine-readable records are private witness
identity/output files only, **not Git manifests, theorem data, or committed
build products**.

## Independently rechecked modular data

At the proven prime `p=1000000007`, the raw receipt gives

```text
core determinant       280310566  (mod p)
selected determinant   719689441  (mod p)
relative sign         -1
rank_mod_prime         15746
```

Thus `det(B) = -det(core)`, and the separately parsed real value of the
primitive denominator has `d mod p = 749471937`. The modular ratio
`det(B) * inverse(d)` is centered to `-1048576`.

The producer ran both FLINT's `nmod_mat_det` and its own separately coded
classical-LU permutation/diagonal product, with identical residues. The
classical pivot columns are independently selected from the stored exact
entries, including tie fallbacks for structural/numerical singular pivots.
Native modular receipt:
`.scratch/k28-index-determinant/real-20261211t2103/exact-mod-det.receipt`.
Its arithmetic timings are builtin 60.999 seconds, classical LU 1215.063
seconds, and native producer peak 9271672 KiB.

The main agent also executed a separate native replay rather than accepting
the member's stdout alone. Its receipt is
`.scratch/k28-root-index-review/full-20261211-150451-884/independent-moddet.receipt`.
Both native methods agreed again: core 280310566, selected 719689441,
relative sign -1, rank 15746. Its producer direct-child peak was
9116.96875 MiB; reported builtin/LU CPU times were 34.838 and 1177.037
seconds. A later wrapper rejected its initially incorrect equality
`det_B = det_core`; this correctly caught the omitted `relative_sign=-1`
condition. The arithmetic receipt was retained, the scalar sign check was
fixed, and the bounded-ratio stage was actually rerun, not marked as another
fresh native determinant computation.

**No integer determinant is claimed merely from a modular residue.** The
strict input `0 < |det(B)|/d < 2^21` comes from the separately reviewed
K28GlobalIndex directed-interval component. Under that named component
boundary, the modular residue identifies the positive integer ratio as
`1048576 = 2^20`. The private result keeps the fields
`integer_determinant_reconstructed=false` and
`Lean_Nat_card_or_class_number_claimed=false`.

## Failed attempts are not accepted certificates

During final review, an early public command supplied FLINT options while
using `--verified-receipt`; that mixed-mode rejection retained all previous
arithmetic, not a new success receipt. Another invocation initially treated
the documented unit-progress stderr as arbitrary errors. A narrowly anchored
progress-line parser was added and the actual data replay was repeated.
A subsequent parser edit accidentally omitted its `lines` assignment,
causing a `NameError` after the real matrix/unit/primitive phases. That
`NameError` is retained as a failed wrapper run, not misreported as arithmetic
failure or as success. The now-complete outer run above supplied the genuine
end-to-end final receipt.

The occasionally omitted native stderr/progress, relative sign and map
label-mapping details were explicitly tested. No failed attempt was used to
infer `Nat.card` on an infinite type, nor to claim that a selected nonzero
minor by itself is the full relation lattice.

## What remains NOT YET closed

1. **Lean global index:** the existing
   `K28ActualOddPrimary.literal_presented_card_of_minor_bound` and related
   finite/two-primary statements still require their actual numerical minor
   and primitive data in a form that the kernel can check. This component
   supplies independently verifiable external data; it does not manufacture
   an unconditional `Nat.card (V ⧸ R) = 1048576` theorem.
2. **Actual ordinary class number:** no unique value of
   `NumberField.classNumber K28Cubic.K` is obtained here. No BNF, GRH,
   class-group generation, unit-index saturation or analytic class-number
   input was silently introduced.
3. **Final kernel connector:** the required only-`hrows`/`hpi`
   `actual_kernel_eq_of_rows_and_surjective` consequence is not closed by
   this arithmetic component. Existing conditional connectors retain their
   explicit card-equality hypotheses; they are not called ordinary exactness.
4. The full structural `(Z/2)^20` and all-odd-primary presentation belongs to
   the independently replayed parent matrix bound, not to this scalar modular
   receipt alone. Nothing here proves `rank_elkies28`.

The proof-flow documents and red-node ledger have not been changed to green.
