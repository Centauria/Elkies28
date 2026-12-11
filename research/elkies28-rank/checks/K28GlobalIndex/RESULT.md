# K28 literal signed presentation: exact external global index

**PARTIAL — matrix arithmetic closed by external replay; Lean numerical import and actual ordinary class number NOT YET.** For `A = FullData.A`, `V = OrdinaryCoordinates`, and `R = fullMatrixRelations` (all signed rows), the replay proves:

- `rank_Q A = 92638` and `V/R` is finite;
- `[V:R] = 1048576 = 2^20`;
- `V/R ≅ (ℤ/2ℤ)^20`, via its binary quotient. Of the 92,638 Smith diagonal entries, 92,618 are `1` and twenty are `2`. Every odd-primary component is trivial.

No ordinary ideal relations, ordinary generation, class number, GRH, or incomplete CRT run enter this deduction. The quotient above is **not** identified here with the ordinary class group of `K28Cubic.K`. The graph's Lean/class-number node is not closed.

## Replay

Use a native CPython, LLVM `clang++`, the pinned Lean/Mathlib dependencies, and Julia with ILP64 OpenBLAS. Neither `uv` nor a POSIX shell is required. From the repository root:

```text
python -B research/elkies28-rank/checks/K28GlobalIndex/replay.py INPUTS_DIR NEW_OUTPUT_DIR
```

Set `K28_BLAS_THREADS` to the desired bounded BLAS worker count (default `4`).
The recorded machine used `uv run --no-project python -B` merely as its CPython
launcher; the driver uses the Python standard library and does not run `uv`.

Unpack the separately delivered `k28-matrix-certificate-inputs.zip` into `inputs`. The replay uses the four inputs below; the fifth file `v2minor-inact.ops` is only for candidate regeneration. Both directories are private, the output must not already exist, and `--skip-bound` does **not** certify the index. If the toolchain has no `K28SignedSparse.olean` yet, prepare it with `lake build K28SignedSparse`. The replay evaluates the Lean exporter afresh but does not invoke another `lake build`. The launcher delegates to [ReplayNativeIndex.py](<ReplayNativeIndex.py>), which logs actual commands, child exits, UTC, and input/output hashes. On Windows the Lake/Julia launcher RSS is not the child peak; Julia reports its own peak in the bound stage.

| Private input | SHA-256 |
|---|---|
| `v2minor.ids` | `455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f` |
| `v2minor.pivots` | `c351f6b66acbdf2e7d815cbae18549502bb0eb082dae93cc74f8aacb3ba544ff` |
| `inact64.ops` | `3e74455a4149990d3ee4c5dcfb6d32f9e6f3d93c42ad251caa8d3cf5f56a8236` |
| `dixon-extra4-full.cert` | `83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2` |
| `v2minor-inact.ops` (optional producer input) | `08ab4f5c76620ae1e81b98d8183589cb4fefc785e39dad15f55e63812d36e56d` |

Archive SHA-256: `5c86f72d4a3bb483b355ae77457df467512946e3a68d67c84573ed344cde9722`. The inputs are witnesses, not assertions: the driver does not accept success just because a digest matches. No binary, manifest, log, or arithmetic cache is committed.

## Exact checks and conclusion

1. [ExportSigned.lean](<ExportSigned.lean>) evaluates `K28SignedSparse.entries`, identified with actual signed `FullData.A` entries by [`K28SignedSparse.mem_entries_iff`](<../../../../proof/K28SignedSparse.lean>). [source_matrix.py](<source_matrix.py>) independently decodes the current Lean payload and retained projection, and compares *every* signed entry and row, including all zero positions through the canonical sparse representation. Main input: 149,155 rows, 92,638 columns, 2,848,019 nonzeros.
2. [gf2_frame.py](<gf2_frame.py>) provides the binary frame. [verify_mod_two.py](<verify_mod_two.py>) independently checks an ordered sparse triangular submatrix and performs exact bit-polynomial elimination of the residual block; separately it checks twenty independent right-kernel vectors on **all rows**. Thus the rank over `ZMod 2` is exactly `83418 + 9200 = 92618` and the binary row quotient has order `2^20`. This step alone says nothing about rational rank or the integer index.
3. Let `B` be the square minor selected by the increasing original row IDs, and `L` its row lattice. [GlobalWitness.py](<../K28CRT/GlobalWitness.py>) decompresses a candidate primitive relation `c B = d A[4,:]`, checks `d > 0`, checks `gcd(d,c_1,…,c_92638)=1`, checks zero coefficients at all other unselected rows, and recomputes the exact dot sum at **every column of the original signed matrix**. The tall tape is only a compression mechanism for `c`; its pivots are not a nonsingularity assumption. The candidate was produced by Dixon lifting (see [PrivateDixon.cpp](<../K28CRT/PrivateDixon.cpp>)); neither that producer's modular solve nor its numerical intermediates are trusted by this verifier.
4. The *different* tape `v2minor.pivots` is replayed on `B` by [SparseUnitReduce.cpp](<SparseUnitReduce.cpp>). Each pivot is checked to be `±1`. Integral row additions and implicit integral column additions clear its block; removing the unit block preserves absolute determinant. There are 76,892 pivots and 1,418,963 row additions. The checked remainder is square of size 15,746, with 11,987,260 nonzeros. The reducer also supplies a separate `--trace` producer. No equivalence of a row subset with the full lattice is assumed.
5. [ExactProducts.jl](<../K28TightBound/ExactProducts.jl>) verifies `0 < |det B| < d · 2^21`. Candidate triangular transformations from LU are not assumed accurate. The verification bounds the deviation from identity using exact binary64 integer dot products (checked chunk-size bounds), directed enclosures, and an exact BigInt final comparison, with the [documented IEEE and BLAS semantics](<../K28TightBound/README.md#proof-of-the-numerical-comparison>). This is not a software determinant approximation or a Lean theorem. The checked residual norm is below one, so the minor is nonsingular, yielding full rational rank and finite quotient.
6. Nonsingularity makes the coordinates of `A[4,:]` in `B` uniquely `c/d`. Primitivity means the class of this row in `V/L` has order **exactly** `d`: if `d` divides every `t c_j`, Bézout forces `d | t`. Put `L' = L + ℤ A[4,:]`. Then
   `2^20 | [V:R] | [V:L'] = |det B|/d < 2^21`.
   The first divisibility is the surjective reduction to the binary row quotient, and the second is from `L' ⊆ R`. Both finite indices must therefore equal `2^20`; in particular `L' = R`. The binary reduction is an isomorphism by the equality of its domain and codomain orders. This determines the full Smith data, not just one local rank or a global cardinality.

The original candidate producer was ported to the stdlib-only [replay_exact_arithmetic.py](<replay_exact_arithmetic.py>) wrapper for a native POSIX system with M4RI. No fresh maximal-minor generation was certified during this Python migration; a Windows host lacking M4RI is deliberately rejected at that stage and directed to the actual witness-replaying `replay.py`. For the compact primitive candidate, the historical producer targets a 64-bit `long` system with GMP C++ and CBLAS development files. Its interface is `dixon MATRIX PRIME PANEL ROW_IDS SUBSET_OPS FULL_OPS EXTRA_ROW STEPS CERT_OUT`; for this witness use row `4`, the optional restricted tape as `SUBSET_OPS`, and the all-row tape as `FULL_OPS`. A no-certificate outcome of a bounded lift is not a numerical result. This producer is not required to execute in the native Windows replay, which checks the literal identity separately. The prior dyadic/Hadamard and mod-3 results are not inputs to step 6. In particular the old partial FLINT residue audit and the mod-four computation are not counted as fresh complete proofs of the index.

## Fresh independent receipts

- Base `de48962e4b8bc27e00208b98b5d31e635f6d30c3`, branch `local/k28-odd-primary-index`. Windows x64; Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; uv 0.13.13 / CPython 3.14.7; LLVM clang 23.1.7; Julia 1.13.4 / OpenBLAS 0.3.30 ILP64 Cooperlake, four BLAS threads.
- Lead end-to-end run: `uv run --no-project python -B research/elkies28-rank/checks/K28GlobalIndex/ReplayNativeIndex.py .scratch/k28-odd-primary-index/inputs .scratch/k28-odd-primary-index/recovery-index-20261211-003821-712`, 2026-12-11 **00:38:21.7171878Z–00:43:33.5097523Z**, exit **0**. Fresh Lean evaluation against installed dependencies, fresh C++ compilation, no cached arithmetic result. Exact primitive check 7.825 s / 1,109,128 KiB; unit replay 18.647 s / 537,452 KiB. Julia peak 8,388.8 MiB; `δ ≤ 5.70675613224678438e-08`. The checked integer floor of the upper bound on `|det B|/d` was `0x1003ae = 1049518`, not the quotient itself. The emitted markers were `EXTERNAL_MATRIX_CERTIFICATE rank_Q=92638 finite=true index=1048576` and `EXTERNAL_PRESENTATION invariant_factors=2^20 elementary=true odd_primary=trivial`.
- Independent comparison run: `julia --startup-file=no --math-mode=ieee .../test_tightbound.jl`, then the same command with `.../TightBound.jl CORE CERT`, four BLAS threads, 2026-12-11 **00:44:57.3411307Z–00:45:58.0101152Z**, exit **0**. All 318 small tests passed; the alternative second-product implementation also gave nonsingularity and the strict bound (`0x111bc1`, 8,376.7 MiB peak). It uses the additional rounded-BLAS error model documented with the verifier.
- Historical archive-to-result replay: unpacked the delivered ZIP into `.scratch/k28-odd-primary-index/packed-input-20261211-005524-937`, then invoked the subsequently retired `replay.sh` wrapper with that path and `.scratch/k28-odd-primary-index/delivery-replay-20261211-005524-937` under native Git Bash. 2026-12-11 **00:55:24.9578020Z–00:58:26.3859193Z** (including unpack), exit **0**. This wrapper only called the same [ReplayNativeIndex.py](<ReplayNativeIndex.py>) as the current `replay.py`; it is retained as a historical receipt, not a current cross-platform instruction.
- Python-entry independent replay: `uv run --no-project python -B research/elkies28-rank/checks/K28GlobalIndex/replay.py .scratch/k28-odd-primary-index/inputs .scratch/k28-odd-primary-index/python-index-20261211-024224-784`, 2026-12-11 **02:42:24.7868172Z–02:46:03.1121886Z**, exit **0**. This reran the literal export, independent source comparison, exact mod-two frame, primitive all-column check, exact unit-pivot reduction and dyadic bound, again with `δ ≤ 5.70675613224678438e-08` and `DET_QUOTIENT_UPPER_HEX=1003ae`. The flint/CRT task was not used or completed.
- Second independent all-column primitive check: `uv run --no-project python -B research/elkies28-rank/checks/K28CRT/BuildNativeGmp.py --build-dir NEW_DIR --dll JULIA_LIBGMP --row-inputs MATRIX ROWS TAPE CERT`, 2026-12-11 **00:56:49.0294609Z–00:56:55.6935709Z**, exit **0**. Fresh native GMP checker and ABI self-test, same original row and 35,579-bit denominator. Child peak not measured for this invocation.
- Earlier trials rejected bad path/unsafe output-directory combinations, and attempts to scan all candidate CRT residues did not finish. Those are not receipts for this replay.

Key SHA-256 (LF source files and logical outputs):

| File or output | SHA-256 |
|---|---|
| `ReplayNativeIndex.py` | `eef9f8bbb788db16fb30a2fc89a735872f16434398df56f64fe199f658665d2e` |
| `ExportSigned.lean` | `3a2aa57672385063cdc8b80571de75452932595689e8c4245a76961948ebb632` |
| `source_matrix.py` | `e1a6e193776cc376fda7456ed8a7ecf51c148386641b8a800dedc4540570a34e` |
| `gf2_frame.py` | `273fd21084480544aee6a1133290dba48955a75871dcca8518a20550fa7dd2bb` |
| `verify_mod_two.py` | `cbe58b1596b94f9313b4f0dceca51950c9c013cf0ec1b186339aab5214a7aacd` |
| `SelectRows.py` | `4566fbb25f421d26ffb6fb267fa66821aea08414f16d5a56fce5b371f0091af9` |
| `SparseUnitReduce.cpp` | `6c52a7791f9399f33d2512b79e3a8dea8f7c0d55e14a4f8f059c455e076b2092` |
| `GlobalWitness.py` | `193954f5ed24ebe58c2cd0271b1e7de53a79d359d73c42d88373223b45e37390` |
| `ExactProducts.jl` | `096524b5093a51911e9b8936fe4352d27f1a0e848aaf73a72458f026d03dd3ff` |
| `TightBound.jl` | `7082f265c684c67ca1fdfe189df6237dd83c668eee4f0188a61176da4639c714` |
| `test_tightbound.jl` | `a4a12ed69b517ea077355bdd3934812a94bd97149b14fd9fb8b17998b79f2828` |
| regenerated `actual.sparse` and `decoded.sparse` | `64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45` |
| regenerated `drop.frame` | `d7b269695181fca7c8b176d13ca5d6398fffc4ec262721e190a21f13289eab2d` |
| regenerated `minor.sparse` | `5c3684977f8e68aad7bf9bc64805972b55bbd53a66dfada95167266990fadd9b` |
| regenerated `core.sparse` | `c323e2fa885417edcf03fa28d5e97fd76e6be83f8168daa9754bb7b7ae464910` |

## Lean consumer and signature audit

Fresh `lean -j1 -o PRIVATE/MODULE.olean proof/MODULE.lean`, with the pinned `lake env printenv LEAN_PATH` and a leading private path, passed for `K28ModFourConsequence`, `K28SelectedRowLattice`, `K28PrimitiveRowIndex`, `K28OddPrimaryClosure`, `K28ExactGlobalIndex`, `K28FiniteTwoIndex`, `K28ExactCRTIndex`, `K28PresentedStructure`, `K28ActualPresentedCard`, `K28ActualArithmetic`, and `K28OddPrimaryFiniteIndex` in that order, 2026-12-11 **00:54:25.2428678Z–00:56:24.3459011Z**, all exits **0**. These modules were compiled afresh; imports outside this list were accepted from the existing cache. No fresh peak RSS measurement. A declaration/tactic scan and parsing the 40 actual `#print axioms` reports found no forbidden declarations in this chain and no dependency outside `propext`, `Classical.choice`, `Quot.sound`.

Selected actual `#print sig` / `#print axioms` lines (line wraps preserved in the premise list):

```text
theorem Elkies28.K28ActualPresentedCard.k28_presented_card_of_certificate : ∀ {s : Fin 92638 → Fin 149155}
  {r : Fin 149155} {c : Elkies28.K28IntegralKernelObstruction.OrdinaryCoordinates} {d : ℤ},
  (Elkies28.K28SelectedRowLattice.selectedMatrix s).det ≠ 0 →
    Matrix.vecMul c (Elkies28.K28SelectedRowLattice.selectedMatrix s) = d • FullData.A r →
      (∃ u v, u * d + ∑ j, v j * c j = 1) →
        0 < d →
          (FullData.A.map ⇑(Int.castRingHom (ZMod 2))).rank = 92618 →
            (Elkies28.K28SelectedRowLattice.selectedMatrix s).det.natAbs < 2 ^ 21 * d.natAbs →
              Nat.card Elkies28.K28ModFourConsequence.Presented = 2 ^ 20
'Elkies28.K28ActualPresentedCard.k28_presented_card_of_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

theorem Elkies28.K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective : Nat.card
      (Elkies28.K28IntegralKernelObstruction.OrdinaryCoordinates ⧸
        Elkies28.K28IntegralKernelObstruction.fullMatrixRelations) =
    Nat.card Elkies28.K28IntegralKernelObstruction.OrdinaryClassGroup28 →
  (∀ (i : Fin 149155), Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) →
    Function.Surjective ⇑Elkies28.K28OrdinaryPresentation.ordinaryPi →
      Elkies28.K28IntegralKernelObstruction.fullMatrixRelations = Elkies28.K28OrdinaryPresentation.ordinaryPi.ker
'Elkies28.K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

`lake env lean -j1 -o PRIVATE/All.olean proof/K28Audit/All.lean` passed, 2026-12-11 **00:57:15.8994035Z–00:57:36.7004456Z**, exit **0**, accepting other dependencies from the cache. The parallel direct `K28Arithmetic.Audit` check exited **1**, **00:57:15.8854519Z–00:57:18.4818052Z**, because `K28Arithmetic.olean` and twenty of its direct inputs were absent. No fresh top-level `K28Arithmetic.Audit` success is claimed; the cold build attempt had earlier hit `Lean exited with code 3221226505` on generated shards. It is distinct from the successful fresh `K28OddPrimaryFiniteIndex` check.

SHA-256 for the audited sources: `K28ActualPresentedCard.lean` `99fad86c1ccfbd93e13676dde607ea60a69f163f2930e885d35e07fdfeeaadd8`; `K28ActualArithmetic.lean` `91cb0adad43ea47b22e49f3d41f73b5e43113baf088780be22519beb51696186`; `K28ExactCRTIndex.lean` `ed246c67581a4b90b4284b20bd82f35e9b7d4eeef987d17dbc71cdbbd96a6c97`; `K28ModFourConsequence.lean` `862621145ef00b6a4570b444a209d16c14e57043365d7d145a7fe5ef55a850e1`; `K28OddPrimaryClosure.lean` `ea256e7d8b7a5db36a511618a3eb71d7c739bcc142f1d180433c2bbc1ec4cf26`; `K28ExactGlobalIndex.lean` `86136ef3aab1b8a46fafcd7e0f5676db7e9957602e8f57bec72a523e252da32a`.

## Current replay and resource boundary

The independently checked bounded literal build produced all 529 `K28FourData`/`K28ParityData` source objects, their ten helper targets, and a terminal `LITERAL_TWO_PRIMARY_KERNEL_REPLAY_OK`. This ran under the earlier controlled four-worker replay, not as a claim that the whole new Python literal driver has been rerun. The actual declarations are `K28ParityData.literal_kernel`, `literal_rank`, and `literal_ker`, and `K28FourData.literal_product`. [`K28ActualModFourMath`](<../../../../proof/K28ActualModFourMath.lean>) proves finite `Presented`, rational rank `92638`, trivial right kernel, and the exact two-primary equivalence/cardinality. [`K28ActualOddPrimary`](<../../../../proof/K28ActualOddPrimary.lean>) exposes the corresponding `literal_two_primary_card`, `literal_two_pow_dvd_global_index`, and the explicitly conditional `literal_presented_card_of_lt_two_pow_21` and `literal_presented_card_of_minor_bound`. Raw `#print axioms` output and `assert_axioms_only` restricted these to `{propext, Classical.choice, Quot.sound}`.

The literal source changes are additive: `git diff --cached --diff-filter=M --name-only -- proof` was empty before the Lean component was committed. Direct consumers `K28ActualOddPrimary`, `K28LiteralCardConnector`, and `K28Audit/All.lean` passed the recorded independent checks, with fresh certificate paths used for the new arithmetic.

The four registered auxiliary targets were also repaired and checked against the **same validated fresh literal build**, rather than by claiming a normal Lake-cache rebuild was equivalent. `K28CompactParity`, `K28DeterminantBoundCore`, `K28ActualOddPrimary`, `K28NakayamaAnnihilator`, and `K28LiteralCardConnector` returned Lean exit 0 in `.scratch/k28-odd-primary-index/scoped-cached-fix1-20261211-065500/`. The corrected [`K28ActualParity`](<../../../../proof/K28ActualParity.lean>) then returned Lean child exit 0 in 14 seconds (UTC 2026-12-11 07:01:06–07:01:20); its UTF-8 receipt is `parity-fix2-20261211-070030/receipt.txt` under that private directory. The outer Python print hit a GBK console encoding error *after* that receipt was written: this is not claimed as a zero exit for the wrapper and the already-finished Lean check was not repeated. All printed public axioms and `assert_axioms_only` checks passed with the standard whitelist. The actual rank wrapper is `K28ActualParity.fullMatrix_rank : Amod.rank = 92618`; its conditional determinant-to-cardinality theorem remains conditional. [`K28NakayamaAnnihilator`](<../../../../proof/K28NakayamaAnnihilator.lean>) now contains only two generic lemmas; an unfinished concrete K28 adapter was deleted, not counted as an annihilator datum.

A subsequent attempted `K28Arithmetic.Audit` Lake build expanded at least 27055 jobs because of its large imported project closure. It produced no final `K28Arithmetic/Audit.olean`; after the session interruption its previous job record is unavailable. It is **not** a successful full-audit receipt, and has not been restarted with unbounded parallelism. The Python literal driver defaults to four independent single-threaded Lean workers, hard-capping its worker count at four and at `max(1, cpu_count-1)`. The scoped Lake check was explicitly launched with `LEAN_NUM_THREADS=4`, not by an unsupported `lake build -j` argument. Interval/build target mismatches and arithmetic-resource failures are not counted as successful audit receipts. Source syntax checking used native CPython 3.12; the CRT self-test also passed. These small syntax/self-tests and supplemental cached-root compilations are not substitutes for the already recorded successful full matrix and literal arithmetic replays.

## Actual-class-number attempt: no certificate obtained

A separate, genuinely changed native PARI/GP 2.18.1 route first certified the supplied maximal order (`nfcertify(f,h)=[]`) and enabled `factor_proven=1`. It used the literal objects and `raw=a+b*nfisisom(f,h)[1]`, without the previously erroneous extra division by `dn`. It then tried `bnfinit(N,1,[0.2,0.2,20,10000,2,0])` with one GP thread, a 1.2e9-byte stack cap, and an independent 600-second watchdog. Private inputs and receipts are under `.scratch/k28-class-certificate/`; no source-tree artifacts or logs were committed.

The call did **not** return. The receipt is UTC 2026-12-11 06:38:28.232070Z–06:48:28.351488Z, elapsed 600.125 seconds; the last reported relation search was missing 1,896 relations after `[2318 x 424]` HNF work. `bnfcertify` never ran. There is no candidate class number, certified BNF, full unit basis, saturation/index proof, or true regulator from this attempt, and it does not prove impossibility. The separate finite raw-unit branch calculations likewise do not fill these gaps. This was not another retry of the old default call, and the same exhausted parameter choice must not be rebranded as a new replay.

## NOT YET

- [`K28ExactCRTIndex.presented_card_of_det_lt`](<../../../../proof/K28ExactCRTIndex.lean#L70-L111>) and `presented_equiv_of_card_and_rank` formalize the deduction with explicit arithmetic premises. [`K28ActualPresentedCard`](<../../../../proof/K28ActualPresentedCard.lean>) is a consumer, not an unconditional import of the external primitives or the strict bound. Its source includes `#print sig`, `#print axioms`, and `assert_axioms_only`.
- Not yet: a feasible Lean kernel replay of the actual primitive relation and strict determinant comparison, and an unconditional numeric `k28_presented_card` plus the resulting Lean odd-primary theorem. The prior separate private binary replay yielded `K28ParityData.literal_rank : Amod.rank = 92618`; it does not prove any of these integral facts in Lean.
- Not yet: the independent ordinary `NumberField.classNumber K28Cubic.K = n`. The [class-number report](<../K28ActualClassNumber/RESULT.md>) gives only residue, regulator, and class bounds, not a full unit lattice or an isolating interval.
- [`K28ActualArithmetic.actual_kernel_eq_of_rows_and_surjective`](<../../../../proof/K28ActualArithmetic.lean>) still takes the explicit cardinality equality as well as `hrows` and `hpi`. There is not yet a connector needing **only** `hrows/hpi`; neither of those inputs, ordinary exactness, nor `rank_elkies28` is proved here.
