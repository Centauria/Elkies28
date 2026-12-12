# Primitive two-relation certificate — actual data and correction

**PARTIAL: two explicitly expanded signed left relations are complete as a primitive rank-two coordinate plane, not as a complete left-kernel basis. Their unit-face images still require independent exact-unit data. No actual class number is obtained here.**

## Independently replayed exact results

`ExactBlockedDet.cpp`, freshly compiled by the root Python driver, independently
verified the declared row-tape as well as the actual selected matrix and computed

```text
EXACT_BLOCKED_DET prime=1000003 n=92638 residual_dim=9954 det=854188
```

All matrix inputs were freshly exported from the repository's current
`FullData.A`, then independently decoded and compared. This gives
`rank_Q(A)=92638` and the corresponding left nullity is exactly **56517**.

The public compact pair expands to 78455 nonzeros in each of its vectors.
Every coefficient length is at most 421 bits. Replaying 10050 compact original
row coordinates and 1425533 reverse row-additions, then checking both vectors
against all 92638 actual columns and 2848019 entries, succeeds. Three compact
2-by-2 minors descend from a nonzero gcd to 2 and then 1.

Independently reading the expanded *original* rows 0,1,2 yields two minors

```text
d01 = -3036826631094800079110001212158435466523471075525460849345276424260239953929932114260723456802172004373068298052571344041401794915857582911648781222485979989393378435638071814884895653008770698688038583659071102404160492465778714180607199156464473
d02 = -1086899017143116484353558159196306062099461431411653416286416059267535853736146654775776464731593767020164296678043890360688699772247019073072810639022292088114434522350725541041382669496486745874276352111752903797758219555736250127482966678523968562
```

with `gcd(|d01|,|d02|)=1`. No all-minors loop or candidate binary search is
needed: once their gcd is one, subsequent minors cannot change it. This gives
Smith invariants `(1,1)` of this particular 149155-by-2 pair matrix and hence
saturated/primitivity inside **its own** two-dimensional rational plane.
Producing this pair does not supply the other 56517 rational relations.

## Errors and corrected scope

An earlier private arithmetic note incorrectly computed
`149155−92638 = 2` and called this the complete integer left kernel.
Independent semantic review caught the dimension error before the component
was committed. That conclusion is withdrawn; it must not be fed to unit-index
or class-number reasoning. The actual integer-vector, nonzero-minor and
coprime-minor computations remain valid after rescoping. Private original
receipts are retained with errata rather than silently relabelled.

Root `pwsh-f50bb50449284e8d` performed a valid negative-native-rank and vector
replay, but the wrapper's earlier printed label incorrectly said complete left
kernel. It is not accepted as a receipt for that nonexistent theorem. The
corrected wrapper marks the exact remaining left nullity instead.

## Final root replay

```powershell
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28GlobalIndex/PrimitiveLeftRelations/replay.py --output .scratch/k28-primitive-left-plane-public-root03 --runtime .scratch/k28-index-determinant/toolchain/runtime
```

Root `pwsh-5270b43cbb314894`, exit 0, aggregate UTC
`2026-12-12T18:49:11.718768+00:00`–`2026-12-12T18:50:18.929766+00:00`.
Outputs and private receipts are in `.scratch/k28-primitive-left-plane-public-root03`.
It freshly compiles this component, so this is not merely accepting an old
native executable; it accepts cached imported Lean objects, not a cold whole
repository build. The child environment uses native LLVM/clang++ plus the
supplied actual OpenBLAS runtime and four worker threads; no source build
pipeline dependency or binary is committed.

- current Lean export: UTC 18:49:11.718768–18:49:40.282946, exit 0,
  12.07421875 MiB peak;
- independent decode: 18:49:40.282946–18:49:41.794261, exit 0,
  5.39453125 MiB;
- matrix comparison: 18:49:41.795261–18:49:42.992532, exit 0,
  5.39453125 MiB;
- llvm-lib and clang++ source compilation: 18:49:42.993532–18:49:44.178601,
  exit 0, peaks 9.35546875 and 18.32421875 MiB;
- full native selected modular determinant: 18:49:44.178601–18:50:16.102766,
  exit 0, 847.3359375 MiB;
- independent compact expansion and all-column checks: 18:50:16.108269–18:50:18.742515,
  exit 0, 5.40625 MiB;
- independent original-coordinate Smith minors: 18:50:18.749023–18:50:18.929766,
  exit 0, 5.39453125 MiB.

A separate all-finite-place unit certificate from the same pair is required to
interpret the relation vectors as field units; that certificate exists in
`K28ActualClassNumber/ShortUnitCertificate`, not as a consequence of this
kernel/primitivity certificate alone.

## Deterministic interpreter correction and independent root rerun

The earlier driver used `sys.executable` for two native `source_matrix.py`
children. On Windows this can resolve to the unversioned system Python 3.11
when the caller invokes a non-virtual pinned interpreter. The public driver
now passes the repository's Python 3.12 `PYTHON` to both children, records
compiler/interpreter versions and hashes the C++ source, checkers and supplied
OpenBLAS DLL. There are no other certificate semantic changes.

The integrating agent ran the corrected final source, not a prior receipt:

```powershell
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28GlobalIndex/PrimitiveLeftRelations/replay.py --output .scratch/k28-primitive-left-plane-public-root04 --runtime .scratch/k28-index-determinant/toolchain/runtime
```

Job `pwsh-8394a4a5df7c48b4`: RC=0, aggregate UTC
`2026-12-12T19:11:38.148355+00:00`–`19:16:28.124337+00:00`.
Current native Python 3.12.14; clang++ 23.1.7, LLVM revision
`6532c21545b74e8dbc62183785d397da73e2442e`; OpenBLAS SHA-256
`ca0762b4269640ff1fb786e2e7fa9b774c3969436ab5801dfac350133cad042c`.
Replay source SHA-256
`3a7ddc8dd2e261f026ba7cfe4711eb76299001da8b3c85e2b388d2b2f5abde83`.
The full determinant is again exactly `854188 mod 1000003`.
Largest child peak: 847.8125 MiB (detector); compact expansion/all-column
check peak: 241.59375 MiB. Lean export accepts cached imports (12.01953125 MiB);
all native code was freshly compiled. The same corrected statements and
56517-dimensional left nullity were reproduced. A private intermediate version
printed invalid `native-engine` text before any native command ran; it is not
this receipt and exposed a mistake, not a successful extra verification.

## NOT YET

No complete integer left kernel, Dirichlet-unit basis, regulator, full-unit
saturation/index, actual ordinary class number, numerical Lean global index,
complete odd-primary Lean presentation, or hrows/hpi-only final kernel
connector follows from this component. No Lean source changed and no new
axioms or new public numeric theorem were added. The ordinary class-number
BNF searches remain separate, still unreturned computations, not receipts.
