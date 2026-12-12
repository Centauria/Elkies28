# Primitive pair of actual signed left relations

This bounded component authenticates **two** genuine integer vectors `u,v` in
`ker_Z(FullData.A^T)`, with `149155` coordinates each. Both are expanded by the
reviewed `ShortUnitCertificate/compact-source-pair.hex` and its real row
selection/operation tape. All `92638` signed column sums vanish for each.

`ExactBlockedDet.cpp` independently reconstructs the selected actual square
block and checks all its sparse pivots and row-combination operations, including
row and column labels. It computes the residual determinant modulo the proven
prime `1000003`. The expected nonzero result is `854188`. This proves
`rank_Q(A)=92638`; all intermediate floating BLAS products have a bounded
integer range and an exact modular-residual reduction.

`verify_left_kernel.py` checks the selected-row labels and reverse tape and then
all original matrix entries and both full vectors. Its cumulative gcd computes
three nonzero `2×2` minors, stopping as soon as gcd is one.
`check_smith_minors.py` uses a different parsing order on the expanded original
rows `(0,1,2)` and certifies that two such minors already have gcd one. Hence
the displayed 149155-by-2 matrix has elementary divisors `(1,1)` and its Z span
is saturated **inside its own two-dimensional rational plane**.

## Critical boundary: 56517, not 2

The 149155-by-92638 matrix has full column rank but left rational nullity
`149155-92638 = 56517`, **not 2**. This pair absolutely does not span its full
left kernel. The earlier private label “complete Z left kernel” and its
`149155-92638=2` arithmetic mistake are rejected; its old raw run output is
not a successful complete-left-kernel receipt. The retained conclusion is only
primitivity of these two relations, not a kernel basis, fundamental-unit
lattice, regulator index or class number.

## Replay

From the repository root with the same pinned Lean environment:

```powershell
.venv/Scripts/python.exe -B research/elkies28-rank/checks/K28GlobalIndex/PrimitiveLeftRelations/replay.py --output .scratch/<fresh-directory> --runtime <directory-containing-libopenblas.dll>
```

The one entry is standard Python 3.12. It exports the current Lean signed
matrix, compares the independent literal decoder, freshly compiles this
component's native source with clang++/llvm-lib, verifies the exact nonzero
selected modular minor, and independently checks both vectors and the
original-coordinate minors. `--native-exe` exists only for an explicit,
documented native cache continuation. Four OpenBLAS threads are used through a
subprocess environment, not by modifying the caller's environment. No shell
launcher, genBNF, GRH, LLL, floating regulator or sixteen-Dixon-family input
appears in this certificate. No new Lean declaration is claimed.
