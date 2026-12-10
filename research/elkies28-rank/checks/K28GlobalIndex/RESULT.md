# K28: exact external rank, dyadic presentation, and index bound

**Partial.** On the literal signed `FullData.A`, the independently replayed
integer computations prove full rational column rank 92,638, finite index of
`fullMatrixRelations` in `OrdinaryCoordinates`, and two-primary subgroup
`(ℤ/2ℤ)^20` of their quotient. They bound the odd part of the index strictly
below `2^63145`. These are external exact-arithmetic results with the
mathematical deduction below; they are not a kernel replay of the entire
arithmetic in Lean.

## Input and replay

`ExportSigned.lean` exports `K28SignedSparse.entries`. The audited theorem
`Elkies28.K28SignedSparse.mem_entries_iff` identifies each emitted signed
nonzero term with an entry of `FullData.A`. The separate Python exporter
parses the actual Lean payload and projection. The two streams agree in all
149,155 rows, including all 2,848,019 signed nonzero terms in 92,638 retained
columns. The historical CSR is a third, optional cross-check, not a source
of truth. Base commit: `de48962e4b8bc27e00208b98b5d31e635f6d30c3`.

From a Linux checkout with the pinned Lean and Mathlib dependencies, GNU
`time`, Python 3, a C++17 compiler, and M4RI development files:

```sh
bash research/elkies28-rank/checks/K28GlobalIndex/replay.sh /path/to/new-output
```

The output directory must be new. The script records commands, exit codes,
UTC, peak RSS and input/source hashes there. For a separately built Lean
export (e.g. when Lean is on Windows and arithmetic runs in WSL), use
`K28_LEAN_EXPORT` to supply its path:

```sh
lake build K28SignedSparse
lake env lean --run research/elkies28-rank/checks/K28GlobalIndex/ExportSigned.lean /path/to/new-lean.sparse
K28_LEAN_EXPORT=/path/to/new-lean.sparse bash research/elkies28-rank/checks/K28GlobalIndex/replay.sh /path/to/new-output
```

`K28_M4RI_PREFIX` can point to an unpacked private M4RI `usr` directory.
`K28_ARITHMETIC_ONLY=1` explicitly skips the independent Lean export unless
`K28_LEAN_EXPORT` is set; it does not skip the arithmetic. No historical hash
or cached numeric output is accepted in place of the full comparison.

## What is checked and what follows

1. `gf2_frame.py` and `ProduceModFour.cpp` propose the frame and weights. The
   independent `verify_mod_two.py` checks the sparse ordered unit pivots,
   performs its own bit-polynomial elimination on the residual block, and
   checks all original rows against twenty independent right-kernel vectors.
   The rank is 83,418 + 9,200 = 92,618 modulo 2. The twenty retained selectors
   separate its right kernel.
2. `verify_mod_four.py` checks the entire congruence `WA = 2E (mod 4)` using
   exact integer sums, separately from the producer. The support consists of
   73,924 original rows and 1,426,739 nonzero entries. If a nonzero parity
   kernel vector lifted to a mod-four kernel vector, multiplication by `W`
   would force its twenty selectors to be zero, contradicting separation.
   Once rank is full, the Smith description implies no invariant factor is
   divisible by 4. Exactly twenty invariant factors are even by step 1.
3. Independently, `replay_exact_arithmetic.sh` proposes an inactivation order,
   replays each integer unit pivot on the authenticated input, and regenerates
   the operation tape; seed columns are omitted from pivot search only. With
   a checked parity kernel frame `N`, it takes twenty seed coordinates on
   which `N` has odd determinant. Replacing those columns by `AN` and dividing
   by two is integral and changes the determinant valuation by exactly 20.
   The verifier checks the resulting residual block of the **specified**
   92,638-row minor by exact binary elimination after the restricted row
   additions. It has rank 9,954, so this minor is nonzero and its determinant
   has 2-adic valuation 20. Supplying a different, singular transformed
   minor in the toy test is rejected. No determinant value is produced.
4. A maximal minor generates a sublattice of `fullMatrixRelations`, so the
   actual index divides its absolute determinant. For a bound, exact unit
   pivots on the square minor (not on the full row lattice) leave a
   15,746-by-15,746 core with 11,987,260 nonzeros. The absolute determinant
   is unchanged. A weighted Hadamard norm bound computes `< 2^63165` using
   only exact integers; the exact 2-valuation of the global index is 20 by
   steps 1–3. Hence the index is `2^20` times an unknown odd integer less than
   `2^63145`.
5. A second selected maximal minor replaces row 134931 with row 4. The
   independent `VerifyTernaryMinor.cpp` starts with the signed matrix and the
   selected row IDs. It checks each row addition and the isolation of each
   nonzero pivot column in the active matrix over `F₃`, then runs ordinary exact
   Gaussian elimination on the residual square. The 82,684 sparse and 9,954
   dense pivots yield determinant `1 mod 3`. Thus `3` does not divide the
   global index. The tape supplies coordinates, not trusted rank data; toy
   checks compare determinant signs with scalar elimination and reject invalid
   tapes. This proves nothing about the other odd primes.

## Independent end-to-end receipt

- Windows pinned Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
  Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. `lake build
  K28SignedSparse` accepted the local Lake cache; `lake env lean --run
  .../ExportSigned.lean NEW_FILE` generated the output anew. Together:
  2026-12-10 09:03:23–09:05:43 UTC, exit 0. The export's child RSS was not measured.
- WSL2/Linux `6.6.114.1-microsoft-standard-WSL2`, GCC 15.2.0, Python 3.14.4,
  M4RI 20240729 (`libm4ri.so` SHA-256
  `b79cc9a7ae0c3b255c8722a8134ee1082e50cb78a83471a51c4a816254384497`).
  `K28_LEAN_EXPORT=NEW_FILE K28_M4RI_PREFIX=SDK/usr bash replay.sh NEW_DIR`:
  2026-12-10 09:05:55–09:08:02 UTC (including initial Git status scan), exit 0;
  fresh C++ compilation, no arithmetic-cache acceptance. The full mod-two and
  mod-four verifiers took 2.37 s / 218,772 KiB and 1.25 s / 30,464 KiB;
  the independent minor replay took 44.09 s / 534,280 KiB.
- SHA-256:
  - identical Lean and Python export: `64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45`
  - `frame`: `d7b269695181fca7c8b176d13ca5d6398fffc4ec262721e190a21f13289eab2d`
  - `mod4.cert`: `761d38650484ee079916ed5b6464f55503ff4096c83e291540b3219145608f6c`
  - `minor/minor.ids`: `455f748b8fbc2c0e788ffbbdebfdf0f0d4763a5f0aad02864045baef11fae43f`
  - `minor/minor.core`: `c323e2fa885417edcf03fa28d5e97fd76e6be83f8168daa9754bb7b7ae464910`
  - `FullData/Payload.lean`: `ca0afdb92da271577ec573b8d7c09a1915b90e6d0f1dbfb172ba76b59d6bb1bb`
  - `FullData/Projection.lean`: `789b46c3f74f68db79b28efacb107218a1657bd08b6614a5b310b4d3d13086ad`
  - `FullData/Matrix.lean`: `7e801f85be4658b0efa428f2a24906d6944c7d47fa6afeca2aed4cc7ed21d04e`
  - `verify_mod_two.py`: `cbe58b1596b94f9313b4f0dceca51950c9c013cf0ec1b186339aab5214a7aacd`
  - `verify_mod_four.py`: `95a7ca091d302f6c93add8f0e74ed5046653df36cdc12cbc4a6643d04a6a39a2`
  - `replay_exact_arithmetic.sh`: `108bc3a792dd6d0fe239eb6b3614f2eb95ecf65a377770ce68906cce0512566d`

- Fresh independent ternary replay: `K28_NATIVE=1 K28_M4RI_PREFIX=SDK/usr
  /usr/bin/time -v bash replay_exact_arithmetic.sh SOURCE FRAME NEW_DIR`, same
  WSL2/GCC/Python/M4RI as above. UTC 2026-12-10 09:17:14–09:18:20,
  exit 0; dyadic, bound, and ternary suite took 64.67 s and 534,092 KiB peak RSS.
  The preceding script hash is for the dyadic-only run. This run regenerated
  the ternary row list and tape without archived hints. Key SHA-256:
  - extended `replay_exact_arithmetic.sh`: `f75ab85e1f237a6ffbd11b9eaf1eca16e28be4e407addb4a03c6f82c9cb1e269`
  - `VerifyTernaryMinor.cpp`: `bbd4a2aac92fda9fc429e9bfec057d916116645e5518aaada34fd600a4ff6c3a`
  - `minor3.ids`: `d3de74bc4f7dd5f2b309582ed113edd9f13ee92d05d50c6d123696850e1ca8b8`
  - `minor3.ops`: `22aaf2a8c8a71a33c9ea34eae7ce7a242a935d157980b1975f4e7ba479f6cd7c`

## NOT YET

- Exact `Nat.card (OrdinaryCoordinates ⧸ fullMatrixRelations)` and all odd
  invariant factors. The odd bound is neither an index multiple nor a
  saturation proof. No equality with the actual class group follows.
- End-to-end Lean replay of the full mod-four and parity computations. The
  checked Lean interfaces in `K28ModFourConsequence` accept the congruence and
  separation as explicit inputs; the external replay does not silently supply
  Lean proofs of those inputs.
- The exact ordinary class number and the terminal connector using just
  `hrows` and `hpi`. This result does not supply either of those premises.
