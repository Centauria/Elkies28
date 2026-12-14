# AB3 exact mod-two relation kernel

## Exact statements

New module: `proof/K28AB3ModTwoExact.lean`.

For the literal 149,155 signed rows of `FullData.A`, under only

```
hrows : ∀ i : Fin 149155,
  Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0
```

the module proves

```
fullDataModTwoRelations ≤
  LinearMap.ker
    (Elkies28.K28OrdinarySemanticCompat.ordinaryPiModTwo
      Elkies28.K28OrdinaryPresentation.ordinaryPrime)

Module.finrank (ZMod 2)
  (LinearMap.range (ordinaryPiModTwo ordinaryPrime)) = 20

Module.finrank (ZMod 2)
  (LinearMap.ker (ordinaryPiModTwo ordinaryPrime)) = 92618

fullDataModTwoRelations =
  LinearMap.ker (ordinaryPiModTwo ordinaryPrime)

((Fin 92638 → ZMod 2) ⧸ fullDataModTwoRelations) ≃ₗ[ZMod 2]
  LinearMap.range (ordinaryPiModTwo ordinaryPrime)
```

The final equivalence is `modTwoQuotientEquivRange_of_raw_relations`.

No `hpi`, `hgen`, integral kernel exactness, presentation cardinality, class
number, global index, odd-primary statement, GRH/ERH hypothesis, or
`hiddenDim = 0` is used.  In particular the proof does not use the stronger
legacy theorem `fullDataModTwoRelations_eq_ker_of_integral_exact`.

## Proof mechanism

1. Row semantics (`ordinaryPiModTwo_eq_zero_of_mem_integral_ker`) gives
   `fullDataModTwoRelations ≤ ker (ordinaryPiModTwo ordinaryPrime)`.
2. `fullDataModTwoRelations_eq_matrix_rowSpan` and the literal matrix rank
   theorem `Elkies28.FinalProof.rank_ge_92618` give
   `92618 ≤ finrank fullDataModTwoRelations`.
3. AB1
   (`K28AB1Final.ordinary_range_finrank_eq_twenty_of_raw_relations`)
   gives range dimension 20.
4. Rank-nullity gives kernel dimension `92638 - 20 = 92618`.
5. Equal-dimensional inclusion of subspaces is equality.

The source first rewrites the produced ordinary map to the parameterized map
using `produced_ordinaryPi_eq_rankBridgePi`, avoiding definitional unfolding
of the 92,638-term `ordinaryPi` sum.

## Verification

Fresh source elaboration into `.scratch/k28-ab3-build-05` returned 0 with
peak Job memory 15,254,274,048 bytes and elapsed 42.607 s.

An independent `Audit.lean` imported the freshly produced olean and printed
`#print sig`, raw `#print axioms`, and ran `assert_axioms_only` for all six
declarations.  Audit output is in `.scratch/k28-ab3-audit-01/audit.lean.log`;
it returned 0, peak 14,579,507,200 bytes, 26.780 s.  Every declaration depends
only on `[propext, Classical.choice, Quot.sound]`; all `assert_axioms_only`
checks passed.

Lean was run through
`research/elkies28-rank/checks/K28ActualClassNumber/AB2TwoPrimary/RunLimited.py`
with a 24 GiB Job Object hard cap, 20 percent whole-machine CPU cap and
below-normal priority.  Environment: `LEAN_NUM_THREADS=1`, `-j1 -s65536
-M14000`.

Command pattern:

```
python -B research/elkies28-rank/checks/K28ActualClassNumber/AB2TwoPrimary/RunLimited.py \
  --limit-mib 24576 --cpu-rate 20 --log <out>/audit.lean.log -- \
  lean -j1 -s65536 -M14000 research/.../AB3ModTwoExact/Audit.lean
```

with `LEAN_PATH` beginning with the private AB3 output directory.

### Cache boundary

`proof/K28AB3ModTwoExact.lean` was elaborated freshly from source.  Its imports
`K28AB1Final`, `K28OrdinarySemanticCompat`, `K28Audit.AxiomCheck` and their
transitive dependencies were loaded from existing local oleans under
`.lake/build/lib/lean` (and the accepted historical validated caches), not
cold-rebuilt.  This is a fresh component replay, not a cold build of the
149,155-row matrix or of the upstream aggregate proof.

## Remaining issues / impact

This removes the mod-two exactness gap conditional only on the real row
relations `hrows`.  It does not prove `hrows`, integral kernel exactness,
the presentation cardinality, odd-primary triviality, or the full ordinary
class number.  A1's `hrows` is intended to be discharged later by the terminal
aggregate consumer importing the newly merged non-scalar proof together with
the scalar tail.
