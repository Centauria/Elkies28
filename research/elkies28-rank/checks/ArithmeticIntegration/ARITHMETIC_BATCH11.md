# Batch 11 — PrimeError compatibility repair

## Accepted scope

Accepted submissions: `smxev7otx/m1/d1` and `smxev7otx/m2/d2`. Their final
integrated sources and patches are byte-identical. Both directions are accepted,
and the finished run has two bounded solutions.

This is a compatibility result for `proof/New/Reduction/Zeros/PrimeError.lean`,
not proof of full migration, the complete BDF generation criterion, ordinary
generation, or rank 28. The preceding failed private candidate is not adopted.

Original source SHA-256:
`7fbdf18ec3a43db7e997216fea5033e8906e00a75ea41d12dce9a0cc09c61c08`.

Adopted source SHA-256:
`0bc7ca55b9f1f9abc97475cf32ad46e40b616193b5ed272012065af258fc6fad`.

Direction-A patch SHA-256:
`8bcb07357c416512abf6a519a2247f049626e5e8e73f63dff59bd50a7f405a45`.

Integrated patch SHA-256:
`c15f9e0dfb458704e7e74e2732c4ccc6ae08cd95faf257a06f15fcaf54910d3e`.

The A-only, B-only and integrated patch roundtrips succeeded. Independently
applying B to the previously used A-only input also reproduced this exact
integrated source. The later experimental simplification in m2's direction is
not part of the accepted source.

## Actual repair

Only proof bodies change; public statements, hypotheses, quantifiers, imports,
carriers and conclusions are unchanged. No axiom, forbidden proof shortcut,
resource override, GRH/RH assumption or conditional wrapper is introduced.

1. `card_isPrincipalNormChar_eq` supplies local finite-exponent nonvanishing and
   separated-closure roots-of-unity instances, applies
   `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q ℂ` explicitly, and then
   uses the existing `index_cycloSubgroup`.
2. `inertiaDeg_eq_orderOf_of_abelian` unfolds the local `f_p` and applies
   `orderOf_pos` to the actual `QuotientGroup.mk u_p` element.
3. `sum_isPrincipalNormChar_mul_vonMangoldt` supplies the actual quotient
   `CommGroup` instance, so the existing classical `Finite`/`Fintype`
   character-group instances remain coherent across sums and cardinal
   rewrites.

Manually installed hom-type `Fintype` instances were tried and rejected because
they made the orthogonality sum carry a different instance. They do not occur
in the final patch.

## Independent replay and root validation

The copied-source replay ran in background job `jmxewilrx`. It constructed a
complete 92,288-file root-artifact mirror with zero missing entries and complete
package mirrors, then freshly elaborated eight targets. All returned **RC 0**:

| Fresh target | Coordinator time |
|---|---:|
| integrated `PrimeError` | 16.95 s |
| `K28MaximalClosure` | 7.74 s |
| `TotalRealK28` | 4.41 s |
| `K28BDFQuadraticZeroFree` | 8.13 s |
| direct `K28BDFUnconditionalObstruction` | 7.20 s |
| direct `K28BDFPrimePower` | 3.48 s |
| in-module signature/axiom audit | 16.91 s |
| joint consumer audit | 3.00 s |

The initial parser invocation was checked before the last audit was written,
and an interim generic round-trip-substring count was wrong. Those harness
issues were corrected without changing the source or compiled bytes. The
final machine parse checked eight fresh target records and exactly
**4 + 10 + 6 + 6 = 26** axiom reports, covering 16 distinct declarations. Every
report contains only `propext`, `Classical.choice`, and `Quot.sound`.

After byte-identical root adoption, the root Lake project actually returned:

```text
ROOT_TARGETS_RC=0
Build completed successfully (29761 jobs)
ROOT_AUDIT_LEAN_RC=0
ROOT_AUDIT_PARSER_RC=0
ROOT_VALIDATION_RC=0
```

The lock was acquired at **2026-12-08T16:23:44Z**. Root `PrimeError` built in
**16 s**, `K28BDFUnconditionalObstruction` in **3.5 s**, and
`K28BDFPrimePower` in **3.0 s**; unchanged supporting modules include cached
build artifacts. The total requested-target build was 48.98 s, including cache
replay, and the root audit took 2.62 s. All 12 root expanded signatures and
axiom reports passed. These times and job counts do not mean all 29,761 jobs
were fresh compilations.

## Next aggregate failure

A separate complete `K28Arithmetic.Audit` attempt returned **RC 1** in 53.61 s.
`PrimeError` itself is now cleared. The sole underlying failure is an import
collision, followed by Lake's final `build failed` line:

```text
proof/K28Arithmetic.lean:1:0:
import DedekindZetaZeroFree.Algebra.Matrices.DependentBlockDeterminant failed,
environment already contains 'Matrix.det_blockDiagonal'' from LowerBoundLocal
```

`proof/LowerBoundLocal.lean` and the migrated
`DedekindZetaZeroFree.Algebra.Matrices.DependentBlockDeterminant.lean` both
provide this determinant identity, with different defining proofs and implicit
binder order. Neither has been edited as part of this accepted batch. The next
run `smxewx8z8` has two disjoint directions repairing that collision; at this
checkpoint no such candidate is accepted. Consequently this is not a completed
`K28Arithmetic.Audit` result.

The remaining 133,640 non-scalar rows, ordinary generation/saturation, integral
kernel exactness, real class-number comparison, final descent wiring, full
migration and rank 28 remain **NOT YET**. The unrelated scalar log is excluded.
