# AB6: the integral relation kernel from the presented cardinality

## 1. Mathematical statements

All declarations below are in namespace
`Elkies28.K28AB6IntegralKernel` in `proof/K28AB6IntegralKernel.lean`.
They concern the actual objects `FullData.A`,
`K28OrdinaryPresentation.ordinaryPi`, `K28IntegralKernelObstruction.fullMatrixRelations`,
and `K28ModFourConsequence.Presented`.

The hypotheses are the actual all-row relations

```lean
(hrows : ∀ i, K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
```

together with the presented cardinality hypothesis

```lean
(hcard : Nat.card Presented = 2 ^ 20).
```

No integral surjectivity `hpi`, mod-two generation `hgen`, class-number value,
global index, odd-primary conclusion, or other arithmetic assumption is used.

The module proves:

1. `fullMatrixRelations_eq_ker_of_raw_relations_and_presented_card`:
   ```lean
   fullMatrixRelations =
     LinearMap.ker K28OrdinaryPresentation.ordinaryPi
   ```
2. `exists_odd_nsmul_mem_fullMatrixRelations_of_mem_ker` (without `hcard`):
   ```lean
   ∀ {x : OrdinaryCoordinates},
     x ∈ LinearMap.ker K28OrdinaryPresentation.ordinaryPi →
       ∃ d : ℕ, Odd d ∧ d • x ∈ fullMatrixRelations
   ```

The second theorem says that any potentially missing integral relation becomes
a literal row relation after multiplication by one odd integer. Equivalently,
the obstruction to integral kernel exactness in the presentation quotient is
purely odd-primary; it is not an integral kernel exactness theorem by itself.

## 2. Proof mechanism

* The inclusion `fullMatrixRelations ≤ ker ordinaryPi` is AB2's
  `fullRelations_le_ker_of_raw_relations hrows`.
* For the reverse inclusion, assume `hcard`. By AB3's literal mod-four
  certificate, `Nat.card (primaryComponent Presented 2) = 2^20`
  (`K28ActualModFourMath.literal_twoPrimary_card`). The two-primary component
  is a subgroup of the finite group `Presented` with the same cardinality as
  the ambient group, so `AddSubgroup.eq_top_of_card_eq` gives
  `primaryComponent Presented 2 = ⊤`.
* If `x ∈ ker ordinaryPi`, its quotient class `y = mkQ x` lies in the
  two-primary component. The actual presented map satisfies
  `presentedToOrdinary_mkQ`, so `presentedToOrdinary hrows y = 0`. AB4's
  injectivity theorem `twoPrimaryToOrdinary_injective hrows` now forces
  `y = 0`, hence `x ∈ fullMatrixRelations` by
  `Submodule.Quotient.mk_eq_zero`.
* The optional odd-multiple theorem uses
  `d = ordCompl[2] (Nat.card Presented)`. AB4's `ordCompl_two_odd` gives `Odd d`,
  and `Nat.ordProj_mul_ordCompl_eq_self` with `card_nsmul_eq_zero'` places
  `d • mkQ x` in the presented two-primary component. The same AB4 injectivity
  then proves `d • mkQ x = 0`; rewriting with `Submodule.Quotient.mk_smul`
  gives `d • x ∈ fullMatrixRelations`.
* To avoid expensive definitional unfolding of the massive ordinary
  presentation map, the proofs rewrite the image of zero with the explicit
  lemmas `map_zero` and `twoPrimaryToOrdinary_apply`, rather than demanding a
  definitional equality involving `presentedToOrdinary` at zero.

## 3. Files and verification

New proof module:

* `proof/K28AB6IntegralKernel.lean`

Independent audit:

* `research/elkies28-rank/checks/K28ActualClassNumber/AB6IntegralKernel/Audit.lean`

Fresh elaboration of the new AB6 source, using existing dependency oleans:

```text
.scratch/k28-ab6-build-02/build.log
RETURN_CODE=0
PEAK_JOB_BYTES=14710206464
ELAPSED_SECONDS=20.304
```

Command shape:

```text
python .../RunLimited.py --limit-mib 24576 --cpu-rate 20 \
  --log .scratch/k28-ab6-build-02/build.log -- \
  lean -j1 -s65536 -M14000 --root proof \
    -o .scratch/k28-ab6-build-02/K28AB6IntegralKernel.olean \
    proof/K28AB6IntegralKernel.lean
```

with `LEAN_PATH` containing, in order, the new output directory followed by
`.scratch/k28-ab5-build-03`, `.scratch/k28-ab4-build-08`,
`.scratch/k28-ab3-build-05`, `.scratch/k28-ab2-public-replay-01/build`, the
historical literal and four-assembly caches, and the `lake env` path.

The independent audit was compiled into a fresh directory:

```text
.scratch/k28-ab6-audit-01/audit.log
RETURN_CODE=0
PEAK_JOB_BYTES=14705160192
ELAPSED_SECONDS=19.020
```

It imports `K28AB6IntegralKernel` and `K28Audit.AxiomCheck`, prints both
signatures and the raw `#print axioms` output, and runs `assert_axioms_only`
for both public declarations. Every dependency list printed is exactly

```text
propext, Classical.choice, Quot.sound
```

No `sorry`, `admit`, `sorryAx`, `native_decide`, new axiom, or external oracle
is used.

## 4. Cache boundary and limitations

The AB6 source was elaborated fresh in a new private output directory, while
its dependencies were loaded from pre-existing oleans (AB2--AB5 and the
historical literal/four-assembly caches and `.lake`). This is therefore not a
cold build. The independent audit imports the newly produced AB6 olean but
also reuses the pre-built dependency tree.

The main theorem is conditional on both `hrows` and
`Nat.card Presented = 2^20`. It does not prove either premise, nor global
index, odd-primary triviality, integral surjectivity, or the class number. The
optional theorem does not claim that the odd multiple `d` is `1`; it proves
only that the obstruction to exactness has odd-primary nature.

## 5. Impact

AB6 decouples integral kernel exactness from the real class-number and integral
generation problems. Once the presented cardinality is known to be `2^20`, the
single AB4 injectivity theorem completes exactness of the literal integer row
lattice. Without that cardinality, the remaining kernel obstruction is
controlled by an explicit odd multiplier. This supplies the A4 deliverable and
prepares the unconditional terminal consumer after the all-row aggregate
theorem is integrated.
