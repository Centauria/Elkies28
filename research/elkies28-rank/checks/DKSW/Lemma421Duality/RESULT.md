# DKSW Lemma 4.21: Ext and torsion-dual identification

## Outcome

This component completes the **abstract homological duality** left open by
R45.  It is not a proof of `ERHLiteratureInputs.DKSWDyadicUnits`, ERH, or an
Elkies/rank statement, and it does not claim an actual CM Selmer
instantiation.  All declarations are for abelian groups in universe zero,
which includes the arithmetic applications at issue.

For an injective integer-linear map `k : Q → B`, put
`N = B ⧸ LinearMap.range k`.  With `B` free over `ℤ`,
`transposeCokerExtEquiv` proves the linear equivalence

```
transposeCoker k ≃ₗ[ℤ] CategoryTheory.Abelian.Ext (ModuleCat.of ℤ N)
  (ModuleCat.of ℤ ℤ) 1.
```

This is Mathlib's derived-category `Ext`, not a newly defined quotient with
the same name.  The map is the connecting map of the literal presentation
`0 → Q → B → N → 0`.  Its kernel is exactly `LinearMap.range k.dualMap`, and
projectivity of `B` gives surjectivity.

For any torsion abelian group `N`, with no finiteness or bounded-exponent
assumption, `torsionExtCharacterModuleAddEquiv` proves

```
Ext¹(N,ℤ) ≃+ CharacterModule N.
```

Here `CharacterModule N` is `N →+ AddCircle (1 : ℚ)`, the algebraic
`ℚ/ℤ`-valued character group.  The proof uses the covariant connecting
sequence of `0 → ℤ → ℚ → ℚ/ℤ → 0`: torsion gives `Hom(N,ℚ)=0`, and
injectivity of `ℚ` gives surjectivity.

For a finitely generated abelian group `N`, the contravariant sequence of
`0 → N_tors → N → N/N_tors → 0` identifies `Ext¹(N,ℤ)` with
`Ext¹(N_tors,ℤ)`.  Freeness of the finitely generated torsion-free quotient
gives both directions.  Consequently
`finiteExtTorsionCharacterModuleAddEquiv` identifies `Ext¹(N,ℤ)` with
`CharacterModule (Submodule.torsion ℤ N)`.

## Literally expanded R45 conclusion

If, in addition, the cokernel `N` is finitely generated as a `ℤ`-module,
`transposeCokerTorsionCharacterModuleAddEquiv` proves

```
transposeCoker k ≃+ CharacterModule (Submodule.torsion ℤ N).
```

The companion `transposeCokerAddTorsionCharacterModuleAddEquiv` uses the
ordinary additive torsion subgroup `AddCommGroup.torsion N`, transported by a
direct additive precomposition equivalence.  Finally,
`shortExact_torsionDualSelmerMap_transposeProjection` transports the original
R45 sequence along this identification.  Under the original freeness,
exactness, injectivity and surjectivity hypotheses, plus injectivity of `k`,
freeness of `B`, and finite generation of `N`, its left term is literally
`CharacterModule (AddCommGroup.torsion N)`.  Middle exactness, left
injectivity and right surjectivity are all retained.

This closes the abstract `Ext¹(N,ℤ)` / `N_tors^∨` gap described in R45.  It
does **not** identify `D.selmer` with a CM arithmetic presentation, produce a
covariant or full-dual Fitting member, prove `hfit`, `hδ`, `h₂`, `haw`, or
construct a selected-prime unit.  Those remain separate arithmetic inputs.

## Sources and proof organization

* `work/Lemma421Transpose.lean`: byte-identical accepted R45 dependency,
  rebuilt here rather than imported from a coordinator `.olean`.
* `work/Lemma421Ext.lean`: presentation connecting map and actual Ext
  equivalence.
* `work/Lemma421TorsionDual.lean`: exact rational-circle sequence and the
  torsion connecting isomorphism.
* `work/Lemma421MixedTorsion.lean`: restriction to the torsion submodule when
  the quotient is free, and the finitely generated specialization.
* `work/Lemma421FullDuality.lean`: direct transpose-cokernel/torsion dual
  equivalences.
* `work/Lemma421Sequence.lean`: the transported abstract Lemma 4.21 sequence.
* `work/InspectLemma421Duality.lean`: expanded principal signatures and 18
  new axiom reports.

Integer-module instances on quotients and submodule subtypes are made
explicit where `ModuleCat` needs them.  No unproved equivalence between
module copies is used.

## Replay and trust boundary

Run `bash replay.sh` from this directory.  It verifies Lean 4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, and DedekindZeta
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, derives `LEAN_PATH` from
`.scratch/dk-sw-layer-36/source`, applies `-R` to both that source root and
`work`, and compiles under the shared `compile.lock`.

The clean replay rebuilds all five implementation modules plus the sequence
and both inspections, with no coordinator build directory on `LEAN_PATH`.
The R45 source hash is `e70168caa00d13954b1db210cadfcf5d9fdfcec80ed7927f4cb66a10f793a4b6`,
identical to the accepted dependency.  Its ten original reports and the 18
new reports, 28 in total, must each contain only `propext`,
`Classical.choice`, and `Quot.sound`.  The sources contain no `sorry`,
`admit`, custom `axiom`, `native_decide`, `opaque`, or `unsafe` declaration.

The successful receipt is

```
M1_LEMMA421_TORSION_DUAL_REPLAY_OK: literal transpose cokernel Ext/torsion dual and exact sequence; 28 standard-axiom reports.
```

`build/replay.log` is the complete successful replay log;
`build/Sources.sha256` records the reviewed sources, this report, and the
replay script.  Development failures are not evidence; only the final clean
replay is used for the verification claim.
