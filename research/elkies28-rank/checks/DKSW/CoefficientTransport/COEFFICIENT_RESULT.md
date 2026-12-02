# Step 4: the ordinary and signed-minus transpose coefficient dictionaries

## New compiled component

`CoefficientCoinduction.lean` proves a general Frobenius restriction/coinduction theorem and specializes it to an ordinary finite group ring.  For a `UnitFrobeniusBasis O R` and an arbitrary module `M` over the same rings, `UnitFrobeniusBasis.dualCoinductionEquiv` is an actual linear equivalence

\[
(M \to_{\mathbf{Lin}[R]} R) \simeq_{\mathbf{Lin}[O]} (M \to_{\mathbf{Lin}[O]} O).
\]

Restriction is trace after an algebra-linear map.  The inverse is explicit:

\[
\varphi \longmapsto \left(m\mapsto \sum_i \varphi(d_i\cdot m)b_i\right),
\]

where \(b_i\) is the Frobenius basis and \(d_i\) its trace-dual family.  The proofs `restrict_lift` and `lift_restrict` are genuine inverse laws, not a dimension comparison.  No basis, finiteness, or freeness of `M` is assumed.

`dualCoinductionEquiv_naturality` is the transpose compatibility needed downstream: for `f : N →ₗ[R] M`, it gives

\[
\operatorname{dualCoinductionEquiv}(h\circ f)
 = \operatorname{dualCoinductionEquiv}(h)\circ \operatorname{restrictScalars}(f).
\]

Thus the dictionary is not just an abstract Hom-counting statement: it transports the actual precomposition differential on the literal source module.

`groupRingUnitBasis` has `κ := G`, the standard group basis and coefficient-at-one trace.  `groupRingDualCoinductionEquiv` is its specialization, and `groupRingDualCoinductionEquiv_apply` exposes the evaluation formula.

## Actual signed-minus coefficients

`MinusCoinduction.lean` constructs the coefficient data on the source's genuine

```lean
New.BrumerStark.minusGroupRing O G c
```

for arbitrary commutative `O`, with no inversion of two.  The trace is the identity-coset coordinate of the retained explicit basis.  `minus_mk_single_eq_sign_smul_basis` proves that every quotient monomial is a sign times its representative basis vector.  Consequently, off-identity-coset products have trace zero, while the inverse-coset diagonal has square one.

The dual family has a necessary special case: it is `1` at the identity coset, and at every other coset is the inverse-coset basis vector multiplied by its diagonal sign.  The special case is essential because the representative basis vector at the identity coset can itself be `-1`.  `minusGroupRingTrace_dual_mul` proves the full trace-orthogonality table.

`minusGroupRingUnitBasis` packages these data, and `minusGroupRingDualCoinductionEquiv` yields

\[
(M\to_{\mathbf{Lin}[R^-]}R^-)\simeq_{\mathbf{Lin}[O]}(M\to_{\mathbf{Lin}[O]}O),
\qquad R^-=\operatorname{minusGroupRing}(O,G,c).
\]

`minusGroupRingDualCoinductionEquiv_apply` exposes the identity-coset trace evaluation.  The same general `dualCoinductionEquiv_naturality` applies on these coefficients.

## Hypotheses and upstream objects

The ordinary case assumes `[CommRing O]`, `[CommGroup G]`, `[Fintype G]`, `[DecidableEq G]`, and the ordinary module/tower instances.  The minus case additionally assumes `c*c = 1` and `c ≠ 1`.  There are no odd-prime, two-inversion, `ConeArithmetic`, Fitting, Hall/Hida, `hfit`, `haw`, or analytic hypotheses.  The modules are small types (`Type`), as in the accepted R53 implementation.

The retained objects used, and not claimed as new, are:

* `New.Selmer.FrobeniusBasis` and `New.Selmer.groupRingFrobeniusBasis` from the accepted `FittingIdealDual`/`FittingIdealLatticeDual` sources;
* the explicit basis proof from retained `New/Congruences/BrumerStark/PadicNormIndexH5.lean`, extracted without proof changes in `CoefficientBasis.lean` as a build dependency to avoid rebuilding unrelated analytic files;
* the genuine `New.BrumerStark.minusGroupRing` quotient.

The new mathematics consists of the coinduction inverse laws and transpose naturality, and the signed identity-coset trace/dual construction leading to the actual minus dictionary.

## Exact scope boundary

This closes the coefficient-dictionary gap requested after review of the raw Burns component.  It does **not** assert the full DKSW Lemma 4.21 sequence.  Still external to this result are the genuine CM `(B^theta)^-`, `V'`, `Nabla^-` presentation, comparison of its cokernel with the ray-class presentation, and the raw-to-minus Selmer module equivalence needed to invoke the dictionary in eqs. (85)–(87).  No new Fitting inclusion, selected-prime unit, Brumer–Stark theorem, ERH, or rank result is claimed.

The earlier `Lemma421RawSelmer*.lean` files remain a separate raw Burns component.  They are not used as premises for this coefficient dictionary, and the dictionary is not presented as a restatement of those files.

## Replay and audit

Run `bash replay-coefficient.sh`.  It checks Lean 4.36.0 and the frozen Mathlib/DedekindZeta revisions, then rebuilds the basis dependency, the general and group-ring dictionary, the signed-minus dictionary, and the expanded inspector.  The 15 new axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.  `CoefficientSources.sha256` records implementation, documentation, and direct upstream source hashes.  The full Lean log is `build-coefficient/replay.log`, and the driver/audit output is `logs/replay-coefficient-driver.log`.
