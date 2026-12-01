# DKSW away-from-two dual annihilation (direction D)

## Result and precise scope

This package proves the **full-dual Strong Brumer–Stark to original-class
annihilation** step in DKSW, *The Brumer–Stark Conjecture over Z*,
arXiv:2310.16399v1, proof of Theorem 2.4 (retained `dksw.txt`, pp. 8–9).
It does **not** prove the full-dual Fitting membership itself, normalized
\(\delta=\Theta/2^{n-1}\), equation (9), a smooth principal generator, or
`ERHLiteratureInputs.DKSWDyadicUnits`. The published full-dual Fitting premise
remains explicit in each main theorem. No odd-guarded
`StrongBrumerStarkStatement 2` is used; that predicate is vacuous at two.

Run `./replay.sh`. It uses Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and the pinned cache. A successful run prints:

```
M3_AWAY_TWO_OK: 26 standard-axiom declaration reports; six clean rebuilds.
```

All reports contain only `propext`, `Classical.choice`, and `Quot.sound`.
No `sorry`, `admit`, new axiom, `native_decide`, `opaque`, or `unsafe` is used.

## Algebraic content

`AwayTwoDuality.lean` proves the adjoint form of dual annihilator transfer.
For a finite abelian group \(M\), commuting integral endomorphisms \(a,c\) with
\(c^2=1\), and dual endomorphisms satisfying the expected evaluation formulas,
away-from-two annihilation on \(M^\vee/(1+c)M^\vee\) implies the literal tensor
relation on \(M/(1+c)M\). The proof:

1. clears denominators to obtain a uniform \(2^N\) on the image indexed by the
   finite dual;
2. antisymmetrizes \(f\mapsto f-f\circ c\), killing \((1+c)M^\vee\);
3. uses \([c(a n)]=-[a n]\), introducing exactly one additional factor \(2\);
4. applies \(\mathbb Q/\mathbb Z\)-character separation and reverses scalar
   extension.

This does not replace the full dual by a character-localized output and does
not confuse the full-dual quotient with the anti-invariant submodule.

`AwayTwoGroupRing.lean` constructs the genuine contragredient of an integral
\(\mathbb Z[D]\)-module and proves
\((\theta^\#)\cdot f=f\circ\theta\). It also proves the basis-action and
`normRange = normImage` formulas and the literal original-module tensor
annihilation theorem.

## Fitting input and the ordinary \(\mathbb Z\)-tensor output

`AwayTwoFitting.lean` uses the genuine cached source theorem
`New.OddPart.RitterWeiss.Tate.minus_tmul_eq_zero_of_mem_fitt`. Its conclusion
is not the group-ring tensor substituted for the missing ordinary tensor:
the new composition explicitly passes through the source scalar-extension
equivalence and the dual transfer.

For an actual finite integral module \(N\), the input is
\[
\theta^\#\in\operatorname{Fitt}_{R}
  \bigl(R\otimes_{\mathbb Z[D]}N^\vee\bigr),\qquad
R=\mathbb Z[1/2][D]/(1+c).
\]
The outputs are both

\[
1\otimes[\theta n]=0
  \quad\text{in }\mathbb Z[1/2]\otimes_{\mathbb Z}(N/(1+c)N),
\]
and the equivalent witness \(\exists m,\;2^m[\theta n]=0\) on the same
representative. The source fitting theorem's own axiom report is checked too.

## Actual full divisor ray classes

`LayerAwayTwo.lean` specializes to the genuine
\(\operatorname{Cl}^T(H)=\) `divisorsOff H T ⧸ principalDivisors H T`, with
`T = layerPlacesAbove ℓ E b q`, not the \(S_2\)-localized class group.

* `fullRayClassRepresentation` constructs the genuine full ray-class action;
* `fullRayClass_basis_eq_twist` identifies basis scalars with the exact signed
  divisor twists;
* `fullRayClass_smul_eq_sum` expands \(\theta\cdot x\) as that finite twist sum;
* `fullRayClass_normImage_eq_starRange` identifies the correction submodule;
* `one_tmul_fullRayClass_of_dk13` and
  `exists_two_pow_fullRayClass_of_dk13` give the tensor and two-power outputs
  from the actual full contragredient Fitting premise.

Finite-generation and finiteness evidence is explicit. There is no
`DasguptaKakdeLiteral`/`BrumerStarkTheta` analytic closure import, no h9,
normalized coefficient, unit, or unit-conclusion input. The remaining deep
input is precisely the genuine full-dual Strong Brumer–Stark Fitting
membership. These are substantial checked components toward DKSW, not a claim
that the endpoint is proved.
