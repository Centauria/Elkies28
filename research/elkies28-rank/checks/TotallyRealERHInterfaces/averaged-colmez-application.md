# Exact averaged-Colmez input/application certificate

Scope: member m3, direction B, scoped ERH audit. This is a source/interface and algebra check, **not** an Elkies class-generation or rank result and not a rebuild of Axiom Math's project.

## 1. Pinned sources

Local git pin verified with `git rev-parse HEAD`:

```
c578e9b1b80b7d649bde82eb8f0ff02d176ae301
```

`L` below means `.scratch/literature/erh-totally-real` at that pin. The upstream toolchain is 4.36.0; this VM reports 4.33.1. I did not build the upstream project or claim a fresh `#print axioms` result.

Primary mathematical source: X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*, Annals 187 (2018), printed pp. 534–535, Theorem 1.1, DOI 10.4007/annals.2018.187.2.4. I downloaded the published Annals PDF and converted its text. Its SHA-256 is `29dfd5f19dec401116f1eaf0305305acf5f2fc68aa3c90d4eb6e5222de50d507`. The 2023 erratum's official abstract states that it weakens Theorem 2.7 in a way sufficient for the main results; it does not replace the displayed Theorem 1.1.

The Axiom report is `.scratch/literature/erh-totally-real.pdf`, SHA-256 `1131b33adcf001ba743169b79ae32094744744916fa2e34c58ea91385fcc6797`. Relevant primary text is §3.1 (Theorem 3.1 and Proposition 3.2), Lemma 4.3/equation (4.3) and its proof, and Appendix A.2.

## 2. Exact published-to-Lean specialization

Let `P : New.Parameters k`, `n = [k : Q]`, `F = P.F = k(sqrt(-delta))`, `d = P.d`, and eta = `P.quadChar`. Yuan–Zhang Theorem 1.1 says

```
(1/2^n) sum_{Phi CM type of F/k} h(Phi)
  = -(1/2) L_f'(0, eta)/L_f(0, eta)
    -(1/4) log(d_{F/k} d_k).
```

Here `L_f` is the finite, uncompleted Hecke L-function. Since
`|Delta_F| = |Delta_k|^2 d_{F/k}`, its discriminant factor is
`d_{F/k} d_k = |Delta_F|/|Delta_k|`.

The actual definition `ERHLiteratureInputs.AveragedColmez` (`L/lean/New/LiteratureInputs/AveragedColmez.lean:32–40`) has exactly this left side over `2^n`, and the right side

```
-(1/2) Re(deriv(entireRayHeckeL k eta) 0 / entireRayHeckeL k eta 0)
 -(1/4) log(|discr F|/|discr k|).
```

It uses no gamma completion and no principal pole factor. The real part is appropriate: eta is the quadratic character of `F/k`, so its logarithmic derivative quotient at zero is real in the source formula; the Lean real part does not discard a complex parameter.

The model side is not a free real function. `ERH.BottomCMModelFamily` (`L/lean/New/Derivatives/Vacuum/YuanZhangFaltingsHeight.lean:232–250`) supplies, for each of all `2^n` types in `P.BottomCMType` (`L/lean/New/Reduction/Zeros/HeckeThetaFold.lean:5170–5176`), an integral abelian scheme of relative dimension n, an action of the maximal order `O_F`, and the Lie characteristic polynomial of that CM type. Its `height` is `New.Arakelov.faltingsHeight` (`YuanZhangFaltingsHeight.lean:275–278`). The period metric is the Yuan–Zhang `(2*pi)^(-g)` convention: see `L/lean/Lib/CM/Colmez/FaltingsHeight.lean:23–30,50–71` and the normalized degree in `L/lean/Lib/General/NumberTheory/HermitianLattices.lean:66–78`. Allowing a different definition field `K Phi` for each member causes no extra premise: the source height is stable under number-field extension and the formal development also has base-change height invariance (`YuanZhangFaltingsHeight.lean:301–310`).

Thus this is a specialization of the published formula to the constructed extension and actual CM models, not an additional unrestricted height assertion. As in the published statement, the assertion for every such model uses that CM Faltings height depends only on the CM type; it does not require all models to be defined over one ring of integers.

## 3. Checked adapter and the apparent marked-height premise

The short adapter is explicit at `AveragedColmez.lean:44–50`:

```
averagedColmez_to_hAvg h P :
  ERH.YuanZhangAveraged P (ERH.bottomCMModelFamily P).height
```

It combines the formula with proved `bottomCMModelFamily_gal_invariant`; `L/lean/New/LiteratureInputs/ExternalAdapters.lean:9–13` instantiates `h` with `External.averagedColmez k`. The receiver itself is at `HeckeThetaFold.lean:5386–5392` and contains exactly `gal_invariant` and `avg_eq`.

One might incorrectly report a missing second Colmez premise because Axiom report §3.1 also invokes Proposition 3.2 (Yuan–Zhang Theorem 2.2/Corollary 2.6) for marked heights, while `external.lean` declares only `averagedColmez`. The **actual final Lean endpoint does not take `YuanZhangMarked`**. The replacement chain is:

1. `ERH.ConjugateDatum.two_mul_stageHeight_add_discrRatio_eq_card_mul_neg_log_bigOmega` (`L/lean/New/Derivatives/Vacuum/ConjugateDatum.lean:1858–1908`) has only `P`, `s`, and `hAvg` as mathematical inputs.
2. `avgOverComplexEmbs_eq_neg_log_bigOmega_of_detHeight` (`ConjugateDatum.lean:1914–1958`) adds only place constancy `h_mu_const` and the determinant-height sum `h_mu_det`, both geometric statements proved downstream, not another literature input.
3. `ConjugateAssembly.eventually_hasOneSidedConjugateDatum_of_jointStageRealization_primitiveAxes` (`L/lean/New/Derivatives/Vacuum/ConjugateAssembly.lean:406–421`) consumes the canonical family's hAvg and primitive axes.
4. `ERH.ConjugateAssembly.eventually_hasOneSidedConjugateDatum_physical` (`L/lean/New/Reduction/PhysicalArithmeticOriginAtlas.lean:3069–3075`) again has exactly `P` and hAvg.

The older `YuanZhangMarked` interface at `HeckeThetaFold.lean:5398–5404` is therefore not a hidden dependency of this endpoint.

## 4. Independent algebra check of the hAvg-only identity

This checks the central identity rather than merely reading its name. Put `n=[k:Q]`, `m=[E_s:F]`, `N=n*m`, `D=|discr k|d`, `C=P.colmezConst`, `R=rootDiscr(E_s)`, and `T=h_tot(vacuumBottomCMType)`. The bottom consequence of hAvg used at `ConjugateDatum.lean:1874–1883` is

```
T = (1/4) log D + (n/2)(-C-log(2*pi)).
```

The definitions give `N = card InfinitePlace(E_s)` (`:1884–1895`), `|discr E_s| = R^(2N)` (`:1896–1900`), and

```
log(bigOmega_s) = C + log(2*pi) - log R
```

(`:1901–1906`). Consequently the left side of `:1858–1866` simplifies as

```
2mT + (1/2)log|discr E_s| - (m/2)log D
 = mn(-C-log(2*pi)) + (1/2)log(R^(2N))
 = N(-C-log(2*pi)+log R)
 = N(-log(bigOmega_s)).
```

This is exactly the asserted right side. If all per-place means equal `mu`, the determinant premise makes their sum `N*mu`; `:1945–1958` hence obtains `N*mu = N*(-log bigOmega_s)` and cancels the positive `N`. No averaged marked-height formula enters this calculation. This certifies the exact algebraic reason the final averaged-Colmez input is sufficient; it is not an assertion that every stage-height/CM-reciprocity proof has been independently rechecked here.

## 5. Exact endpoint and remaining premises (including Elkies boundary)

`L/lean/New/Reduction/EndpointInputs.lean:339–348` states:

```
main_of_thetaModel_cubicalSections k
  (hAvg : forall P, YuanZhangAveraged P (bottomCMModelFamily P).height)
  (hBS  : ERH.IntegralBrumerStarkInput k)
  q chi (1/2 < rho.re) :
  entireRayHeckeL k (normRayClassChar k chi) rho != 0.
```

`L/main.lean:29–40` supplies hAvg through averaged Colmez and hBS through `arithmeticInputs`; `main.lean:42–47` then specializes to the pole-removed trivial-character conclusion. Therefore the complete and exact Colmez-side input is just `External.averagedColmez k`; **no additional `YuanZhangMarked` literature premise remains**.

The remaining premises are outside this certificate and must not be silently discharged:

* `ERH.IntegralBrumerStarkInput k` is supplied by the separate odd and dyadic Brumer–Stark paths, whose declarations still invoke `External.dasguptaKakde` and `External.dkswDyadicUnits` (direction C). Those are independent inputs, not consequences of averaged Colmez.
* The displayed conclusion is only `entireRayHeckeL ... rho != 0` for `Re rho > 1/2`; the trivial-character/Dedekind-zeta identification and reflection into the left half-strip are separate work (direction A).
* Bach/BDF finite ideal-class generation at the chosen numerical threshold and the KSW relation-matrix-to-localized-rank argument are separate work (direction D). Nothing here proves the localized `classTorsionRank2 <= 13` or an algebraic dimension bound from heights.

## 6. Verdict

No fatal mismatch was found in the scoped averaged-Colmez application. The substantive positive result is the exact hAvg-only application certificate above: it eliminates the plausible but false accusation that an unprovided `YuanZhangMarked` axiom is required by the final Lean endpoint. The literature theorem remains an extra declared axiom, but that fact alone is not the finding; its published specialization and the subsequent hAvg-only application have been checked as described. Full kernel verification still requires the pinned Lean 4.36 environment and is not claimed.

Command-level checks performed: the cited file/range existence check printed `cited ranges present: PASS`; the local pin and both PDF hashes are recorded above. No PARI class-group computation, KSW matrix recomputation, Minkowski enumeration, Tate calculation, or large Lean build was run.
