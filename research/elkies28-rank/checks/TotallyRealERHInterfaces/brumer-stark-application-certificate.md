# Direction C: exact Brumer–Stark input/application certificate

## Scope and verdict

Pinned upstream checkout: `.scratch/literature/erh-totally-real`, commit
`c578e9b1b80b7d649bde82eb8f0ff02d176ae301` (confirmed with `git rev-parse HEAD`).
I compared the actual declarations with the full primary PDFs, not just report summaries.
This is a **source/interface check**, not a local build: upstream pins Lean 4.36.0 while this
VM has 4.33.1.

Result: the two arithmetic inputs have valid literal specializations. I found no omitted
splitting, ramification, smoothing, inverse-character, minus-part, or contragredient-dual
premise in these routes. The exact consequences are:

```
DKSWDyadicUnits E b -> BrumerStarkStatement 2 E b
DasguptaKakdeTheorem13 -> OddRayClassSpecializations k
                         -> ERH.DasguptaKakdeOddInput k
```

and hence, jointly, `ERH.IntegralBrumerStarkInput k`. These are upstream arithmetic inputs only;
they do not by themselves prove the Bach/BDF generation premise or the Elkies localized
`classTorsionRank2 <= 13`.

## Primary texts retained locally

* `.ultramath/smx4g9qm5/m4/sources/dksw-2310.16399v1.pdf`, SHA256
  `e32514db92247fb0a9b4e3fa120161df4ceaf88f5b1339144f26f996662cb6b0`,
  downloaded from `https://arxiv.org/pdf/2310.16399v1`; text extraction
  `.ultramath/smx4g9qm5/m4/sources/dksw.txt`.
  Theorem 1.1 and (3), printed pp. 3–4 (PDF pages 4–5).
* `.ultramath/smx4g9qm5/m4/sources/dk-brumer-stark.pdf`, SHA256
  `c5b1df5da32ea7a30ed49b9ddc71249adb37e318971b0d304584c98d6ef69dcf`,
  authors' 15 February 2022 version from the URL recorded in `external.lean`; extraction
  `.ultramath/smx4g9qm5/m4/sources/dk.txt`. Definitions on printed pp. 3–6 and
  Theorem 1.3/(6), printed p. 6 (PDF page 7).

## 1. DKSW Theorem 1.1 -> `DKSWDyadicUnits`

The external declaration is at `external.lean:60–62`; its predicate is at
`lean/New/LiteratureInputs/DyadicUnitStatement.lean:45–60`.

Set `F=E^+`, `H=layerField 2 E b = E(mu_(2^b))`, `Q` the finite quotient identified with
`Gal(H/F)`, `S=S_infinity union {v | 2}`, and `T={q}`. The source says (pp. 3–4):

> Assume that S contains S_infinity and S_ram ... T contains two primes of different
> residue characteristic, or one prime of residue characteristic larger than n+1.
> Theorem 1.1 ... p notin S union T ... splits completely ... |u|_w=1 for all places w
> not lying above p, including the complex places ... sum_sigma chi(sigma)
> ord_(sigma^-1(P))(u)=L_{S,T}(chi,0) ... u=1 mod q O_H.

Premise-by-premise match:

* `F` totally real and `H/F` finite abelian CM are the maximal-real/cyclotomic layer
  instances. `layerQuotientRestriction_bijective` and `layerQuotientEquiv` are in
  `DyadicWordNonvanishing.lean:347–361`; `isAbelianGalois_layer_over_real` is in
  `RitterWeissLayerGroup.lean:177`, and `isCMField_layerField` in `LayerFieldCM.lean:47`.
* `S` contains all ramified finite primes exactly under `HasUnitSubStar E`:
  `inertiaGroup_fixes_layerField_of_not_dvd_prime`,
  `DyadicSmoothness.lean:563–588`. The premise is retained as the explicit arrow at
  `DyadicUnitStatement.lean:46`; it is not silently assumed for an arbitrary CM `E`.
* The chosen one-prime `T` satisfies the Deligne–Ribet alternative by
  `DyadicUnitStatement.lean:47–48`: `q` is away from 2 and every rational residue
  characteristic `r` of `q` has `r>[F:Q]+1`. A prime ideal has one rational residue
  characteristic, so this is precisely the source's second alternative.
* `p notin S union T` is lines 49 (`2 notin p`, `p != q`). The condition `P.below F=p`
  chooses a prime over `p` (line 50). The trivial stabilizer in line 51 is complete
  splitting in the abelian layer: decomposition group = stabilizer of `P`.
* Away-from-`p` absolute values are line 53 at every finite place, together with line 54
  at every complex embedding. This retains both clauses in the paper, not merely an
  algebraic `p`-unit assertion.
* Equation (3) is lines 55–59. For the additive valuation used here,
  `ord_w(u) = -log(w.valuation(u))`, explaining the minus sign. The layer restriction is
  applied to `g^-1`, exactly the source's `sigma^-1(P)`. `rationalAngleCharacter_spec`
  (`RibetLayerEuler.lean:42–43`) identifies the finite complex character with its Q/Z lift.
* `layerEulerReading` (`RibetLayerEuler.lean:216–219`) is the smoothing factor
  `1-chi(q)Nq`, the product of depletion factors `1-chi(v)`, and the primitive Artin value
  at zero. That is `L_{S,T}(chi,0)` for a nonprincipal character.
* The principal character needs attention because `QZChar.artinHeckeL` uses
  `entireRayHeckeL`, whose principal normalization is multiplication by `s-1`
  (`Lib/Analytic/HeckeHalfPlane.lean:303–324`). At `s=0` this differs by a sign from the
  unregularized value. It causes **no mismatch here**: `DyadicLValueDictionary.lean:57–68`
  proves the trivial-character reading is zero because any `v|2` has factor `1-1=0`, and
  independently proves the same character sum of theta is zero. Thus the possible sign is
  multiplied by zero. This case was checked explicitly rather than inferred from the odd
  DK dictionary.
* Finally, line 60 gives `|u-1|_w<1` at every `w|q`. Since `q` is unramified in `H`
  (it is outside `S`), this is equivalent to `u=1 mod q O_H`.

### Application, not just statement matching

`brumerStarkStatement_of_dkswDyadicUnits`, `DyadicUnitAdapter.lean:26–41`, supplies every
argument of the literal predicate:

* endpoint `eta(p)!=0` proves `p` away from 2 (line 32);
* the closure prime `A` supplies `P` over `p` (line 33);
* the Frobenius in `layerKer` proves trivial stabilizer by
  `layerQuotient_eq_one_of_smul_eq_of_isFrob_layerKer` (lines 34–36);
* `exists_unit_with_original_orbit_coefficients` (lines 37–38) applies the unit theorem,
  then Fourier inversion over all characters. In `DyadicUnitCoefficients.lean:48–68`, the
  smoothing-prime-away fact follows from `q0.2` being a unit; the finite character sums
  identify integer coefficients without inverting 2 or `|Q|`;
* `original_divisor_of_orbit_coefficients` converts the split Galois orbit back to the
  original signed-place filter, including places away from `p` (adapter lines 39–41).

Then `main.lean:22–27` applies this at `P.E s`. The needed `HasUnitSubStar` is not a new
unfulfilled premise: every tower `P.E s` has `HasPrimitiveRoot5040`
(`New/Derivatives/Field/PrimeDecomposition.lean:317–322`), which yields `HasUnitSubStar`
(`Lib/Adelic/Adeles/Basic.lean:473–494`).

## 2. DK Theorem 1.3 -> `DK13LayerStatement`

The external declaration is `external.lean:84–88`; the exact predicate is
`DasguptaKakdeLiteral.lean:153–163`. For odd coefficient prime `ell`, specialize the source
to the same `F,H` with `S=S_infinity union {v|ell}` and `T={D.q}`.

The source definitions (pp. 3–6) use
`chi(Theta_{S,T})=L_{S,T}(chi^-1,0)`, the contragredient action
`sigma(f)(c)=f(sigma^-1 c)`, and
`Cl^T(H)^{vee,-}`. Theorem 1.3/(6) states membership of `Theta^#_{S,T}` in its zeroth
Fitting ideal.

Exact match:

* `dkLayerAdmissible`, `DasguptaKakdeLiteral.lean:135–149`, proves total reality, CM,
  abelian Galois, compatibility of conjugation with embeddings, `D.q` outside `S`, no
  ramification outside `S`, and torsion-freeness of the smoothing units. These are the
  source's standard `S,T` hypotheses. The last two use respectively
  `inertiaGroup_fixes_layerField_of_not_dvd_prime` and
  `smoothUnits_torsionFree_above_prime`; the latter consumes precisely `D.large` and the
  nonvanishing relative symbol at `D.q`.
* `DKRayClass` (`DasguptaKakdeLiteral.lean:30–32`) is divisors supported away from all
  primes over `D.q`, modulo principal divisors of elements congruent to 1 at those primes.
  `DKRayDual` (lines 34–35) is the full `Hom_Z(-,Q/Z)`, including its 2-primary part before
  localization.
* `dkRayDualRepresentation` (lines 72–83) precomposes with the ray-class action of `g^-1`;
  this is the source's contragredient action. There is no accidental covariant replacement.
* With `K=Localization.Away 2`, `R=K[G]/(1+c)` and
  `V=(DKRayDual).asModule`, the module in line 163 is `R tensor_[Z[G]] V`. Since 2 is
  invertible, this is precisely DK's minus part `M^-=(M tensor Z[1/2])/(1+c)`, equivalently
  its `-1` eigenspace. `minusGroupRing` is definitionally the quotient by `c+1`
  (`CharacterGroupRing.lean:46–48`). The statement is not the weaker assertion on covariant
  invariants.
* `DKThetaValues` (`BrumerStarkTheta.lean:42–45`) evaluates `W` at `chi` to
  `layerEulerReading` at `chi^-1` for every odd `chi`. `dkClassWord_values` (lines 56–77)
  proves this for the actual word, and `dkClassWord` (lines 49–52) puts the coefficient on
  inverse Frobenius. `DK13LayerStatement` applies `groupRingInvolution` to that word, so its
  member is exactly `Theta^#`, not unsharpened `Theta`.
* Odd characters suffice to specify the element in the minus ring;
  `dkClassWord_full_depletion` (`BrumerStarkTheta.lean:167–173`) packages the values and
  sharp normalization. Nonprincipal odd characters have no principal-pole normalization
  issue.

### Application to the actual odd endpoint

`dk13_fullRayDualCyclicFitting`, `DasguptaKakdeCyclic.lean:207–229`, base-changes the
Fitting relation and transports it along `layerMinusSpecialization`. Surjectivity of the
full-dual-to-minus-dual map is proved by antisymmetrization: on an anti-invariant character
it is multiplication by 2, a unit at odd `ell` (`twoUnit` and `send_onto`, lines 139–172).
It then uses `fitt_le_of_surjective`. The resulting element is rewritten by
`D.eval_polynomial`.

`oddRayClassSpecializations_of_dasguptaKakde`, `DasguptaKakde.lean:27–35`, performs the
application to every supplied `LayerRibetDatum`; lines 38–42 descend to the actual odd
input. `main.lean:30–32` combines this with the dyadic result.

## 3. Remaining premises (what this certificate does not discharge)

1. To obtain an axiom-free final Lean proof, replace `External.dkswDyadicUnits` by a formal
   proof of the literal `DKSWDyadicUnits` proposition above, including its analytic equality
   and unit conclusions. A citation to Theorem 1.1 is mathematically sufficient for this
   specialized statement, but is not a kernel proof.
2. Likewise replace `External.dasguptaKakde` by a formal proof of `DK13LayerStatement` (or
   the full Theorem 1.3 plus this dictionary). The bounded-primary/cyclic application is an
   additional proved adapter, not a hidden premise of the published theorem.
3. The separate averaged-Colmez input remains outside this direction.
4. Elkies still needs the independently checked one-sided ERH-to-full-Dedekind-GRH transport,
   the exact Bach/BDF generation application at 200440, and the generation-to-localized-13
   matrix argument. Nothing here substitutes for generation or proves `classTorsionRank2
   <= 13`.
5. No claim of a successful local 4.33.1 compile, of standard-axiom-only upstream results,
   or of an unconditional Elkies upper bound is made.
