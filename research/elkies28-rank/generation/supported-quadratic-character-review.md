# Supported quadratic characters: mathematical/source review

## Verdict

The **finite even-valuation/Kummer route is mathematically valid**, but the proposed implication

> even valuations away from a fixed finite `S`  ⇒  a square-class representative in `O_Sˣ`

is **false without a principal-half-ideal condition**. The square root of the ideal may carry non-trivial class. Consequently the existing 26 bad primes give only a **conditional** 26-dimensional S-unit bound, and not an ordinary rank upper 20, 23, or even 26. I found no actual ordinary `≤20`, `≤23`, or `≤26` theorem using this route.

The correct ambient bound has an additional `Cl(O_S)[2]` term. This already appears in the Selmer exact-sequence code: `SelmerUnitClass.natCard_selmer_le_units_mul_classTorsion` (`proof/SelmerUnitClass.lean:87-132`) and `SelmerUnitClass.finrank_selmer_le_numberField` (`proof/SelmerUnitClass.lean:313-331`). It is not yet connected to arbitrary ordinary quadratic class characters.

## 1. What the ordinary class-field code proves

For a quadratic character `κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ`:

* `K28Backward.galoisQZOfClassCharacter` is a Galois character (`proof/K28QuadraticBackward.lean:64-180`). Its inertia inclusion `galoisQZOfClassCharacter_inertia` proves unramifiedness at **every** finite place, and `K28Backward.galoisQZOfClassCharacter_complexConj` kills all prescribed real complex conjugations (`proof/K28QuadraticInfinity.lean:10-96`). This includes one real sign.
* `K28Backward.classQuadraticH` is the fixed field, and `finrank_classQuadraticH` proves degree two for nontrivial quadratic `κ` (`proof/K28QuadraticDegree.lean:57-92`). `classQuadraticU_isMulCommutative` is proved at `proof/K28QuadraticDegree.lean:94-102`.
* Frobenius recovers the original class character: `K28Backward.artinHeckeChar_prime_eq_classCharacter` (`proof/K28QuadraticFrobenius.lean:32-43`). Quadraticity removes the geometric inverse convention.

The forward direction exists: `New.quadQZChar` is defined at `proof/Lib/ClassField/Global/QuadraticHeckeFamily.lean:259-261`; `New.inertiaGroup_le_ker_quadQZChar` is at `:919-999`. Likewise `K28ActualKummerCharacter.ordinaryCharacter` (`proof/K28ActualKummerCharacter.lean:40-48`) constructs a class character from a **supplied** `a`, total positivity, even valuations outside `smallKPlaces`, and local-square hypotheses on that set. `proof/K28LocalizedObstruction.lean:15-21` explicitly says that it does not assert radicand existence.

**Current research progress, not a production dimension theorem:** lead independently validated radical extraction in `Elkies28.QuadraticRepresentation.exists_kummer_radical_of_nontrivial` (`proof/K28QuadraticFixedField.lean`). It produces `α : classQuadraticH κ`, `a : K`, an embedding of `a` as `α^(finrank K (classQuadraticH κ))` (with dimension proved to be two), and `K⟮α⟯ = ⊤`. The cleaned lead probe also passed the standard-three-axiom assertion. This substantially reduces the Kummer-extraction gap, but does not yet strengthen `a` to a unit, identify the ordinary Galois character with `quadQZChar`, or prove parity/support/dimension bounds. An earlier draft described here as proving `galoisQZOfClassCharacter_eq_quadQZChar_of_adjoin_tested` had not compiled and was discarded by the lead; that earlier sentence was not a valid verification receipt. It has now been superseded by the actual production module `proof/K28QuadraticRepresentation.lean`: its `exists_kummer_radical_of_nontrivial` produces `a : Kˣ`, and `galoisQZOfClassCharacter_eq_quadQZChar` identifies the whole ordinary Galois character with the Kummer radical character. The lead's direct current-source replay returned 0 in 15553 ms and the two registered target modules compiled successfully (`Build completed successfully (29587 jobs)`). All public strict axiom assertions contain exactly `propext`, `Classical.choice`, and `Quot.sound`. This remains an algebraic Kummer bridge only, not associated-unit support, a principal half-ideal, ordinary generation, or vanishing localized defect. The generic Kummer library is useful background: `kummerRadicalExtension_finiteKummerRadicalSubgroup_eq` is at `proof/GaloisCohomology/Kummer/Concrete/ExtensionRoundTrip.lean:122-136`, and the restricted transpose equivalence is at `proof/GaloisCohomology/Kummer/Concrete/KummerCorrespondenceFormula.lean:500-516`.

## 2. Correct abstract mathematics (not yet packaged in the Elkies code)

For a nontrivial quadratic `κ`, let `H = classQuadraticH κ`. Standard quadratic Kummer theory gives

```text
H = K(√ρ),     ρ ∈ Kˣ
```

(for trivial `κ`, take `ρ = 1`). The square class of `ρ` is unique. The real conjugacy result makes every such `ρ` totally positive; multiplication by a global square does not change any real sign, so no sign defect can be removed by changing representatives.

At an odd finite place, unramifiedness of `K(√ρ)/K` forces even valuation: an odd valuation makes a ramified quadratic local extension, while the given inertia is trivial. Therefore, if the finite set `S_f` contains every dyadic place, define

```text
K_S(2) = {ρ ∈ Kˣ | v(ρ) is even for every finite v ∉ S_f}.
```

Each quadratic class character gives an element of `K_S(2)/Kˣ²`. The assignment is linear: the radical for a product of quadratic characters represents the compositum and differs from the product of radicals by a square. It is injective: a square radical fixes the corresponding quadratic Galois character. This gives a mathematically valid injection into the even-valuation space, **without retained-prime generation**, provided the preceding Kummer and local-unramified valuation lemmas are formalized.

The crucial correction is the localized ideal class. Extending to `O_S`, write the fractional ideal `(ρ)` as `J²` (even valuations outside `S` permit this after including the dyadic places in `S`). Then `[J] ∈ Cl(O_S)[2]`; `[J]` is principal precisely when the square class can be rescaled to an S-unit. It need not be principal. In formula form, the standard exact sequence is

```text
1 → O_Sˣ/(O_Sˣ)² → K_S(2)/Kˣ² → Cl(O_S)[2] → 1.
```

Unramifiedness further restricts the radical at dyadic places, but dropping the whole ideal-class term is invalid. Ordinary retained-class relations do not prove the required principal-half-ideal condition.

There **is** a finite supported-ideal model, but it does not evade this issue. `New.RayTwoGroup S` is literally `I^S/(P_S+2•I^S)` (`proof/Lib/ClassField/Global/QuadraticHeckeFamily.lean:1430-1439,1505-1562`), is finite (`:1776-1792`), and `QuadraticHeckeFamily` has `muRep : I^S → Kˣ` with global-square multiplicativity, total positivity, and prescribed valuation parity (`:1794-1815`). It retains precisely the correction that a unit-only argument discards. No source was found connecting an arbitrary `galoisQZOfClassCharacter κ` or the new probe radical canonically to that finite supported quotient. Searches for `muRep` injectivity/kernel and `RayTwoGroup` character/Kummer bridges found none. Thus this infrastructure is available for a bridge, not an existing ordinary-class bound.

For a fixed small `S`, a numerical unit-only conclusion therefore requires genuine global class information: principality of the relevant half-ideals, a bound on the localized class part, or sharper local Kummer theory. There is an existential alternative: `New.AdmissibleS` requires that `S` contain the dyadic places, that the S-integers be principal, and that the S-unit sign map be onto; `New.exists_admissibleS` constructs such a finite enlargement of any finite support (`proof/Lib/ClassField/Global/QuadraticHeckeFamily.lean:1244-1261`). Once the Kummer/support bridge is supplied, this can in principle give a finite S-unit dimension for arbitrary quadratic characters without retained-prime generation. Its cardinal is uncontrolled and there is no identification with the 26 bad primes, so it gives no 20/23/26 result.

## 3. Exact unit dimensions and the actual 26-prime set

For a number field with `r1` real and `r2` complex places,

```text
rank O_Sˣ = r1 + r2 - 1 + |S_f|,
dim_F2 O_Sˣ/(O_Sˣ)² = r1 + r2 + |S_f|.
```

This uses all roots of unity in K, not only an assumed `±1` cover. For K28, `r1=3, r2=0` (`proof/TotalRealK28.lean:112-147`), so the dimension is `|S_f|+3`. The general S-unit Kummer implementation agrees: see `card_sUnit_nthPowerQuotient` and the S-unit/radical equivalence (`proof/ClassFieldTheory/KummerTheory/Concrete/SUnitPreparation/SUnitPowerQuotient.lean:524-588`).

For real places, let `s = rank_F2 sign(O_Sˣ/(O_Sˣ)²)`, where signs are encoded in `F2³`. Then exactly

```text
dim_F2 {totally positive S-unit square classes} = |S_f| + 3 - s ≤ |S_f|.
```

The `-1` class is killed by positivity, but `-1` alone establishes only `s ≥ 1`, not `s = 3`; three independent sign vectors are needed for equality. Moreover, reducing the unit part does not remove `Cl(O_S)[2]`. Dyadic and other local unramified conditions can only make bounds sharper.

Let `T` be the literal `FactorPrimesAbove ... (ElkiesDescent.e28Normal.badPrimes ...) e28Factor`. Work there using the existing factor-ring/class transport (`K28ActualKummerCharacter.factorClassGroupEquiv_transport`, `proof/K28ActualKummerCharacter.lean:31-38`); that transport is not itself a radical-support theorem. This is a genuine field-specific candidate: `ncard_primesAbove_eq_26` (`proof/K28RealSignClosure.lean:275-278`) and `dimE28UnitSquare_eq_29` (`:280-283`) are proved. The bad-prime definition includes dyadic places (`proof/LowerBoundLocal.lean:4094-4106`). Nevertheless there is no proof that **all** ordinary character radicals reduce to T-units. Hence `g = dim_F2 Hom(Cl(K)/2Cl(K),F2)` currently has no proved numerical bound of the form `g≤26`. The honest target after the missing Kummer glue is

```text
g ≤ (26 + 3 - s) + dim_F2 Cl(O_T)[2],
```

with `s≤3` (hence the coarser `g≤26+dim_F2 Cl(O_T)[2]`). This is not a published Lean theorem yet; it is the standard mathematical consequence to formalize. There is no meaningful 23 bound from these data.

The norm-restricted dimension files are related but do not close this gap. `dimFactorNormSel_le_unit_add_localized_class` keeps the localized class term (`proof/FactorUnitDimension.lean:233-248`). `dimNormSel_le_sixteen_add_localized_class_of_unit_data` assumes unit dimension 29 and norm-image dimension at least 13 (`proof/NormUnitLocalized.lean:29-42`); the actual specialization is `proof/K28RealSignClosure.lean:285-292`. This concerns the curve norm restriction, not arbitrary ordinary class characters, and retains `classTorsionRank2`.

## 4. The claimed 20-upper is absent

The proved `finrank_range_ordinaryPiModTwo_le_twenty_of_raw_relations` (`proof/K28OrdinarySemanticCompat.lean:248-273`) bounds only the range of retained prime classes modulo squares, as its comment states. `ordinaryToSmall_surjective` (`proof/K28LocalizedMod2Characters.lean:44-69`) is useful transport, but its characters and evaluation relations are localized, not an ambient ordinary 20-upper. `K28ClassTwoTorsionCharacters.lean:81-110` defines hypothetical local residue characters; the file header (`:4-12`) explicitly disclaims construction of field-specific characters/unit covers/class numbers.

No ordinary-character-to-radical-plus-dimension theorem was found. Before the current probe described above, searches for equality/existence relating `galoisQZOfClassCharacter` and `quadQZChar` found only ray-character constructions. The probe reduces that individual-character existence gap but does not construct the required injective square-class map into a fixed supported group. The finite-support code (`proof/ClassFieldTheory/KummerTheory/Concrete/SUnitPreparation/FiniteRadicalSupport.lean:175-296`) chooses/enlarges support for selected radicals; it does not establish the fixed 26-prime bound.

## 5. What local residue data could produce 20

Assume first, as an additional arithmetic theorem, that the desired character space `W` injects into the totally positive T-unit square classes, of dimension at most 26. (The weaker injection into `K_T(2)` is insufficient because of its class term.) One can then use residue constraints; six independent constraints suffice for a bound 20.

Required finite data:

1. A certified basis or a ≤26-dimensional linear coordinate model for the positive T-unit square classes. No concrete K28 fundamental-system/sign certificate is supplied by `K28UnitSquareCover.lean:37-114` or `K28ConcreteUnitSquareCover.lean:128-156`.
2. Explicit retained odd unramified primes `p` outside `T` (dyadic conditions require a different local square-discriminant calculation).
3. For basis unit `u_j`, the bit `M[p,j] = 0 ↔ (u_j mod p) is a square in the residue field`, and an F2-rank certificate for `M`. The retained condition must imply `χ([p])=0` for every `χ∈W`; otherwise the rows do not vanish on `W`. For a radical `ρ`, `K28Backward.artinHeckeChar_prime_eq_classCharacter` plus the Kummer Galois identification and `New.hilbertSymbol_uniformizer_eq_one_iff` (`proof/Lib/ClassField/Global/QuadraticHeckeFamily.lean:1001-1005`) connect this bit to Frobenius.

If these rows have rank at least six and `W⊆ker M`, then `dim W≤20` by linear algebra. This does **not** prove generation. It is also not enough merely to exhibit arbitrary residue rows of rank six: their kernels must contain precisely the sought retained-zero character space once the Kummer/Frobenius identification is made. Unramified-at-dyadic and positivity restrictions could replace some of those six rows, but no such six-dimensional K28 calculation was found. If a sharper general unit dimension `r<26` is proved, the required independent row rank becomes `r-20`.

## Next mathematical objective

Use the new production radical and full-character identification in `proof/K28QuadraticRepresentation.lean` as the starting point for a reusable identification (rather than reproving cyclic Kummer theory). The next exact objectives are odd-place unramified-to-even-valuation, linearity/injectivity of `χ ↦ [ρ]` in `K_T(2)/Kˣ²`, and comparison with either `SelmerUnitClass.finrank_selmer_le_numberField` or the finite `RayTwoGroup` model. This will retain, not silently delete, the global class information.

Then, **before claiming 26**, establish the fixed-T principal-half-ideal statement for the character space in question (or a sharper class-dimensional/local bound); merely invoking an unspecified `AdmissibleS` enlargement is not that statement. The first numerical objective after that should be a six-row, field-specific residue matrix with proven rank and proven containment of the retained-zero character space in its kernel. Until those steps are done, neither a unit-only 26 bound nor a 20 bound is supported.

This was a source-only review: no proofs, Lake files, class computations, or builds were changed or run.

## Later verified algebraic component

The root subsequently implemented and independently rebuilt
`proof/K28QuadraticPositivity.lean`. Its two theorems prove total positivity of
the radicand of a quadratic Kummer character that kills all complex
conjugations, and hence of the radical of every ordinary quadratic
ideal-class character. Both have real source-level traces using only
`propext`, `Classical.choice`, and `Quot.sound`.

This addresses only the Archimedean part of the above challenge. It does not
construct an S-unit or eliminate the correction half-ideal, and it supplies no
upper bound on the ordinary or localized class quotient. The odd-place support
and class-torsion obligations in this review remain open at that stage.

The root subsequently also independently established the local converse in
`proof/K28QuadraticSupport.lean`, using the existing tame-inertia transitivity
theorem. This yields the odd-place even-valuation condition for every ordinary
class-character radical. The early review text above therefore predates that
level: local Archimedean positivity and odd-place parity are now proved, but
the correction ideal's class and any consequent numerical generation bound
remain genuinely unresolved.

## Unrestricted finite-place splitting, subsequently verified

The root also independently checked `proof/K28QuadraticSplitting.lean`.
`K28Backward.isSquare_loc_of_classCharacter_prime_trivial_unrestricted` proves
that ordinary class triviality at any finite prime forces the particular root to
be a square in that finite completion. There is no odd-prime or tameness
condition; the ordinary prime and root hypotheses are explicit, and no local
square is assumed.

The proof kills the complete local Artin symbol using local units and a
uniformizer, deduces complete finite-place splitting, and applies the finite
Kummer/completion equivalence. Direct replay, registered build, and a strict
standard-three-axiom assertion passed. This strengthens the earlier local
characterization but still leaves ordinary generation and its class correction
open. No numerical generation bound is inferred.

## Actual evaluation-kernel roots

`proof/K28LocalizedKummerObstruction.lean` now instantiates these results on the
original K28 field. A nonzero evaluation-kernel character gives a genuine
ordinary quadratic class character and an associated Kummer root, full
Galois/Kummer identity, positivity, odd-place parity, and local squareness at
every genuine small and retained ordinary prime. The explicit
`New.Ω.fieldEmb K28Cubic.K` embedding is used; different field types are not
silently identified.

Its full direct replay and registered build passed with only standard three
axioms. This is a concrete field-specific obstruction with local data, not a
proof that the kernel is bottom. The next mathematical task is recovering the
actual ordinary and small-localized character from this root, including the F2
lifting; global generation remains unsolved.

## Full localized Kummer representative

The follow-up `proof/K28LocalizedKummerFunctional.lean` now proves entire
functional recovery, not just root construction. Given the ordinary
Galois/Kummer match, it identifies `kummerFunctional ... = χ` throughout the
real localized square-class quotient. The quotient and normalized-factor
transport use the proved `ordinaryToSmall` and factor class-group maps, not raw
labels or a generation claim.

Its retained-coordinate theorem converts kernel membership exactly to local
squareness at every retained prime. Every nonzero member of the current
evaluation kernel has a representative by such a nonzero supported Kummer
functional. All nine production declarations have been read by the lead and
independently replayed with standard three axioms only. This closes the intended
CFT/Kummer dictionary for the obstruction; it does not itself supply the global
triviality of the remaining supported Kummer roots.
