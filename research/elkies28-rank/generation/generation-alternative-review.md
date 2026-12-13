# Generation alternative review: no new arithmetic input found

Date: 2026-12-13. Scope: read-only audit of `local/k28-localized-mod2` in
`D:\Spaces\Lean\Elkies28-line1`, with a separate read-only check of
`D:\Spaces\Lean\Elkies28` (route A). No proof file, lakefile, cache, credential,
route-A file, or other agent's directory was changed.

## Verdict

**I found no genuinely available additional arithmetic theorem that proves either**

```lean
Function.Surjective
  (Elkies28.K28OrdinarySemanticCompat.ordinaryPiModTwo
    Elkies28.K28OrdinaryPresentation.ordinaryPrime)
```

**or** `LinearMap.ker characterEvaluation = ⊥`, and no proved bound on the
localized defect beyond the restatements already in the repository.

In particular, the actual 22-term two-torsion construction does **not** imply
retained mod-square generation. The inverse ray-class dictionary, modulus `⊤`,
finite unramifiedness, total reality, and Frobenius splitting describe precisely
the quadratic obstruction to generation; they do not contradict its existence.
Likewise, the local parity computations control a presentation or the retained
image once generation is supplied, but do not generate the actual class group.

Accordingly there is no compiled new proof to report, and I did not create a
probe that would only restate these open assumptions.

## 1. What the actual ordinary interface proves

`proof/K28OrdinarySemanticCompat.lean:26-78` defines the genuine class group,
integral free-class map and direct map to the mod-square quotient. The important
semantics are:

* `surjective_ordinaryPiModTwo_iff_twoSpan` at `:82-124` identifies the target
  with
  `F2Duality.twoSpan OrdinaryClassGroup (Set.range (ordinaryClass prime)) = ⊤`.
* `ordinaryPiModTwo_rawRow` at `:128-147` reduces an actual integral relation.
  It gives no converse that would turn a binary kernel calculation into an
  integral class relation.
* `produced_finrank_range_le_twenty_of_raw_relations` (the instantiation checked
  at `:252-330`) proves `dim range(ordinaryPiModTwo ordinaryPrime) ≤ 20` from
  the actual row relations. This is an **upper bound on the retained image**, not
  surjectivity onto an ambient 20-dimensional space.

`proof/K28OddPrimaryFiniteIndex.lean:69-82` confirms the logical order:
`ordinary_twoRank_eq_twenty_of_lower_bound` requires both `hgen` and the genuine
lower rank. At `:86-103`,
`surjective_ordinaryPiModTwo_of_surjective_ordinaryPi` proves that **integral**
retained generation would suffice, but `hpi` is not supplied. The class-number
trichotomy/dichotomy later in the same file still takes generation and the
analytic estimate as premises. Similarly,
`ordinary_class_card_dvd_presented_card` at `:154-170` explicitly needs `hpi`.

No unconditional zero-defect theorem for the literal localized evaluation map
was found. `proof/K28LocalizedMod2Bound.lean:61-180` gives zero defect from a
span/generation input, and the estimate
`dim V0 ≤ 20 + dim ker characterEvaluation`; this estimates the unknown in terms
of itself, rather than bounding the defect.

## 2. Why the actual torsion family is insufficient

The strongest actual construction checked is
`K28ActualTwoTorsionShort.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber`
at `proof/K28ActualTwoTorsionShort.lean:2125-2132`. Its dependencies are real:

* `shortIdeal` at `:2070-2074` is an explicit fractional root;
* `shortIdeal_sq` at `:2076-2081` certifies
  `(shortUnit i) = (shortIdeal i)^2`;
* `short_nonsquares` at `:2117-2123` gives the non-square criterion.

The conclusion is only `20 ≤ twoRank C` and `2^20 ∣ classNumber`. The source
itself labels it a lower bound, not an exact class number. Neither the theorem
nor `shortIdeal_sq` says that any `[shortIdeal i]` belongs to
`range ordinaryPi`, much less that 20 independent quotient images lie in the
retained mod-square range. `K28ShortCharacterRank` tests signed square status
at selected residue characters; it is not retained-prime coordinate semantics.
`K28ShortSquareRank` controls the loss among the 22 words (kernel size at most
four), but supplies no retained representation and no completed basis of all
`C[2]`.

There is also a basic group-theoretic obstruction to the proposed shortcut. If
`q : C[2] → C/2C` is the natural map, surjectivity of `q` is not automatic. For
`C = Z/4Z`, both `C[2]` and `C/2C` have one `F2`-dimension, but `q = 0`: the
nonzero two-torsion class is itself twice a four-torsion class. Thus even an
actual exhaustive basis of `C[2]` would require both an elementary 2-primary
part and retained-range inclusion of its quotient images. The square identities
prove order dividing two; they do not exclude hidden four-torsion.

The existing file-by-file audit agrees with the direct bounded searches: the
22 single classes and `22+231` single/pair candidates have no fully factor-cleared
retained root. This is **absence of certificates, not nonmembership**. It also
cannot be promoted to a dimension deduction: pair-only edges can leave
component-constant nonzero cokernel characters.

A torsion-based closure would have to add genuine arithmetic of one of these
forms (none is currently present):

1. explicit retained-prime factorizations of a family whose images generate all
   of `C/2C`; or
2. retained factorizations plus both exhaustion of `C[2]` and exponent-two
   2-primary class group; or
3. retained factorizations giving 20 independent quotient images **and** an
   independent ambient bound `dim(C/2C) ≤ 20`.

Merely proving the exact class number would still need the retained membership
and independence statements; a numerical cardinal does not locate a subspace.

## 3. Ray class, ramification, infinity and splitting add no extra constraint

`proof/K28LocalizedObstruction.lean:47-121` constructs
`ordinaryPullbackFunctional` through the **surjective localization map** and
mod-square reduction. It proves that a nonzero localized character has nonzero
ordinary pullback, kills every actual `smallKPlace`, and satisfies

```lean
Multiplicative.toAdd
  (ordinaryPullbackClassCharacter χ (ordinaryPrime j).classGroupMk)
= characterEvaluation χ j.
```

For nonzero `χ ∈ ker characterEvaluation`, the exact theorem
`exists_ordinary_quadratic_obstructor_of_mem_ker` at `:186-195` returns a
nontrivial quadratic ordinary class character trivial on all small places and
all 92,638 retained primes. This is an obstruction constructor, not a theorem
that the constructor's input is empty.

The backward dictionary then gives additional equivalent descriptions:

* `proof/K28QuadraticBackward.lean` constructs the associated class-field
  character and kills finite-place inertia;
* `proof/K28QuadraticInfinity.lean` proves the ordinary class character kills
  complex conjugation (the principal-idele sign law);
* `proof/K28QuadraticDegree.lean` obtains degree two from nontriviality;
* `proof/K28QuadraticFactorization.lean` proves total reality;
* `proof/K28QuadraticFrobenius.lean` resolves inverse Frobenius back to the
  class character and identifies the ray modulus as `m = ⊤`.

Consequently, at infinity there is no unused positivity constraint: these
ordinary-class-character extensions are already totally real/unramified there.
At finite places there is no hidden ramified-conductor exclusion: the dictionary
already gives modulus `⊤` and trivial inertia. Splitting on the retained family
is exactly the kernel condition to be excluded. Class-field theory guarantees
neither that an arbitrary nontrivial character is nonprincipal on one of these
**particular bounded primes**, nor a norm bound for the first nonsplit prime.

Moreover, the genuine lower two-rank of 20 is compatible with many nontrivial
quadratic ordinary class characters. A blanket assertion that K28 has no
unramified quadratic extension would therefore be the wrong (and contradicted
by the rank data) route. Only characters additionally split on the specified
factor base must be excluded.

The analytic files do not close that distinction.
`K28QuadraticZeroFree.lean` and `K28QuadraticReflectedZeroFree.lean` prove
nonvanishing for `Re(s)>31/32` and `0<Re(s)<1/32`, not `Re(s)>1/2` or GRH.
`BDFTentObstruction.lean` records a negative off-critical tent-transform point
inside the remaining strip. `K28BDFUnconditionalObstruction.lean:164-180`
proves that the literal unconditional Corollary 5.2 criterion fails throughout
`1<T≤2^34`; that is not evidence against generation, but it rules out treating
the unconditional BDF branch as an available proof.

## 4. Parity, class-number, coverage and route-A checks

`proof/ClassCountIndexReduction.lean:890-913` explicitly lists `hclass`,
factor-base generation and all the descent/parity inputs as unproved. The
structure at `:931-951` assumes `r_le_w`, `v_eq`, `v_le_brumer`, and `v_even`;
`rank_eq_twentyeight_of_inputs` at `:953-960` is an interface. In particular,
`h(K28)<2^22` is not available here and must not be used as an actual bound.
Even if supplied, by itself it would not show that a 20-dimensional retained
subspace is all of an ambient 20- or 21-dimensional quotient.

There is one genuine unconditional generation theorem:
`proof/OrdinaryMinkowskiGeneration.lean:38-136` proves generation by all
**degree-one prime classes below the actual `minkowskiCutoff`**, integrally and
modulo squares. `K28CubicCoverage.lean` removes residue degrees two and three at
a fixed cutoff, and `BDFAdapter.lean:21-47` transports a small-prime generating
set under a separate closure-coverage premise. None supplies the missing finite
coverage of that Minkowski set (or the `200440` set) by the literal retained
columns. `K28Column.lean:12-40` only stores each genuine prime and its rational
prime; it is not a coverage certificate. This huge generic cutoff therefore
provides no new route to the open retained target without a new finite ideal
factorization/coverage proof.

The requested filenames `K28ActualClassNumber.lean`,
`K28UnconditionalBDF.lean`, and `K28ErrorAdjunction.lean` are absent in this
checkout. The actual numerical analytic connector is
`K28AnalyticClassNumber.lean`, which proves class-number/residue equivalences,
not the outstanding numeric input.

A read-only route-A search found no separate exact retained generation result:

* `K28ActualArithmetic.lean:11-30` and
  `K28LiteralCardConnector.lean` still take `hpi` explicitly.
* `K28OrdinaryClassTransport.lean:122-205` transports mod-square generation by
  an equivalence; it proves neither side.
* `K28ActualClassDivisibility.lean:57-84` gives only a two-dimensional quotient
  and `4 ∣ classNumber`.
* `K28ActualParity.lean:22-47` proves the exact binary presentation rank/card;
  `K28ActualPresentedCard.lean:20-59` and
  `K28ActualOddPrimary.lean:22-90` still require determinant/cardinal premises
  for the integral presentation. These concern `Presented`, not the actual class
  group without `hpi`.
* `K28ActualClassNumberStrictBound.lean:17-42` leaves the residue and regulator
  bounds explicit.

Nothing there is a new hidden generation theorem that could merely be imported.

## 5. Exact smallest remaining arithmetic obstruction

Let `C=ClassGroup (𝓞 K28Cubic.K)` and `P={ordinaryPrime j | j}`. For the ordinary
mode-square goal, the remaining arithmetic assertion is precisely:

> every nontrivial quadratic class character of `C` is nontrivial on at least
> one prime class in `P`.

Equivalently, there is **no** nontrivial everywhere-finite-unramified quadratic
extension associated with an ordinary class character which is totally real and
in which every prime of `P` splits completely. (Total reality and everywhere
finite unramifiedness are automatic outputs of the existing dictionary, not
additional hypotheses to be assumed.)

For the stronger localized assertion `ker characterEvaluation = ⊥`, one must
exclude exactly those nonzero quadratic characters which **also** descend to the
small localized class group. In the actual ordinary transport dictionary, this
is a nontrivial quadratic `κ` with

```text
κ(v.classGroupMk) = 1  for every v ∈ smallKPlaces, and
κ((ordinaryPrime j).classGroupMk) = 1  for every j : Fin 92638.
```

`exists_ordinary_quadratic_obstructor_of_mem_ker` records the forward semantic
construction exactly. Killing the localized kernel means proving that this
small-plus-retained splitting situation cannot occur; it is not enough to show
the retained upper bound 20 or the global lower rank 20.

A non-tautological closure therefore needs one of these new certificates:
retained coverage of an actually proved generating prime set; the full torsion
package described above; or a genuine analytic/class-field theorem excluding
this **specific split obstruction character**. A broad appeal to conductor,
ramification, total positivity, the presented parity quotient, or another
conditional class-number trichotomy does not provide that input.

## Compilation status

This is a source-and-mathematics audit, not a proof of the open theorem. No new
Lean declaration is claimed, no Lean build was run, and no mathematical proposal
above is presented as compiled arithmetic. Existing file locations and theorem
signatures were inspected directly in both checkouts.
