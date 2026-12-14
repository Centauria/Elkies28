# AB4 actual two-primary split embedding

## Exact statements

New module: `proof/K28AB4TwoPrimarySplit.lean`.

Let `hrows` be only the real row-relation hypothesis

```
hrows : ∀ i : Fin 149155,
  Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0.
```

The module constructs the actual maps

```
twoPrimaryToOrdinary hrows :
  AddCommGroup.primaryComponent Presented 2 →+ OrdinaryClassGroup28

twoPrimaryModTwo hrows :
  AddCommGroup.primaryComponent Presented 2 →+
    OrdinaryClassGroup28 ⧸ (TwoRankQuotient.twoMap OrdinaryClassGroup28).range
```

and proves, without `hpi`, `hgen`, presentation cardinality, class-number
equality, integral kernel exactness, ERH, or any `hiddenDim = 0` assumption:

```
Set.range (twoPrimaryModTwo hrows) =
  Set.range (ordinaryPiModTwo K28OrdinaryPresentation.ordinaryPrime)

Nat.card (Set.range (twoPrimaryModTwo hrows)) = 2 ^ 20

Function.Injective (twoPrimaryModTwo hrows)
Function.Injective (twoPrimaryToOrdinary hrows)
Function.Injective (K28AB2TwoPrimary.ordinaryTwoPrimaryMap hrows)

∃ r : OrdinaryClassGroup28 →+
    AddCommGroup.primaryComponent Presented 2,
  ∀ x, r (twoPrimaryToOrdinary hrows x) = x
```

The chosen actual retraction is `twoPrimaryRetraction hrows`, with
`twoPrimaryRetraction_leftInverse`.  The actual split decompositions are

```
twoPrimarySplit hrows :
  OrdinaryClassGroup28 ≃+
    AddCommGroup.primaryComponent Presented 2 ×
      (twoPrimaryRetraction hrows).ker

ordinaryTwoPrimarySplit hrows :
  OrdinaryClassGroup28 ≃+
    (Fin 20 → ZMod 2) × (twoPrimaryRetraction hrows).ker
```

The second factor is the actual kernel of the actual retraction.  Nothing is
claimed about that kernel being trivial, odd order, or free of additional
two-primary structure.

## Proof mechanism

1. Let `d = ordCompl[2] (Nat.card Presented)`.  `d` is odd, and multiplication
   by `d` sends every class in `Presented` into its 2-primary component.
2. Since the target quotient is annihilated by 2, multiplication by the odd
   integer `d` acts trivially on it.  Hence every value of the presented map
   modulo 2 agrees with a value on the primary component.
3. Point 2 gives
   `Set.range (twoPrimaryModTwo hrows) =
   Set.range (ordinaryPiModTwo ordinaryPrime)`, and AB1 gives cardinality
   `2^20` for the latter range (AB3 gives the same range dimension).
4. `literal_twoPrimary_card` gives cardinality `2^20` for the domain
   `primaryComponent Presented 2`; a homomorphism whose image and domain have
   the same finite cardinality is injective.
5. Injectivity of `twoPrimaryModTwo` gives injectivity of
   `twoPrimaryToOrdinary`; the latter is identification with the actual
   `ordinaryTwoPrimaryMap`.
6. Injectivity of the actual map from the 2-primary vector space yields an
   `F₂`-linear left inverse, transported to an additive retraction
   `r : OrdinaryClassGroup28 →+ primaryComponent Presented 2`.
7. The standard product decomposition by `r` and the actual kernel of `r`
   gives `twoPrimarySplit`; transport the source through
   `literal_twoPrimary_equiv` for `ordinaryTwoPrimarySplit`.

## Verification

Fresh source elaboration into `.scratch/k28-ab4-build-08` returned 0 with peak
Job memory 15,386,570,752 bytes and elapsed 66.742 s.  All 16 declarations'
`#print axioms` and `assert_axioms_only` checks in that run showed only
`[propext, Classical.choice, Quot.sound]`.

An independent `Audit.lean` imported the freshly produced AB4 olean and printed
`#print sig`, raw `#print axioms`, and ran `assert_axioms_only` for the same 16
declarations.  Audit output is in `.scratch/k28-ab4-audit-01/audit.lean.log`;
it returned 0, peak 14,705,647,616 bytes, 18.503 s.  Every declaration depends
only on `[propext, Classical.choice, Quot.sound]`; all checks passed.

Lean was run through
`research/elkies28-rank/checks/K28ActualClassNumber/AB2TwoPrimary/RunLimited.py`
with a 24 GiB Job Object hard cap, 20 percent whole-machine CPU cap and
below-normal priority.  Environment: `LEAN_NUM_THREADS=1`, `-j1 -s65536
-M14000`.

### Cache boundary

`proof/K28AB4TwoPrimarySplit.lean` was elaborated freshly from source.  Its
imports `K28AB1Final`, `K28AB2TwoPrimary`, `K28AB3ModTwoExact`,
`K28ActualModFourMath`, `K28OrdinarySemanticCompat`, `K28Audit.AxiomCheck` and
their transitive dependencies were loaded from existing local oleans.  The
AB4 build used `.scratch/k28-ab2-public-replay-01/build` (AB2),
`.scratch/k28-ab3-build-05` (AB3), and the previously validated historical
literal/four-assembly caches:
`.scratch/k28-odd-primary-index/literal-fresh-20261211-021215-611/build` and
`.scratch/k28-odd-primary-index/four-assembly-20261211-014326-441/split`, plus
`.lake/build/lib/lean`.  This is a fresh component replay, not a cold build of
the full matrix or of the upstream aggregate proof.  The independent audit
imported the freshly produced AB4 olean, not a previous AB4 build.

## Remaining issues and impact

This closes A2: the actual presented two-primary map is an injective split
embedding and the real ordinary class group has an actual `(Fin 20 → ZMod 2)`
direct factor.  It does not prove that the complementary factor is zero or
odd, does not prove `hrow` itself, and does not determine the full ordinary
class group.  A3 will use `hgen` (mod-two generation only), and A5 will
discharge `hrows` in a terminal consumer importing the full aggregate row
theorem.
