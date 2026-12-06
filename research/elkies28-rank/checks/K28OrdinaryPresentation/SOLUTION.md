# Complete ordinary retained-prime family and class map

## Result and scope

This direction constructs the **actual ordinary prime/class presentation data** for
all retained columns of the K28 factor base. It does not prove mod-square class
generation, all-row class relations, or integral kernel exactness.

The final module `src/K28OrdinaryPresentation.lean` defines, in the genuine
maximal order:

```lean
rawData_rawColumns : rawData.map Column.rawColumn = List.range 92945
rawPrime : Fin 92945 → HeightOneSpectrum (𝓞 K28Cubic.K)
ordinaryPrime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  fun j => rawPrime (FullData.keep j)
ordinaryClass : Fin 92638 → Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  fun j => Additive.ofMul (ordinaryPrime j).classGroupMk
ordinaryPi : (Fin 92638 → ℤ) →ₗ[ℤ] Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  ∑ j, (LinearMap.proj j).smulRight (ordinaryClass j)
```

The theorem `ordinaryPi_apply` proves `ordinaryPi x = ∑ j, x j • ordinaryClass j`.
The retained map is exactly the accepted `FullData.keep`; no new or isomorphic
class group, normalized-factor class group, or datum-only substitute is used.

## Uniform prime construction

`src/K28GlobalPrime.lean` proves that `X-C t` belongs to
`monicFactorsMod` directly from its root, using
`RingOfIntegers.mem_monicFactorsMod_iff` and `Polynomial.dvd_iff_isRoot`.
The resulting Kummer–Dedekind equivalence gives a genuine maximal-order prime,
its `(p, theta-t)` span description, and inertia degree one.

`src/K28RootDatum.lean` additionally proves the exact raw/translated model
change. Every generic datum carries its original zero-based column, rational
prime, raw label, translated root, primality and conductor proofs, and gives an
actual degree-one prime. It also has `primeIdeal_absNorm` and
`primeIdeal_mem` declarations. There are 92,928 such columns.

`src/K28Special.lean` constructs all 17 `j`-labelled columns in raw order:
roots `2,1,0` above 3; auxiliary-generator factors `X+4,X+2,X+3` above 5;
`X+4` above 7; `X+3` above 11; `X+9` above 13; repeated/simple `X+4,X+9`
above 17; simple/repeated `X+4,X+18` above 19; and roots `5956,36551`
above 48,463. The dyadic columns use the shifted-root `(theta+1)` prime followed
by the explicit norm-two `theta` prime. The residue-generator convention for
these labels was checked against the raw GP producer; the displayed Lean objects
are independently constructed in the full ring of integers.

## Independent semantic audit

`src/K28OrdinaryAudit.lean` proves by definitional equality that retained columns
`17,18,19,22,23,24` are exactly the already accepted ordinary classes of
`v32,v0,v9,v22,v42,v58`, respectively. This independently checks the raw-root
convention and the `FullData.keep` composition against previously accepted
semantics. All audit declarations depend only on `propext`, `Classical.choice`,
and `Quot.sound`.

## Compact global certificate and assembly

A direct expanded primality proof at each column produced oversized artifacts.
The final proof instead uses `src/PrattCompact.lean`, whose recursive Lucas
certificate validator has a proof of correctness using
`prime_of_lucasCheck`. Modular exponentiation is ordinary kernel-reducible
`Nat.powMod`; no native evaluation is used. There are 66,017 recursively closed
certificates, including all 61,904 distinct rational primes occurring in
root-labelled columns and all factors required by their Lucas certificates.
The prime theorem for each certificate is shared by all retained roots above
that rational prime.

The original columns are assembled in checked 200-column chunks. Every chunk
proves its own length and `rawData_rawColumns = List.range' start count`.
A shallow tree (`src/combinetree`) concatenates them with at most eight children
per node. Its root proves the global raw-range theorem above.

## Deliberate non-claims

No `F2Duality.twoSpan` statement is proved here. No row of `RelationInteger.csr`
is asserted to be a class relation, and no statement is made about
`LinearMap.ker ordinaryPi`. The mod-two matrix rank certificate, class-number,
integral saturation, and ordinary generation are outside this direction.
