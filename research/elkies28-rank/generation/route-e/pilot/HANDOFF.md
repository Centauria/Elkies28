# Route E3 bridge/pilot handoff

## Verified build

The narrow build completed with exit 0:

```powershell
$env:LEAN_NUM_THREADS=2
lake build RouteE.PrimeIdealRootBridge RouteE.RetainedPrefix `
  RouteE.TreeMembership RouteE.CoveragePilot
```

Full log: `research/elkies28-rank/generation/route-e/pilot/routeE-build.log`.
The final build line is `Build completed successfully (19969 jobs).`  Timings:
PrimeIdealRootBridge 11 s, RetainedPrefix 49 s, CoveragePilot 10 s;
TreeMembership had previously built in 10 s.  No `sorry`, `admit`, or
`native_decide` occurs in the four sources.  Every exported theorem listed below
passes `assert_axioms_only`; only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound` occur (the two retained-table theorems use
only `propext` and `Quot.sound`).

## Stable compiled API

All names are in `Elkies28.RouteE` unless stated otherwise.

```lean
abbrev ordinaryClassOfPrime (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    Additive (ClassGroup (𝓞 K28Cubic.K)) := Additive.ofMul v.classGroupMk

theorem exists_primeOfRoot_of_absNorm_prime
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (p : ℕ) [Fact p.Prime]
    (hexp : ¬ p ∣ RingOfIntegers.exponent theta)
    (habs : v.asIdeal.absNorm = p) :
    ∃ t : ZMod p, ∃ ht : hEval_Raw p t = 0,
      v.asIdeal = (primeOfRoot p t hexp ht).asIdeal

theorem primeOfRoot_eq_datum (d : Datum) (t : ZMod d.rationalPrime)
    (htd : (d.translatedRoot : ZMod d.rationalPrime) = t)
    (ht : hEval_Raw d.rationalPrime t = 0) :
    primeOfRoot d.rationalPrime t d.exponent ht = d.primeIdeal

theorem ordinaryClass_eq_primeOfRoot_of_datum
    (d : Datum) (hc : K28Column.ofDatum d ∈ rawData)
    (i : Fin 92945) (hi : d.rawColumn = i.val)
    (j : Fin 92638) (hj : FullData.keep j = i)
    (t : ZMod d.rationalPrime)
    (htd : (d.translatedRoot : ZMod d.rationalPrime) = t)
    (ht : hEval_Raw d.rationalPrime t = 0) :
    ordinaryClass j = ordinaryClassOfPrime
      (primeOfRoot d.rationalPrime t d.exponent ht)

theorem keepCode_eq_self_of_lt (i : ℕ) (hi : i < 41782) :
    FullData.keepCode i = i

theorem keep_eq_self {i : ℕ} (hi : i < 92638)
    (hself : FullData.keepCode i = i) :
    FullData.keep ⟨i,hi⟩ = ⟨i, by omega⟩

theorem mem_rawData_of_mem_c000 {c : Column}
    (hc : c ∈ Elkies28.K28C000.rawData) : c ∈ rawData
theorem mem_rawData_of_mem_c011 {c : Column}
    (hc : c ∈ Elkies28.K28C011.rawData) : c ∈ rawData
```

Concrete membership proofs: `ofDatum_datum000_mem_rawData`,
`ofDatum_datum002_mem_rawData`, `ofDatum_datum003_mem_rawData`,
`ofDatum_datum004_mem_rawData`, and
`ofDatum_K28R011_datum024_mem_rawData`.  For concrete data, the `hi` and `htd`
arguments are both `by rfl`; the root arithmetic is `by decide`, and the Euler
natural-power certificate is `by decide +kernel`.  Other leaves should expose
the same `mem_rawData_of_mem_cNNN` interface (cert-eng owns generated TreeLift).
Leaf membership uses `List.getElem_mem` at the known local index plus a concrete
append path, never `simp [K28Cxxx.rawData]`.

## Finite-field conventions (important)

* `no_root_of_frobenius` expects **inverse U**, not reduced Frobenius remainder
  `s = X^p mod h`.  It checks `mul3 p A C U (subX p (pow3 ...)) = (1,0,0)`.
* At p=23, `s=(6,9,9)` but **U=(11,19,21)**.  The compiled theorem uses U and
  recomputes s internally.  `frobCert` must be unfolded before `decide +kernel`.
* `hEval_Raw p t` is definitionally `hEval p K28Cubic.cubA K28Cubic.cubC t`.
* Existing `root_unique_of_euler` expects the **global cubic discriminant**.
  Generated one-root certificates instead store the quadratic complement's
  discriminant `qdisc=-3*t^2-4*A`.  Use the new compiled
  `root_unique_of_qdisc_euler`; its argument order is
  `(hp2) (hr) (hdisc) (hx)`.
* `euler_of_powMod (d) (h : powMod p d (p/2)=p-1)` converts the cheap natural
  modular-power check to the Euler equality.  These two helpers currently live
  in CoveragePilot; move them to FiniteFieldCoverage (or import a shared module)
  before making all generated coverage depend on them.

## Compiled end-to-end pilot statements

```lean
theorem no_root_twentyThree {r : ZMod 23}
    (hr : hEval_Raw 23 r = 0) : False

theorem ordinaryClass_fifteen_eq_of_absNorm_twentyNine
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (habs : v.asIdeal.absNorm = 29) :
    ordinaryClass (15 : Fin 92638) = ordinaryClassOfPrime v

theorem ordinaryClass_cover_of_absNorm_fortyOne
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (habs : v.asIdeal.absNorm = 41) :
    ordinaryClass (17 : Fin 92638) = ordinaryClassOfPrime v ∨
    ordinaryClass (18 : Fin 92638) = ordinaryClassOfPrime v ∨
    ordinaryClass (19 : Fin 92638) = ordinaryClassOfPrime v

theorem ordinaryClass_2239_eq_of_absNorm_19681
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) (habs : v.asIdeal.absNorm = 19681) :
    ordinaryClass (2239 : Fin 92638) = ordinaryClassOfPrime v
```

The underlying prime statements `eq_primeTwentyNine_of_absNorm`,
`prime_cases_of_absNorm_fortyOne`, and `eq_prime19681_of_absNorm` also compile.
Pilot data: p29 Datum K28R000.datum000 t=9 qdisc=10; p41
K28R000.datum002/003/004 t=32/0/9 at raw=retained 17/18/19; p19681
K28R011.datum024 t=8883 qdisc=2202, powMod exponent 9840, raw=retained 2239.

## Special-prime handoff

The pilot does not restate these existing proofs.  The full special wrapper must
combine raw membership/`K28RawPrimeLookup.rawPrime_of_mem`, the retained-prefix
identity, and the following genuine fibre exhaustions (all 17 special columns
are retained, at raw indices 0–14 and 4899–4900):

| p | retained columns | cardinality | explicit exhaustion |
|---:|---|---|---|
| 2 | 0,1 | `K28PrimeTwo.card_primesOver_two` | `K28ScalarFactorization.Dyadic.primesOver_two_eq_dyadic_pair` |
| 3 | 2,3,4 | `K28PrimeThree.card_primesOver_three` | `K28KummerThree.eq_root_of_liesOver_three` |
| 5 | 5,6,7 | `K28PrimeFive.card_primesOver_five` | `K28SmallRamifiedScout.PrimeFive.primesOverFive_eq_triple`; also `K28ScalarFactorization.SpecialThreeFive.span_five_factorization` |
| 7 | 8 | `K28PrimeSeven.card_primesOver_seven` | `K28SmallResidueTwo.Seven.primesOverSeven_eq_pair` (other factor inertia 2) |
| 11 | 9 | `K28PrimeElevenThirteen.Eleven.card_primesOver` | `K28SmallResidueTwo.Eleven.primesOverEleven_eq_pair` (other inertia 2) |
| 13 | 10 | `K28PrimeElevenThirteen.Thirteen.card_primesOver` | `K28SmallResidueTwo.Thirteen.primesOverThirteen_eq_pair` (other inertia 2) |
| 17 | 11,12 | `IntermediatePrimes.card_primesOver_seventeen` | `SeventeenFibre.primesOver_eq_pair` |
| 19 | 13,14 | `IntermediatePrimes.card_primesOver_nineteen` | `K28SpecialRow19.primesOver_eq_pair` |
| 48463 | 4899,4900 | `K28RepeatedRoots.Big48463.card_primesOver` | `K28Small48463.All48463.primesOver_eq_pair` |

Distinctness is already proved by distinct modular factors (3/5), ramification
2 versus 1 (17/19/48463), inertia 1 versus 2 (7/11/13), and the explicit dyadic
inequality (2).  The remaining wrapper obligation is identifying the displayed
fibre primes with the corresponding `K28Special.columnNNN` terms and then with
raw/retained ordinary classes.

## Remaining integration work (not pilot gaps)

1. cert-eng's generated TreeLift for the remaining leaves and generated
   Cert/Coverage pages; no full 41k generation was started by coverage-audit.
2. Move the two qdisc/powMod helpers out of CoveragePilot into the shared
   finite-field layer, or deliberately import their present module.
3. Special-column-to-named-fibre equalities and ordinary-class wrappers above.
4. Final AllSmallPrimes assembly using cert-eng's compiled
   `RouteE.Coverage.PrimeCompleteness.mem_allPrimes_of_prime_lt`.
5. RetainedPrefix costs about 50 s whenever rebuilt; this is measured and
   acceptable for the pilot, but should remain an isolated cached module.
