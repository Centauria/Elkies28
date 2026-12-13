# Actual raw-product/global-unit interface — bounded Lean component

`proof/K28RawPrincipalUnit.lean` defines no new numerical unit or class-number
claim. It gives two actual K28 theorems, in namespace
`Elkies28.K28RawPrincipalRelations`:

```text
rawFamily_global_unit_iff (a b) (hab) (e) :
  (∃ v : (𝓞 K28Cubic.K)ˣ, fieldUnitOfAlgebraUnit v = familyElement rawProducts e) ↔
  FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (familyElement rawProducts e) = 1
```

```text
rawFamily_mem_primeUnitCarrier_of_spanSingleton_eq_one (P) (a b) (hab) (e) (hu) :
  familyElement rawProducts e ∈ primeUnitCarrier P
```

Here `rawProducts i := rawUnit (a i) (b i) (hab i)` and the finite support and
integer exponents are explicit inputs, not assumed unit data. It is the
genuine algebraic ring of integers and fractional principal ideal. `hu` is
the assumption of ideal equality; the theorem is not a hidden assertion that
every signed principal relation makes an actual unit, and it does not confuse
`1+height-one units` or an entire unit carrier with the global ring-unit group.

Replay:

```powershell
lake build K28RawPrincipalUnit
```

Root included it, along with `K28CyclicIndex`, `K28OddPrimaryFiniteIndex`,
`K28AnalyticClassNumber`, `K28FundamentalRegulator`, `K28UnitIndexRange`, and
`K28ActualClassIndexBound`, in job `pwsh-0b9a315b9536458c`, return code 0.
Both raw `#print axioms` outputs and `assert_axioms_only` allow exactly
`{propext, Classical.choice, Quot.sound}`. No forbidden data constructors,
ordinary class-number value, ordinary surjection, or SAT/OPIA assertion is
introduced.

The two concrete short raw products' ideal equalities are supplied by the
external exact valuation replay in neighboring `ShortUnitCertificate`. They
are not yet instantiated in Lean by this small interface.
