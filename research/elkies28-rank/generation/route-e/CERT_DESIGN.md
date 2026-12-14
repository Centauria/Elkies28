# Route E3 certificate encoding and kernel-cost design

## Status and scope

These files are **external arithmetic certificates, not Lean proofs**.  The Python
checker independently replays the arithmetic and checks the raw/retained Datum
provenance.  The intended Lean development must re-check the generated data with
kernel reduction (`by decide +kernel` or computable Boolean checkers); no
`native_decide`, new axioms, or external audit assertion is part of the proof.

The cutoff is exclusive: `p < 501264`, and

```text
h(X) = X^3 + A X + C
A = K28Cubic.cubA
C = K28Cubic.cubC.
```

There are 41643 primes below the cutoff.  The ordinary table contains the 41634
primes with `p ∤ c1` and `p ∉ {3,48463}`:

| distinct roots of `h mod p` | ordinary primes | retained root incidences |
|---:|---:|---:|
| 0 | 14011 | 0 |
| 1 | 20678 | 20678 |
| 3 | 6945 | 20835 |
| total | **41634** | **41513** |

The often-quoted split count **6946 includes p=3**.  The additional two-root
case is p=48463.  Thus the ordinary split count is 6945, not 6946.  The seven
prime divisors of `c1` are `2,5,7,11,13,17,19`; the discriminant divisors below
the cutoff are `2,17,19,48463`.

## Files and canonical data layout

| file | bytes | purpose |
|---|---:|---|
| `cert/certificates.jsonl` | 11,873,364 | full ordinary records and Datum provenance |
| `cert/certificates.txt` | 3,470,364 | compact, line-oriented equivalent input for Lean generation |
| `cert/prime_composites.u16le` | 1,002,528 | all-integer prime/composite classification witnesses |
| `cert/pratt_missing.txt` | 69,566 | sorted primes lacking a checked-in Pratt theorem |
| `cert/special_coverage.json` | 6,432 | nine special fibres and seventeen retained columns |
| `cert/summary.json` | 2,655 | counts, constants, and exact chain costs |
| `cert/inputs.sha256` | 66,681 | hashes of all 743 parsed proof inputs |
| `cert/manifest.sha256` | 588 | SHA-256 of every data file except the manifest itself |

One JSON object per ordinary prime has:

```text
p, root_count, case, u=[u0,u1,u2], roots=[...]
case=zero/one/one_frob: s=[s0,s1,s2], chain_steps, squarings, x_multiplications
case=one/one_frob: disc, euler
roots[]: raw_index, retained_index, p, raw_root, t,
         datum_module, datum_number
```

All polynomial coefficient lists are low-degree first and reduced to canonical
residues modulo p.  `s` and `chain_*` on a one-root record are redundant for the
optimized Lean proof; they are retained so the external checker can also verify
the uniform divisibility identity.  The compact text omits that redundant
Frobenius triple for `case=one`.  A root entry
`raw/retained/rawroot/t/module/number` identifies the exact raw leaf target and
checked-in `Datum.root` declaration.  The checker recomputes both
`h(t)=0 mod p` and `t = -c1*raw_root-k mod p`, and checks
`keep[retained]=raw`, `inverse[raw]=retained`.

For every ordinary record let `ts` be the distinct listed translated roots and

```text
R_p = ∏_{t ∈ ts} (X - C t)       (empty product = 1)
S_p = X^p - X mod h.
```

The external generator and checker both verify

```text
h ∣ R_p - U_p*(X^p-X)  in (ZMod p)[X],    natDegree U_p ≤ 2.
```

## Lean root-exhaustion checker

A single generated list can be checked once by a theorem of the shape

```lean
theorem allSmallOrdinaryCertificatesValid :
    ∀ c ∈ generatedOrdinaryCertificates, OrdinaryCertificate.Valid c
```

followed by a root-coverage theorem:

```lean
theorem root_mem_of_small_ordinary_prime
    {p : ℕ} [Fact p.Prime] (hp : p < 501264)
    (hc1 : ¬ p ∣ K28Cubic.c1) (hnot : p ≠ 3 ∧ p ≠ 48463)
    {t : ZMod p} (ht : hEval_Raw p t = 0) :
    t ∈ (lookupOrdinaryCertificate p hp ...).roots
```

The actual Lean statement can use a finite map/index rather than the informal
`lookup` notation above.  `OrdinaryCertificate.Valid` is split into the three
cases below.  Generate pages (recommended 64–128 primes per page) and combine
Boolean `List.all` results, instead of elaborating one monolithic 41634-entry
proof term.

### Three roots: 6945 primes

Check three pairwise-distinct residues, `h(t_i)=0`, and coefficient equality

```text
R_p = (X-t0)(X-t1)(X-t2) = h,    U_p = 0.
```

This proves both root exhaustion and the uniform identity.  No Frobenius or
scalar exponentiation is needed.  Cost per prime: three cubic evaluations, a
constant number of modular coefficient operations, and distinctness checks.

### One root: 20678 primes

For the sole listed root `t0`, synthetic division gives

```text
q = X^2 + t0 X + (t0^2 + A)
h = (X-t0)q
disc(q) = t0^2 - 4(t0^2+A) = -3t0^2 - 4A mod p.
```

Check `h(t0)=0`, the stored `disc`, and Euler's criterion

```text
disc^((p-1)/2) = -1 mod p.
```

Then q has no root and t0 is the unique root of h.  **All 20678 one-root primes
pass; the fallback count is zero.**  p=2 is excluded by `p∣c1`, and p=3 is a
special prime, so there are no even-prime Euler exceptions in this table.

This is the cheapest Lean route: one scalar modular exponentiation (at most 18
bits below the cutoff), not a polynomial Frobenius chain.  The generated `U,S`
uniform identity is externally checked but need not be replayed by the Lean
root-exhaustion proof.  If an Euler witness ever fails, `case=one_frob` retains
`S,U` and uses the zero-root-style chain plus `R=X-t0`; no such record occurs.

### Zero roots: 14011 primes

The stored triple is `s = X^p mod h`; set `S=s-X`.  Check the deterministic
chain and

```text
U*S = 1 mod h.
```

If r were a root of h, evaluation at r would give `S(r)=r^p-r=0`, contradicting
`U(r)S(r)=1`.  This also gives the uniform identity with empty product `R=1`.

Replay left-to-right binary exponentiation starting with `acc=X` (the leading
bit is consumed).  For each remaining bit, square modulo h; if the bit is one,
multiply by X modulo h.  The operation sequence is determined entirely by
`(p,A,C)`, so **no intermediate triples are stored**.  Exact aggregate cost:

```text
235660 polynomial squarings
123757 multiplications by X
359417 chain steps total, maximum 34 per prime
14011 additional U*S product checks
```

A squaring of a quadratic modulo a cubic needs a small fixed convolution and two
monic-cubic reductions; multiplication by X should be implemented as a shift and
one reduction, not a generic polynomial product.  Storing intermediate triples
would add `12*359417 = 4,313,004` bytes even in a packed UInt32 representation,
versus zero deterministic-chain payload, without reducing the operations the
kernel must verify.

## Prime completeness for every integer

`prime_composites.u16le` has exactly 501264 little-endian UInt16 entries indexed
by n.  Entries for n=0,1 and primes are zero.  For every composite n, entry d is
its least prime divisor, so `1<d<n`, `d∣n`, and `d≤sqrt(n)≤707` (hence UInt16 is
sufficient).  The checker independently classifies all 501262 integers in
`[2,501264)`:

```text
41643 primes + 459619 composite witnesses = 501262 integers.
```

The checked-in Pratt modules prove 31593 of these primes.  The sorted remainder
has 10050 entries, beginning with 19697, in `pratt_missing.txt`.  For Lean,
decode the binary table at generation time into paged `List Nat`/packed numeric
definitions; Lean does not read the binary file at kernel-checking time.  Each
composite entry needs only range checks and one `Nat.mod` equality.  Existing
Pratt theorems handle 31593 primes; for the remaining 10050 either generate
small primality proofs (`Nat.minFac`/`decide` per prime) or an equivalent explicit
prime-index list and prove completeness against the composite table.  Page the
all-integer Boolean scan to avoid a single deep `List.all` term.

## Special-prime coverage (all raw=retained indices here)

Every listed retained prime has inertia degree 1 and absNorm p.  The existing
theorems already exhaust the full maximal-order fibre; no cardinality theorem is
missing.  A final E3 wrapper still has to identify the named fibre primes with
the corresponding `K28Special` columns (usually definitional equality or the
Kummer–Dedekind equivalence).

| p | retained raw columns and factor/root | other factor(s) | existing cardinality and exhaustion |
|---:|---|---|---|
| 2 | 0 `column000`, θ+1; 1 `column001`, θ | none | `K28PrimeTwo.card_primesOver_two`; `K28ScalarFactorization.Dyadic.primesOver_two_eq_dyadic_pair` |
| 3 | 2/3/4 = `column002/003/004`, t=2/1/0 | none | `K28PrimeThree.card_primesOver_three`; `K28KummerThree.eq_root_of_liesOver_three` |
| 5 | 5/6/7 = `column005/006/007`, Qadd 4/2/3 | none | `K28PrimeFive.card_primesOver_five`; `K28SmallRamifiedScout.PrimeFive.primesOverFive_eq_triple`; `SpecialThreeFive.span_five_factorization` |
| 7 | 8 = `column008`, Qadd 4 | irreducible quadratic, inertia 2, norm 49 | `K28PrimeSeven.card_primesOver_seven`; `K28SmallResidueTwo.Seven.primesOverSeven_eq_pair` |
| 11 | 9 = `column009`, Qadd 3 | irreducible quadratic, inertia 2, norm 121 | `K28PrimeElevenThirteen.Eleven.card_primesOver`; `K28SmallResidueTwo.Eleven.primesOverEleven_eq_pair` |
| 13 | 10 = `column010`, Qadd 9 | irreducible quadratic, inertia 2, norm 169 | `K28PrimeElevenThirteen.Thirteen.card_primesOver`; `K28SmallResidueTwo.Thirteen.primesOverThirteen_eq_pair` |
| 17 | 11/12 = `column011/012`, Qadd 4/9 (repeated/simple) | none | `IntermediatePrimes.card_primesOver_seventeen`; `SeventeenFibre.primesOver_eq_pair` |
| 19 | 13/14 = `column013/014`, Qadd 4/18 (simple/repeated) | none | `IntermediatePrimes.card_primesOver_nineteen`; `K28SpecialRow19.primesOver_eq_pair` |
| 48463 | 4899/4900 = `column4899/4900`, t=5956/36551 (repeated/simple) | none | `K28RepeatedRoots.Big48463.card_primesOver`; `K28Small48463.All48463.primesOver_eq_pair` |

Distinctness is already supplied by the displayed factor/ramification arguments:
modular factors at 3/5, ramification 2 versus 1 at 17/19/48463, inertia degree
1 versus 2 at 7/11/13, and the explicit dyadic ideal inequality at 2.

## Reproduction and verification

From the repository root, with a real Python interpreter on PATH:

```powershell
python -B research/elkies28-rank/generation/route-e/cert_gen.py
python -B research/elkies28-rank/generation/route-e/cert_check.py
```

On this Windows host the plain `python` launcher was a no-output exit-1 stub, so
the runs used the bundled interpreter at
`C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe`
with the same `-B` arguments.  `cert_gen.py --check` regenerates in memory and
compares every output byte without writing.  `cert_check.py` is read-only.

Latest verification result: **ALL CHECKS PASSED**.  This includes all manifests
and input hashes, all 41513 Datum/raw declarations, 20678/20678 Euler witnesses,
359417 zero-root chain steps, all 501262 integer classifications, and all nine
special fibres.  No retained root mismatch or missing special fibre was found.
