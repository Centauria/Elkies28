# Result: NOT YET — ordinary class number not determined

The bounded certificate applies to the actual maximal order of the totally real cubic K28, without GRH, a class group presentation, or any relation files. It proves no nontorsion unit has `max_i abs(log_2(abs(sigma_i(u)))) <= 2304`, and gives:

| Quantity | Certified comparison |
| --- | --- |
| Ordinary regulator `R` | `R > 1184689152/625 > 1895502` |
| Residue of `zeta_K` at `1` | `60363/1000000 < Res ζ_K < 5239885026954618/4398046511104` |
| Class number times regulator | `h_K R_K > 8359481226833580452721141996018411736316317685308529820623623813764` |
| Ordinary class number `h_K` | `<= 87045475890263265264460557361452463324716148783601812213883729373` |

The class-number comparison uses the displayed integer regulator lower bound. The ratio of its exact strict numerator to denominator is about `8.70455e64`, not a near-integer isolation, and does not give `h_K < 2^22`.

## Audit and replay metadata

- Field inputs from base `de48962e4b8bc27e00208b98b5d31e635f6d30c3`, with Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Independently compared all six arithmetic inputs with the pinned Lean declarations and checked irreducibility modulo `23`. The accepted maximality and residue/class-number identities are described and linked in [README.md](<README.md>); the new proof pieces are a written mathematical argument plus exact arithmetic, not new Lean theorems.
- The discriminant has 138 decimal digits, 457 bits, `D ≈ 3.0685768527983548e137`, `ln(D) ≈ 316.575371628439764140`. The exact upper square-root bracket is `m-1 < sqrt(D) < m` at `m = 553947366885912261002345277472518710886888834902740408569728066117621`. In particular `sqrt(D) ≈ 5.5394736688591226e68` and `sqrt(D)/pi ≈ 1.7632692330526527e68`. Decimal approximations here are for scale, not certificate tests.
- Independently trial-divided the prime list and recomputed Frobenius gcd degrees at all 6535 nonexception primes using generic polynomial reduction; checked all 5464 nontrivial ratio formulas against `(1-x)^3 / prod(1-x^f)`. The seven index primes use the maximal-order multiplication table, not the reduction of the monic polynomial alone. The replay censuses `1078` split, `3258` degree-`(2,1)`, `2202` inert and `4` ramified with two degree-one primes; the finite ratio product is at most `27539352322/1099511627776` at `s=81/80`.
- The unit replay checks all 3165 boxes with root precision of 4728 binary fractional bits. Only 6 boxes fail to exclude the rational line by length alone; in each, the reduced short line is verified to come from the integer `1`. Every transformed integer basis and all Gram bounds are checked separately from the LLL reduction. The area in the *two regulator coordinates* is `3(t ln 2)^2`, so the Minkowski covolume comparison is with the ordinary regulator, not the Euclidean area in three-dimensional log space.
- End-to-end arithmetic exited `0` in native Windows CPython `3.12.14` (`20.63 s`) and via executable [replay.sh](<replay.sh>) in Ubuntu WSL CPython `3.14.4` (`14.63 s`, maximum RSS `13312 KiB`). Invoke the launcher as described in [README.md](<README.md>); it writes no files. No BNF/GP, relation, group-saturation, or Lean rebuild/check was run by this replay.
- Integrating agent independently ran `C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe -B research/elkies28-rank/checks/K28ActualClassNumber/replay.py`, not a copy of the candidate output. It exited `0`, UTC `2026-12-09T16:13:45.7505653Z`–`2026-12-09T16:14:10.2592293Z` (`24.5116071 s`), and reproduced every displayed bound and the splitting census. The script contains no I/O certificate cache and measures no peak RSS itself; this native run is therefore not assigned a peak-memory claim.
- Review checked the 4728-bit root brackets, the integer `det(U)` and Gram–Schmidt tests, exact integer floor/ceiling directions, and the maximal-order multiplication relations. The analytic bridge was checked mathematically, not Lean-checked. In particular this is **not** `k28_actual_classNumber`, makes no `#print axioms` claim, and does not turn a class-number upper bound into the requested lower bound.

Arithmetic input SHA-256 at review:

```
b244dcb94ecbb836b040959b6d246eac7389119e7dc6f21ed673d1c4271794a9  unit_box_certificate.py
b20048291a62a65ac683929814da5e5820de3b5ec564fde00fb5eefea4b6b07b  residue_upper_certificate.py
348f4d9ba02360d459f11568d0ba965841225d08cdc17bb21bf51423075c922f  replay.py
7372796efcf4dde97257f98a50f6587db212555c82bb202f7ef9e9ee5e554572  replay.sh
```

## Independent two-sided residue replay

- The [lower argument](<RESIDUE_LOWER.md>) uses positivity of the whole completed
  logarithmic derivative and the double occurrence of the cubic Artin factor
  in the normal closure. This excludes a zero within `1/2800` of 1 without
  GRH and bounds the transfer from `s = 1 + 1/2000`. The arithmetic checker
  recomputes the 6,542 local factors, checks each quadratic splitting sign
  against the discriminant, and rounds the finite products in the required
  directions. It also checks a weaker independent inert-tail comparison.
- WSL CPython `3.14.4`, `/usr/bin/time -v bash replay.sh`, 2026-12-10
  09:20:59–09:21:15 UTC, exit 0, wall time 16.03 s, peak RSS 13,568 KiB.
  No numeric cache, class group computation, or new Lean theorem. SHA-256:
  - `residue_lower_certificate.py`: `81c8cea12e45a58075efce02eb1005f2f9de0d62f3c4155154340d12d24db307`
  - updated `replay.py`: `384aee95f1532d2ef201206dd1943089de82677a821f853cf677108c3c9b0d0a`

## Independent mathematical review of the lower certificate

A separate root-initiated mathematical audit and exact-rational recomputation of
all 6542 Euler factors accepted the analytic lower argument, conditional on the
stated classical Artin/Hecke factorizations and the already established genuine
maximal-order declarations. It includes every completed-zero contribution;
zero real parts below one suffice at real `s>1`, without a critical-line or
GRH hypothesis. The closed zero-free disk argument excludes the potentially
vanishing inversion ratio. Index prime 2 is correctly `ram-21`, not an
erroneous odd-Legendre case. The rational relation and finite-prime rounding
directions were independently rechecked. Source audit and replay are recorded
in private `.lake/class-review/`.

For scale only, this gives approximately `8.35948e66 < hR < 1.64995e71`;
there is **no** supported `hR < 1.04e68` claim. The exact endpoint before
weakening to the printed integer lower bound is `L0 =
1671896245366716090544228399203682347263263537061705964124724762752894803/200000`,
and the upper one from the current residue bound is `U0 =
1451310256733214017128944280541801381885646426241437839513412206944838449832108561889/8796093022208`.
These are reviews of the bounded arithmetic, not a new Lean theorem or an exact
class number.

A separate Hecke 0.41.4/Nemo 0.58.0 exploration was also explicitly checked:
default GRH factor-base `class_group` and reduced-bound trials did not return,
so there is no class-group, unit, regulator, or candidate class-number receipt
from it. Source inspection confirmed its default GRH semantics; its relation
search `h`/`exp` progress strings are not a proven result.

The lead also reran the final bounded source with `uv run --no-project python -B research/elkies28-rank/checks/K28ActualClassNumber/replay.py` in native CPython 3.14.7 from 2026-12-11 **01:01:20.7045145Z** to **01:01:39.4183217Z**, exit **0**. It confirmed both residue endpoints and the box/regulator/class upper bounds with no arithmetic cache or Lean build. Peak RSS was not measured; the entry point has the two-sided replay SHA-256 given above.

## Lean-checked ordinary class-group quotient and divisor

[`K28ActualClassDivisibility.lean`](<../../../../proof/K28ActualClassDivisibility.lean>) pulls back the two audited localized class characters along the genuine class-group transport, surjective extension to the small S-integer ring, and reduction modulo two. The images of the two previously audited large ramified classes generate `ZMod 2 × ZMod 2`. This proves, independently of the matrix and of `hrows/hpi`, that the **actual ordinary** class group has this quotient, its two-rank is at least `2`, and `4` divides `NumberField.classNumber K28Cubic.K`. It determines neither the whole two-primary structure nor the value of the class number.

Fresh `lake env lean -j1 -o PRIVATE/K28ActualClassDivisibility.olean proof/K28ActualClassDivisibility.lean` ran 2026-12-11 **01:17:14.7602311Z–01:17:28.9770150Z**, exit **0**. The new module was compiled and audited afresh, accepting pinned imported artifacts. Peak RSS not measured. Source SHA-256: `580b97d98b9d942448f58efc6ab32f0bfe180e794c4c6931ed2e6b39ea1a333f`. Earlier local passes failed on the `smallPlaces` namespace and on asking for decidability of top-subgroup membership before simplifying it; neither is counted as successful. Actual output:

```text
def Elkies28.K28ActualClassDivisibility.classPair : OrdinaryClassGroup28 →+ ZMod 2 × ZMod 2
theorem Elkies28.K28ActualClassDivisibility.classPair_surjective : Function.Surjective ⇑classPair
theorem Elkies28.K28ActualClassDivisibility.two_le_ordinary_twoRank : 2 ≤ ClassCount.twoRank OrdinaryClassGroup28
theorem Elkies28.K28ActualClassDivisibility.four_dvd_classNumber : 4 ∣ classNumber K28Cubic.K
'Elkies28.K28ActualClassDivisibility.classPair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Elkies28.K28ActualClassDivisibility.classPair_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Elkies28.K28ActualClassDivisibility.two_le_ordinary_twoRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Elkies28.K28ActualClassDivisibility.four_dvd_classNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Two-torsion lower bound: external construction and new short Lean theorem

The completed native certificates and the independent semantic audit now
support the following **external mathematical statement about the genuine
ordinary ideal class group**: twenty explicit ideal classes generate an
independent elementary two-torsion subgroup of rank 20. Consequently,
`2^20 = 1048576` divides `NumberField.classNumber K28Cubic.K` mathematically.
The larger literal-matrix construction is not itself kernel-reified. It does not give
an exact class-number equality.

The actual arithmetic inputs are independently replayed in the following
components:

1. [Fresh literal square ideals](CandidateFromRaw/RESULT.md) recomputes all
   73924 `W`-used literal raw rows, all relevant prime ideals including residual
   degree at least two, full principal-ideal HNFs, and all 73927 weighted
   branches. It produces exact ordinary fractional-ideal identities
   `(x_t)=J_t²`. The element is `a+b*iso`, with `iso=-(theta+k)/c1` and **no
   extra `/dn`**. Other-raw residuals remain in `J_t`; these are generic
   ordinary classes, not claimed to be bare ordinary-selector classes. The
   unused matrix rows are not certified by this square-ideal component.
2. [The raw-unit certificate](UnitSaturation/RESULT.md) verifies two genuine
   ring units and the square-class character data. At the base prime
   `q=1000001137`, `q ≡ 1 (mod 4)`, so `χ(-u)=χ(u)`. The nontrivial character
   bits of `u3,u4,u3u4` therefore also exclude their negatives from field
   squares. A real embedding excludes `-1` as a field square. Together with
   the genuine Dirichlet rank two and torsion `±1`, the eight signed square
   classes cover all units without assuming a fundamental pair, a known full
   unit index or a regulator.
3. [The complete finite-character replay](TwoTorsionCharacters/RESULT.md)
   supplies the square-class separation for the twenty field-element products
   relative to those unit classes. Thirty-six local prime/root characters are
   checked by three implementations; modulo the two-unit character image, the
   twenty-family has rank 20. These are local residue characters, not an
   impossible full-field homomorphism from characteristic zero to a finite
   field.

The algebraic bridge is
`injective_binaryClassHom_of_unit_cover_and_modular_characters` followed by
`two_pow_twenty_dvd_classNumber_of_injective` in
[`K28ClassTwoTorsionBridge.lean`](../../../../proof/K28ClassTwoTorsionBridge.lean)
and
[`K28ClassTwoTorsionCharacters.lean`](../../../../proof/K28ClassTwoTorsionCharacters.lean).
It allows arbitrary actual fractional ideals `J_t`, is independent of BNF/GRH,
and does not need `hrows`, `hpi` or a selector-class identification. The
`binaryFieldSquareIndependent` strengthened cover interface is in
[`K28ConcreteUnitSquareCover.lean`](../../../../proof/K28ConcreteUnitSquareCover.lean).
The independent semantic audit is retained at
`.scratch/k28-two-torsion-completion-review/REPORT.md`.

### New independent, kernel-checked 22-ideal route

The [ShortTwoTorsion component](ShortTwoTorsion/RESULT.md), committed in
`a3ee3f70f110f9f1210f7c08d6c135af2f490f37`, proves the actual theorem

```lean
Elkies28.K28ActualTwoTorsionShort.twenty_le_twoRank_and_two_pow_twenty_dvd_classNumber :
  20 ≤ ClassCount.twoRank K28IntegralKernelObstruction.OrdinaryClassGroup28 ∧
    2 ^ 20 ∣ NumberField.classNumber K28Cubic.K
```

It uses 22 genuine fractional ideals, exact square-ideal identities, genuine
local residue characters and the rank-two Dirichlet unit-square cover. It is
independent of the preceding larger raw-matrix construction: no claim is made
that all of the old literal factorisation proofs were imported into Lean.
There are no BNF, GRH, full-unit-saturation, `hrows` or `hpi` inputs.

The terminal theorem and 27 separate helper declarations all have raw
`#print axioms` output and `assert_axioms_only` checks using only `propext`,
`Classical.choice` and `Quot.sound`. The component report records the exact
arithmetic replay, deterministic source comparison, actual public Lake build,
expanded consumer audit, UTC endpoints, direct-child memory and cache boundary.
The checked datum-local objects and generic joint-unit cover also have their
own entries in the same commit.

**NOT YET retained:** this lower bound is not an exact class-number equality.
The exact ordinary class number, full unit saturation/true regulator,
numerical global index in Lean, full odd-primary integration, ordinary
generation and the final integer-kernel connector with only `hrows/hpi`
remain open. The older `four_dvd_classNumber` theorem is not being rewritten
as an equality.

## Unfinished unit and class computations

The phase described here predates the separate compact-unit component below. Neither those proved-order PARI experiments nor those Hecke trials supplied a complete certified BNF or a full unit lattice. The bounded relation experiments found exact even sums on some left-kernel vectors, but not a principal generator for the corresponding half-ideal, nor an independent unit pair. A separate short exact-integer search found no zero or proportional signed original rows and no three/four-term match among the 69,696 pairs searched in groups of at most sixteen rows sharing their first twenty signed coordinates. That search is not exhaustive over all pairs of the 149,155 rows. No inferred logarithms, guessed units, PARI progress values, or matrix order are used as actual class-number data.

The [exact signed matrix presentation](<../K28GlobalIndex/RESULT.md>) now has order `2^20` by external arithmetic, but gives no independent information about the actual regulator or class number without separate ordinary semantic inputs. A regulator **lower** bound gives a class-number **upper** bound from an upper bound on `hR`, not a lower bound from a lower bound on `hR`.

### Two exact compact left relations for unit discovery (matrix layer)

Let `B` consist of the 92,638 selected rows in the [index certificate](<../K28GlobalIndex/RESULT.md>). The selected row list omits both zero-based rows `3` and `4`. Native Python and an independent native GMP verifier both checked `c_r B = d_r A[r]`, with `d_r > 0` and `gcd(d_r, c_r) = 1`, in all 92,638 original retained columns for each `r = 3, 4`. The two resulting integer left-kernel vectors are independent: in coordinates `(3, 4)` they restrict to `(-d_3, 0)` and `(0, -d_4)`. This proves independence in the **relation row coordinate space**, not independence of any two units.

Replayed using the literal signed export and the same row list and operation tape as the index certificate:

```text
uv run --no-project python -B ../K28CRT/GlobalWitness.py --verify --matrix ACTUAL --rows ROWS --ops OPS --cert CERT --excluded-row R
native-row-verify.exe ACTUAL ROWS OPS CERT
```

Use the directory containing this report for the displayed relative path. `R` is `3` with `extra3-windows.cert` (SHA-256 `c6b6277ce839e28983d7ba932acb695d0c3d6d8004cddef5056d400acab4b95c`), or `4` with `dixon-extra4-full.cert` (SHA-256 `83722b0b9f9aea5fa01eef4914209a4ad163d9e75d3181b034c4985d38273ec2`). The latter is already in the index input bundle. `ACTUAL` is the literal signed export, SHA-256 `64b1e77cdacbb86621d120b0771b97df984a786440722c4257e75d3e416c6d45`. The denominator lengths were 35,578 and 35,579 bits. Fresh checks all exited `0` from **2026-12-11 01:30:52.5983921Z** through **01:31:15.3832529Z** (Python respectively 8.271 s and 8.003 s; GMP 3.303 s and 3.097 s; no fresh peak-RSS measurement). The [Python verifier](<../K28CRT/GlobalWitness.py>) SHA-256 was `61e1d765a69f4cf684aa0ffb79e735e5695519b608987dae81810c9958f202c8`; the GMP build procedure and input hashes are in the index result. The Python library entry `verify_relation` returns the weights only after validating the exact identity, so they do not need to be unpacked to a large persistent file.

The companion archive `k28-unit-discovery-row3-20261211-014118-793.zip` (SHA-256 `b6ce191be18756de296b584147eb3dd73e6a71dcee65e2328e060438fcbf135c`) contains only the byte-checked row 3 witness. It is distributed separately from Git, not used by the class-bound replay.

These are exact signed-matrix inputs for the finite-place cancellation of potential compact products. Without separately authenticating the row divisors and proving independence of the archimedean log vectors, neither product is counted as a certified nontorsion unit. Even an independent unit pair does not give its index in the full unit lattice.

### Bounded compact-unit progress, not a class number

The situation has now improved beyond the older search paragraph above. Commit `0def3d4` adds the independently replayed [raw-unit certificate](<UnitSaturation/RESULT.md>). It starts from the two exact row relations above, verifies the **actual** raw products (with `rawAlpha=-(theta+k)/c1`, no extra `/dn`) as units in the maximal order by exact prime-ideal/HNF checks, and proves that they have rank two modulo `±1`. Let `I` be their still-unknown index in the full unit lattice. A base prime and a second finite field, including an independently implemented projective-character checker, give
`gcd(I,30030)=1`.

This is genuine progress on the unit-generation step, but **does not** determine I, make this pair a fundamental basis, or establish the true regulator. These data are external arithmetic, not a new Lean class-number theorem. The complete non-cached replay rebuilt the matrix-linked weights from the six original inputs and reran the native PARI/GP and finite-field checks; its explicit cache boundaries and NOT YET records are in the component report. The finite-field proof is not a substitute for full unit saturation or the missing class-number arrow.

### Further selected unit-index exclusions at 17 and 23

The [SelectedPrimes component](<UnitSaturation/SelectedPrimes/RESULT.md>) independently rebuilt the full raw-unit chain and extended the same external coprimality result to `gcd(I,11741730)=1`, where `11741730=2*3*5*7*11*13*17*23`. It checked all 18 projective pairs at 17 and all 24 at 23 in a second independent checker, and merged only the two successful disjoint higher-prime receipts. This is still **not** exact or full unit saturation: p=19 remains unresolved at two split finite fields, and a direct large-product root attempt failed at its 1.2 GB PARI stack limit without producing a candidate. The accepted root replay `pwsh-307e7df7647b408d`, 2026-12-12T09:59:01.4903020Z–10:07:39.9980515Z, exited 0; it did not reuse the previously built weights. The component retains the explicit NOT YET for exact I, regulator, class number, global Lean index and kernel equality.

### Parent consumer replay

At the ordinary matrix/class-divisibility/kernel-connector base, root ran
`$env:LAKE_JOBS='2'; lake build K28Arithmetic.Audit K28OddPrimaryFiniteIndex K28LiteralCardConnector`.
The existing Lean 4.36.0 consumer/import closure completed with exit code 0
from 2026-12-12T09:39:28.405Z to 2026-12-12T10:00:35.670Z. This used cached
inputs; it is not a fresh cold all-module build, and no numerical certificate
is claimed to have been installed by this check.

### Continuing class searches: no BNF certificate yet

One native PARI/GP 2.18.1 job (`pwsh-190cbd8967174cf7`, started 2026-12-11T07:26:17.994547Z) kept the former inspected small-factor-base computation running instead of discarding it at a second arbitrary time cutoff. Two altered relation-search settings were launched in separate output directories corresponding to `.scratch/k28-odd-primary-index/bnf-alternatives/moderate-20261211-100235-589` and `enlarged-20261211-100235-589`; both inspect the same genuine maximal-order inputs before calling BNF. At the 2026-12-11T12:10:45.5923444Z audit, all three remained in `bnfinit` candidate generation: no saved BNF candidate, `bnfcertify` result, class number, fundamental basis or regulator had been returned. Their progress text is not converted into an unconditional theorem. Their real start/end receipts remain private until completion; no fake terminal exit code is reported for an active job.

The running engine was independently checked: it prints **threading engine: single**. There is no verified alternative pthread PARI executable in the repository's `ucrt64` directory. Therefore setting `nbthreads` is not claimed to create physical parallel BNF workers, and the `usethr` flag is not misrepresented as a proof-strength option. Version-matched documentation and source distinguish default `bnfcertify(B)` (flag 0) from the weaker flag 1; only actual default certification returning 1 can support the PARI-domain unconditional certificate step. The different Hecke relation/unit-generation route remains separate; as of this checkpoint it too has no genuine K28 class-unit completion receipt.

No `Axiom3`, GRH fact, hidden class number, or `NumberField.classNumber` axiom is introduced to close this gap. Until the searches and their certification complete, the heading `NOT YET — ordinary class number not determined` remains correct, and the ordinary-generation and kernel-exactness nodes are not changed.

## What would determine the actual class number

The present box method cannot reasonably be scaled to an exact answer. With the present residue upper bound, an `R` lower bound of order `3.93e64` would be needed to reach `h_K < 2^22` by the same comparison alone; the box method's quadratic regulator bound would then require binary logarithm radius on the order of `3.32e32`.

A separate discovery job should aim to export two independent compact units (e.g. exact principal-ideal cancellations from an explicitly bounded modern large-prime unit search, not a rerun of the historical default PARI call). Certify each compact product by cancellation of every finite-place valuation and verify log independence by rigorous embedding intervals. The pair determines only a subgroup: certify its unit index, e.g. by saturating at all primes below an independently proved index bound or by certifying a log fundamental domain. Then use a rigorous two-sided residue enclosure tight enough that `residue * sqrt(D)/(4 R)` contains a single integer. Alternatively an unconditional full ordinary ideal class group certificate must prove both generation and relation completeness. Neither a successful heuristic discovery step, a local Euler product at `s=1`, nor a relation matrix index alone can replace these missing steps.
