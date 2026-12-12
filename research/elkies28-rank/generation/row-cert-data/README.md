# Second localized non-scalar row: exact small data pilot

## Status and result

Completed a real two-row external discovery pilot in
`D:\Spaces\Lean\Elkies28-line1` (`local/k28-localized-mod2`).  It tests
`FullData.rowCode 0` as a positive control and finds a second candidate at
**source row `i = 1`**, with producer metadata from line 2 of
`research/elkies28-rank/data/RelationInput.txt`:

```
a = -14792492632496
b = 5
external pivot metadata candidate k = 57766   (pivotRow[57766] = 1)
```

The `k` value is an occurrence in decoded metadata/count data, not an
identification of matrix row `i = 1` with metadata position `k`.  No statement
that rows `0,1,...` form a certified prefix is made.  Source row 0 has the
analogous external occurrence `pivotRow[11730] = 0`.

For source row 1 the signed raw CSR has **23** genuinely nonzero entries:
10 small-prime entries and 13 selected retained datum entries.  Every one is
listed in `pilot.json`; its deleted-nonzero list, unresolved entries and
obstacles are all empty.  The exact norm factorization has no omitted cofactor.
This is much more than a residue-root or parity trial, but the support data are
still external discovery, **not a Lean whole-row theorem**.

Only this directory was created/updated.  No `proof/`, lakefile, other docs or
other agent directory was changed.  No class-group, BDF, 22-short-ideal,
Pollard rho, general large-factorization or full-raw-data computation was used.

## Lead replay

The lead independently reran the exact Python validation: `DATA_VALIDATION_RC=0`.
It also completed a fresh Lean `-j1` replay of all four algebraic/ideal norm
formulas and both decimal products, with `ARITHMETIC_PROBE_RC=0`.
`validation-lead.stdout.json`, `validation-lead-result.txt`,
`arithmetic-lead-replay.stdout.log`, and `arithmetic-lead-replay-result.txt`
retain those actual results. The arithmetic facts use only the standard three
axioms (or just `propext` for the two decimal products). The full row-one
localized relation was subsequently completed and independently replayed in
`proof/K28LocalizedRowOne.lean`: `localizedRowOne` proves
`∀ χ, Amod.mulVec (characterEvaluation χ) 1 = 0`. Its strict assertion uses
only `propext`, `Classical.choice`, and `Quot.sound`. See the compact
`research/elkies28-rank/generation/row-one/lead-replay.stdout.log` and result
receipt. The remaining-obligation list below describes the data pilot before
that completed semantic integration, not a still-unverified row-one theorem.
This still proves no ordinary modulo-square generation result or remaining
certified matrix row.

## Reproduction

Run from `D:\Spaces\Lean\Elkies28-line1`.  The ordinary `python` launcher was
not relied upon.  Generation and validation each ran as one foreground process:

```powershell
& 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe' `
  -B 'research\elkies28-rank\generation\row-cert-data\generate.py' `
  --max-candidates 10 |
  Tee-Object -FilePath 'research\elkies28-rank\generation\row-cert-data\run.stdout.json'

& 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe' `
  -B 'research\elkies28-rank\generation\row-cert-data\validate.py' |
  Tee-Object -FilePath 'research\elkies28-rank\generation\row-cert-data\validation.stdout.json'
```

The generator traverses packed pages but materializes only the first ten CSR
codes; it makes a record only until the second success.  Here it succeeds
immediately at source row 1.  Thus this is a genuine two-row pilot, not a scan
of all 149155 rows or all 84236 prospective relation rows.  There were no
failed non-scalar row candidates before source row 1.

The arithmetic-only Lean probe was compiled once with `-j1`, returning
**RC = 0**:

```powershell
lake env lean -j1 `
  -o 'research\elkies28-rank\generation\row-cert-data\IntegerLiteralsProbe.olean' `
  'research\elkies28-rank\generation\row-cert-data\IntegerLiteralsProbe.lean' `
  *> 'research\elkies28-rank\generation\row-cert-data\IntegerLiteralsProbe.stdout.log'
```

`validation.stdout.json` reports `exactFileChecks = pass` for both records,
including all 25 distinct selected datums (12 control + 13 second candidate).
The independent checker does not call generator helper functions; it
recomputes the exact cubic norm, factor product, selected congruence quotients
and model-change/root remainders, and revisits the literal raw leaves, Datum
sources and special-column constructors.

An abandoned early eager mapping attempt expanded all 149155 large CSR codes,
reached about 76 GB working set, and was killed without producing the final
artifacts.  It was not rerun.  The shipped targeted decoder is scoped to ten
rows and validation reads only the selected raw leaves.

## How the source data are decoded

### Signed raw CSR and actual `keep`

`generate.py` follows `proof/PackedCSR.lean`, `proof/FullData/Payload.lean`,
`proof/FullData/Matrix.lean` and `proof/FullData/Projection.lean`:

1. The payload has 16 packed CSR codes per page and 586 bits per code.  Digit
   `i` is taken least-significant first.
2. For a raw code, `count = code mod 131072` and the remaining tail is read as
   little-endian base `131072*32 = 4194304`.
3. Each word gives `field,col = divmod(word,131072)`.  The signed coefficient
   is `field/2` for even `field`, and `-(field/2)` for odd `field`.  Strictly
   increasing columns, nonzero signed values and the zero final tail are
   checked.  This is the actual raw signed row, not only its retained side.
4. `keepCodePage` decodes 92638 little-endian 17-bit slots (64 per page), with
   `keep[j] = raw`.  Every decoded nonzero raw coordinate is intersected with
   this actual map.  There is no global raw-coordinate = retained-coordinate
   assumption.  Concrete discrepancies are raw `46754 -> retained 46750` in
   the control and raw `51875 -> retained 51866` in the second row.
5. A raw support entry outside the small-prime class must be retained **and**
   possess datum/valuation evidence.  A nonzero deleted raw entry would be
   separately listed and would not be silently treated as zero.

For the second row the ten small-prime entries are, in `(raw, coefficient)`
form:

```
(0,+1), (1,-10), (2,+1), (6,-2), (8,-2),
(9,-1), (10,-2), (12,-2), (13,-1), (14,+1)
```

Their actual rawData entries are `K28Special.column000`, ..., with gaps in the
raw indices as listed.  The generator resolves the actual `ofPrime`,
`thetaColumn` or `qColumn` definitions in `proof/K28Special.lean`, checks the
literal original column and rational prime, and records the constructor and
source file for each.  The small-prime support class is genuine
`SmallNine = {2,3,5,7,11,13,17,19,48463}` evidence, not a claim that a column
vanishes merely because it is deleted.  In this particular row every nonzero
raw entry is retained, so no deleted-coordinate exception is requested.

### RawData and actual Datum objects

`proof/K28OrdinaryPresentation.lean` defines `rawData` by concatenating raw
leaves.  Leaf size is 200: raw coordinate `r` uses `proof/raw/K28C(r/200).lean`
at zero-based list position `r mod 200`.  The relevant concatenation
certificates have exact `List.range'` raw-coordinate statements.  The generator
reads the actual list item at that position, instead of guessing from its
name.  It handles `K28Column.ofDatum <module>.datumNNN` by reading that named
`Datum` in `proof/roots/<module>.lean` and checking the actual
`rawColumn,rationalPrime,rawRoot,translatedRoot` constructor fields.

For each selected datum, `pilot.json` includes the complete datum name,
source file, raw-leaf source and list position, raw column, rational prime,
raw root and translated root.  The per-datum checks include:

- `rawColumn < 92945` and `b mod p != 0`;
- the exact integer quotient witnessing `a+b*rawRoot = p*q`, not just one
  residue trial;
- the exact quotient witnessing `p | |norm|`, plus failure of the next prime
  power to divide the norm;
- `c1 mod p != 0`;
- `(-c1*r-k-t) mod p = 0` and `(t^3+cubA*t+cubC) mod p = 0`;
- the existing `prime_p` and `exponent_p` proof names, with every
  `certOfDatum` hypothesis retained: `hcol`, `hp`, `hrt`, `hc1`, `hpExp`, `ht`.

The finite selected primes are pairwise distinct.  This is only local evidence
for the required injectivity (from their actual prime ideals lying over those
primes), not a global rawPrime/ordinaryPrime injectivity assumption.

The complete second-row selected support is:

| raw coord | retained coord | signed coeff. | actual Datum | `rationalPrime` | `rawRoot` |
|---:|---:|---:|---|---:|---:|
| 25 | 25 | +1 | `Elkies28.K28R000.datum010` | 67 | 51 |
| 41 | 41 | +1 | `Elkies28.K28R000.datum026` | 139 | 48 |
| 92 | 92 | +1 | `Elkies28.K28R000.datum077` | 433 | 428 |
| 113 | 113 | +1 | `Elkies28.K28R000.datum098` | 577 | 156 |
| 215 | 215 | +1 | `Elkies28.K28R001.datum000` | 1153 | 1113 |
| 355 | 355 | +1 | `Elkies28.K28R001.datum140` | 2357 | 2179 |
| 1387 | 1387 | +1 | `Elkies28.K28R006.datum172` | 11719 | 5398 |
| 2909 | 2909 | +1 | `Elkies28.K28R014.datum094` | 26737 | 23744 |
| 13346 | 13346 | +1 | `Elkies28.K28R066.datum129` | 143629 | 118312 |
| 15644 | 15644 | +1 | `Elkies28.K28R078.datum027` | 170497 | 39807 |
| 19120 | 19120 | +1 | `Elkies28.K28Q004.datum103` | 214031 | 194257 |
| 32092 | 32092 | +1 | `Elkies28.K28Q036.datum275` | 377963 | 174111 |
| 51875 | 51866 | +1 | `Elkies28.K28Z004.datum458` | 638893 | 94883 |

### Pivot/residual metadata only

`KrylovData.Tables.PivotRow` and `ResidualRow` use 18-bit slots, 64 per page.
There are respectively 83418 and 9200 decoded entries, 92618 total.  A pivot
entry at `k` gives `candidateK = k`; a residual entry at `j` gives
`candidateK = 83418+j`.  `metadata/count.json` reports these counts separately
from source row `i`.  Neither these indices nor these counts are Lean
certification.

## Exact arithmetic

`proof/K28RowSixteen.lean` defines

```
scaledRaw a b = ((a*c1-b*k : ℤ) : 𝓞 K28Cubic.K) - b*theta.
```

`proof/K28LinearFactorNorm.lean` gives
`Algebra.norm ℤ (s-b*theta) = linearNorm s b`, where

```
s = a*c1-b*k
linearNorm s b = s^3 + cubA*s*b^2 + cubC*b^3.
```

The generator cross-checks the transcribed c1,k,cubA,cubC against
`proof/K28Cubic.lean` and the formula against `K28LinearFactorNorm.lean`.
All input file SHA-256 hashes are saved in `pilot.json`.

### Row 0 positive control

Producer metadata line 1 supplies `a = -14793034398038, b = 3`.  It has 21
nonzero signed raw entries, nine small and twelve selected, no deleted nonzero
entry or obstacle, and

```
s = -11256649848454025716187171747
norm(scaledRaw a b) = -18845240886659289236527952644600195671330851540558138237138146904772691066880000000
```

Its negative norm has exact absolute prime-power factorization
`2^21 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^2` times
`619 * 2203 * 7193 * 7283 * 8747 * 16607 * 25153 * 112663 * 256181 * 277883 * 385141 * 570233`.
This agrees with the existing first-row certificate's arithmetic.

### Second row

For `a=-14792492632496, b=5`:

```
s = -18129650846921728684735974245
norm(scaledRaw a b) = -5858777849722217153498372585265173206354709253699123890529952675383704125440000000
```

Division records every multiplicity, not merely a modulo root.  The exact
absolute factorization is:

```
N = 2^21 * 3^1 * 5^7 * 7^4 * 11^2 * 13^4 * 17^4 * 19^3
  * 67 * 139 * 433 * 577 * 1153 * 2357 * 11719 * 26737
  * 143629 * 170497 * 214031 * 377963 * 638893.
remainingCofactor = 1
factorProduct = N
```

The cover classification is:

- `c1`: seven primes 2,5,7,11,13,17,19, with the multiplicities shown above;
- `small_other`: prime 3 with multiplicity 1 (there is no 48463 factor here);
- `selected`: the thirteen listed datum primes, each with multiplicity 1;
- unclassified factors: none; residual cofactor: 1.

Every selected signed coefficient is +1, matching the selected norm-valuation
atom's expected value 1.  This is an exact signed-integer comparison target,
not a `v_i mod 2` argument and not by itself a whole-row relation.  For every
selected prime, `b mod p = 5`, so `¬(p:ℤ)∣5` holds literally.

`IntegerLiteralsProbe.lean` separately proves both exact algebraic norms and
both `(Ideal.span {scaledRaw a b}).absNorm = N` equalities, together with the
expanded decimal factor products.  Its log prints the six signatures and
axiom sets: the decimal products use `propext`; the algebraic and ideal norms
use exactly `propext`, `Classical.choice`, and `Quot.sound`.  There is no
`ClassGroup` computation, `sorry`, or whole-row endpoint in that probe.

## Remaining Lean obligations for the sparse interface

The generic sparse construction exists at
`proof/K28LocalizedSparseRow.lean` (actual source log:
`b79d97b4 construct genuine localized sparse row relations`).  The intended
consumer is `Amod_mulVec_characterEvaluation_of_decoded_sparse_row`.  To turn
this JSON into its second-row application, all of the following remain to be
compiled and checked in Lean:

1. **Literal row identity:** instantiate `i = 1` and prove
   `decode 131072 32 (FullData.rowCode 1) = es` using precisely the 23 signed
   entries.  `RelationInput.txt` supplies `(a,b)` for discovery but does not
   prove a producer-record/matrix-row semantic identity.  The row-zero pilot
   likewise does not establish such an identity in general.
2. **Actual keep and prime identifications:** compile every individual
   `FullData.keep ⟨retained,...⟩ = ⟨raw,...⟩` equality; prove actual raw-leaf
   and concatenated-rawData membership for each selected datum; use
   `rawPrime_ofDatum_of_mem` and `ordinaryPrime` to prove `hprime`.  Q/R/Z leaf
   order or the apparent positional datum name must not replace this step.
3. **Absolute ideal norm:** the arithmetic probe already supplies the actual
   `habsNorm` literal.  Retain the negative algebraic norm sign and positive
   `natAbs`.  It does not supply the support semantics in items 1–2.
4. **Selected datum facts:** for each of thirteen entries generate
   `hcol,hb,hr,hdvd` from the concrete datum and integer literals, retaining
   `certOfDatum`'s hp/hrt/hc1/hpExp/ht requirements.  Apply the actual
   `scaledRaw_mem_datum_of_norm_dvd` and valuation atoms, not just primality of
   a numerical label.
5. **Finite selected-prime injectivity:** use the actual datum prime ideals and
   `primeIdeal_mem` (over pairwise distinct rational primes).  The local
   pairwise-distinct list helps this finite check; no global injectivity is
   admitted.
6. **Prime cover:** infer every prime divisor of `N` from the complete factor
   product and its primality, yielding `SmallNine p ∨ ∃j,p=datum_j.rationalPrime`
   for `outside_cancellation_of_prime_cover_with_small`.  In particular 3 must
   go through `SmallNine`, rather than the older c1-only cover.  No prime power,
   large norm factor, or higher multiplicity is silently discarded.
7. **Selected coefficients:** prove
   `lookup es (FullData.keep (retained j)).val = rawPrincipalExponents ...` for
   all thirteen selected entries, using the norm valuation atom together with
   the c1-count subtraction (`p∤c1`).  Do not substitute parity equalities for
   these exact integer equalities.
8. **Every other nonzero coordinate:** prove `hsmall` for each nonzero raw
   coordinate outside selected `keep∘retained`, from actual rawData and
   `below(rawPrime c)=p` with `SmallNine p`.  Here that remaining support is the
   ten special small-prime entries.  Empty `deletedRawCoordinates` is not a
   reason to hide an unsupported nonzero deleted entry in future rows.
9. **Final semantic endpoint:** only after the above eight items can the sparse
   theorem conclude
   `∀χ, Amod.mulVec (characterEvaluation χ) 1 = 0`.  This repository pilot does
   not assert and has not proved that second-row whole-row theorem.

`pilot.json` also contains this obligation list beside the data.  Ordinary
integer relations, complete mod-two generation and the original rank theorem
are outside the scope of this data pilot.

## Files

- `generate.py`: bounded targeted CSR/keep/rawData/datum/norm discovery.
- `validate.py`: independent exact file and integer checks of the generated data.
- `pilot.json`: complete two-row JSON, both positive control and second support,
  exact per-entry evidence, factors, hashes and remaining obligations.
- `metadata/count.json`: external pivot/residual counts and source/candidate indices.
- `run.stdout.json`, `validation.stdout.json`: actual successful script stdout.
- `IntegerLiteralsProbe.lean`: arithmetic-only Lean replay, not a row relation.
- `IntegerLiteralsProbe.olean`: output from the recorded RC=0 `-j1` command.
- `IntegerLiteralsProbe.stdout.log`: printed theorem signatures and axioms.
