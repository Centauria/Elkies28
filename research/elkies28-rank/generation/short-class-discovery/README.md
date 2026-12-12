# Short-class discovery (external, read-only with respect to the proofs)

## Status and answer

This directory contains a **level-1 external mathematical discovery**, not a Lean
certificate. No theorem was added, no proof file was modified, and this does not
claim that generation is solved.

The bounded pilot was run first on rows 0, 1, 2 and then the same inexpensive
calculation was run on all 22 rows. The conclusions are:

* For every row, the exact signed `Norm(shortZ i)` was computed in two independent
  ways and `abs(Norm(shortZ i))` is an exact square. Only after that check, and
  explicitly using `shortIdeal_sq`, its square root is reported as
  `Norm(shortIdeal i)`. No exponent-halving shortcut was used without the square
  identity.
* **0 of 22** ideal norms were completely factored within the stated bounds.
  Every remaining cofactor was proved composite by Miller–Rabin; no remaining
  cofactor is called prime and no factorization is guessed.
* Consequently, **no row is an entirely raw-covered or entirely retained-covered
  candidate under this test**. This is a failed completeness screen, not a proof
  that a class lies outside the range of `ordinaryPi`.
* Proven prime factors greater than 200440 occur in 17 rows (43 distinct `(i,p)`
  occurrences). They are exactly tabulated alongside the exact ideal norms and
  unresolved composites in [SUMMARY.md](SUMMARY.md). An unresolved cofactor may of
  course contain additional large primes.
* Many individual raw Datums do give two zero residues. These are useful local
  membership evidence, not product/class equalities. The exact all-row table is in
  [SUMMARY.md](SUMMARY.md), including the explicit `rawColumn → retainedIndex`
  translation. [all22.json](all22.json) contains every positive and negative test.

## Artifacts

* [discover.py](discover.py): standard-library-only computation. Input is the
  existing Lean source; return value is printed per-row JSON status plus, when
  `--out` is supplied, a complete JSON result. The script creates no Lean files.
* [pilot.json](pilot.json): complete result for rows 0, 1, 2, including exact
  signed `Norm(shortZ)`, independent-norm checks, raw `Datum` names, raw table
  paths, roots, eta residues, both generator residues, and retained maps.
* [all22.json](all22.json): the same complete result for all 22 rows. Its
  `normPolynomial_exponent_triple_to_coefficient` value is the expanded exact norm
  polynomial. A key such as `120` means exponents `(1,2,0)` in the coordinates
  `(a,b,e)` of `a + b*theta + e*eta`.
* [SUMMARY.md](SUMMARY.md): compact exact table generated from `all22.json`.
* [report.py](report.py): revalidates the arithmetic, MR witnesses, root/model/eta
  congruences, residues, square identities, and retained-index maps in the JSON,
  then returns/writes the Markdown table. This is not a Lean interpreter.

The JSON `sourceSha256` records the exact principal source inputs used. Computational
level, bounds, and elapsed time are recorded in each JSON result. The all-22 output is
about 127 KB, not a class-group database.

## Exact Lean inputs used

All paths below are in the `Elkies28-line1` repository and were only read.

1. `proof/K28ActualTwoTorsionShort.lean`, `shortZ` and `shortU` (lines 70–113), and
   `shortUnit`, `shortIdeal`, `shortIdeal_sq` (lines 2024–2081). The whole literal
   `![ ... ]` arrays are passed to Python `ast.literal_eval`; each of the 22 entries
   is checked to be a three-integer tuple. There is no regex extraction of an
   element that could truncate a triple.
2. `proof/K28IntegralTriple.lean`, the `(1,theta,eta)` multiplication tensor `mul`
   (lines 24–37), `eval_mul` (lines 73–79), and `residue` (lines 106–121).
3. `proof/K28Cubic.lean` (lines 46–62) and `proof/K28EtaGenerator.lean`
   (lines 12–24) for the exact integer constants, including `xiD`.
4. `proof/K28SquareIdealPair.lean` (lines 40–52): the underlying fractional ideal
   is the coerced integral pair `Ideal.span {eval shortZ, eval shortU}`, whose
   square is principal.
5. `proof/K28RootDatum.lean` (lines 37–89), the existing files `proof/roots/*.lean`,
   and the actual `rawData` leaves `proof/raw/K28C*.lean`. There is no declaration
   literally named `K28OrdinaryPresentation.rawDatum`; the root rows are `Datum`s
   referenced by `rawData`. Each used raw coordinate is checked against the actual
   list entry `K28Column.ofDatum ...datumNNN`, rather than treating the numeric
   label as a proof of ideal identity.
6. `proof/K28OrdinaryPresentation.lean` (lines 12–43):
   `rawData` has 92,945 entries, and `ordinaryPrime j = rawPrime (FullData.keep j)`.
   `proof/FullData/Projection.lean` supplies only the packed `keepCode` projection
   (92,638 entries); `proof/FullData/Matrix.lean` connects it to `FullData.keep`.
   Neither the root-labelled raw list nor the retained list is assumed to give an
   injective map on prime ideals. Raw and retained indices are never silently
   identified.

`proof/K28CheckedCharacterPrimes.lean` was not used as evidence of raw or retained
factor-base membership. Its residue certificates are a separate matter.

## Exact norm calculation and checks

For a short triple `x=(a,b,e)`, write `eval x = a + b*theta + e*eta`.
`discover.py` substitutes the exact constants from Lean into the determinant of
left multiplication by `x`, with columns `x*1`, `x*theta`, `x*eta`:

```text
M_x = [ a,   2*d*b + u0*e,       u0*b + w*e            ]
      [ b,   a + k*b + v*e,      v*b + c4*e            ]
      [ e,   c1*b - k*e,         a - k*b - (v+1)*e     ]

v  = (-c3 - 1)/3
u0 = c1*c4 + k*v
w  = (2*v + 1)*v - 2*k*c4
```

This is a direct transcription of `K28IntegralTriple.mul`; note that the first
column is `x*1`, so its top-left entry is exactly `a`. Exact sparse polynomial
arithmetic expands `det M_x` once. Evaluations use Python integers only.

An independent implementation uses `h(T)=T^3+cubA*T+cubC` and the relation
`c1*eta = theta^2-k*theta-2*d`, hence

```text
c1*x(theta) = e*theta^2 + (c1*b-k*e)*theta + (c1*a-2*d*e)
Norm(x) = Resultant_T(h, c1*x(theta)) / c1^3.
```

The resultant is a 5-by-5 exact integer Bareiss determinant, not a call to a
probabilistic or floating-point library. For every short row, this value must equal
the tensor norm or the script aborts. With deterministic seed 280122, 32 random
small triples plus the three basis triples give 140 multiplication pairs. They
check the `eval_mul` scaling relation between the two tensor implementations and
multiplicativity through both norm evaluations. SymPy is not installed in the
bundled runtime and is not required.

## Factorization: what is proved and what is not

Defaults used for the recorded results are:

* exact trial division through 200440, inclusive;
* the seven deterministic Miller–Rabin bases
  `(2,325,9375,28178,450775,9780504,1795265022)` for primality below `2^64`;
* only smaller-base probable-prime screening above `2^64`, which is explicitly
  marked `probable_prime_not_proved` (none occurs among the claimed prime factors);
* bounded Pollard rho, six seeds and at most 20,000 iterations per seed for each
  encountered composite part, subject to the same cooperative wall-clock deadline.

Each JSON `idealNormFactorization` records the exact identity

```text
Norm(shortIdeal i) = product(p^exponent for every proven p) * unresolvedCofactor.
```

`report.py` checks this product identity. A composite remainder records an actual
Miller–Rabin compositeness witness and `proved_composite_no_factor_within_bound`.
`partially_factored_with_unresolved_parts` contains flat leaf records with these
same proofs. `complete: false` is intentional and means precisely that the displayed
prime powers are not claimed to be a complete factorization.

## Raw-root residue test

For an actual scanned `Datum`, the script reads `(p,rawRoot,translatedRoot=t)` and
uses

```text
etaRes = (t^2-k*t-2*xiD)/c1 mod p,
```

with a modular inverse, and separately checks the numerator is divisible by `c1`.
This follows the eta/theta relation; `etaRes` is computed, not invented as an extra
field of the root row. The script verifies the translated cubic root, the raw-root
model-change congruence, nonzero `c1 mod p`, and actual rawData list coordinate.
It then evaluates the same affine formula as `K28IntegralTriple.residue` for both
`x=shortZ i` and `x=shortU i`. `bothZero` is exactly two zero residues.

The scan is streamed over all 92,928 generic root Datum rows; it does not rebuild a
relation matrix. The small exceptional primes in `proof/K28Special.lean` are not
generic root Datums. In particular, factors 2, 3, 5, 7, 11, 13, 17, 19 have no
generic-root test here. Their special columns would need separate treatment.

The JSON fields `raw_covered_every_proven_factor` and
`retained_covered_every_proven_factor` are only set-cover summaries of these local
hits. `fully_*_covered_candidate` additionally requires complete rational norm
factorization. Even if such a flag were true, it would still be a **candidate
screen, not a theorem**: residues do not establish valuations or ideal equality.

## Pilot data

The recorded pilot completed in 0.860 seconds on the recorded sources. All three
rows ran to completion; none has complete ideal-norm factorization or a proved
class-membership conclusion.

| i | exact Norm(shortIdeal), obtained from the verified square | proven prime powers (the remaining factor is C below) | exact proved-composite unresolved C | generic raw Datums tested / both-zero |
|---:|---:|---|---|---:|
| 0 | 578361278226869020196257191355508239774844254478538276175910676593618542825297920000 | `2^14*3^5*5^4*7^2*11^2*13^2*17^4*19^2*137*263*643*33647` | 9869344290604588730644084195564034881130895803551 | 8 / 4 |
| 1 | 919109627202854822419957712844721281342313853144335956948324662054805564686069760000 | `2^15*3^4*5^4*7^2*11^2*13^2*17^3*19^2*41*107*311*87943*311407*327311*337301` | 75577813338732227600810482795092757 | 15 / 7 |
| 2 | 80494162415337459013449055320461921831562882223850121411270097346925758717683200000 | `2^12*3^4*5^5*7^4*11^2*13^2*17^4*19^2*31*47*503*619` | 115606988686708402782661480434857390390234372920879 | 6 / 4 |

All three displayed cofactors have explicit compositeness witness 2.
The exact signed `Norm(shortZ)` values, prime proof strings, full factor products,
and **all** nonzero as well as zero residues are in [pilot.json](pilot.json).
For convenient inspection, the pilot's both-zero rows are:

| i | p | rawColumn=retainedIndex | rawRoot | translatedRoot | etaRes | Datum |
|---:|---:|---:|---:|---:|---:|---|
| 0 | 137 | 38 | 49 | 130 | 66 | `K28R000.datum023` |
| 0 | 263 | 58 | 23 | 37 | 254 | `K28R000.datum043` |
| 0 | 643 | 127 | 276 | 274 | 440 | `K28R000.datum112` |
| 0 | 33647 | 3550 | 16455 | 10680 | 987 | `K28R017.datum135` |
| 1 | 41 | 17 | 17 | 32 | 14 | `K28R000.datum002` |
| 1 | 107 | 32 | 33 | 75 | 78 | `K28R000.datum017` |
| 1 | 311 | 68 | 243 | 160 | 124 | `K28R000.datum053` |
| 1 | 87943 | 8576 | 23653 | 34222 | 72734 | `K28R042.datum159` |
| 1 | 311407 | 26901 | 113342 | 13639 | 227956 | `K28Q023.datum284` |
| 1 | 327311 | 28206 | 303452 | 149606 | 160410 | `K28Q026.datum389` |
| 1 | 337301 | 28946 | 197881 | 287759 | 241337 | `K28Q028.datum328` |
| 2 | 31 | 16 | 3 | 7 | 8 | `K28R000.datum001` |
| 2 | 47 | 21 | 30 | 26 | 43 | `K28R000.datum006` |
| 2 | 503 | 100 | 343 | 37 | 252 | `K28R000.datum085` |
| 2 | 619 | 122 | 501 | 83 | 100 | `K28R000.datum107` |

These 15 rows all have `zResidue=uResidue=0` and verified rawData coordinates.
They do not assert `span(z,u)=rawPrime ...`; the raw ideal generally can be a proper
divisor of the pair ideal. Other Datums tested in the pilot and their nonzero
residues are retained in the JSON rather than silently discarded.

## Reproduce

Use the bundled Python, not the Windows `python` stub. Run from this directory, so
`discover.py` derives the repository root as `Path(__file__).resolve().parents[4]`.
No downloads or Python packages are needed; `-B` avoids bytecode files, and do not
use Python optimization because the checks intentionally use `assert`.

```powershell
Set-Location 'D:\Spaces\Lean\Elkies28-line1\research\elkies28-rank\generation\short-class-discovery'
$py = 'C:\Users\centa\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe'

# Bounded pilot first (the recorded run).
& $py -B .\discover.py --indices 0,1,2 --deadline-seconds 90 --out pilot.json

# All 22 only because the pilot was cheap (recorded run: 5.109 seconds).
& $py -B .\discover.py --all --deadline-seconds 120 --out all22.json

# Revalidate the artifact and regenerate the concise table.
& $py -B .\report.py --input all22.json --out SUMMARY.md
```

The two discovery commands were also executed with an outer 200,000 ms process
timeout. The JSON deadline is cooperative (checked between rows/root files and
periodically in Pollard rho), not an operating-system hard kill. Options
`--trial-limit`, `--rho-iterations`, `--skip-roots`, and `--indices` are available
for bounded variants; the defaults above are the ones used for these results.

## Precise missing Lean certificate

A direct route from this discovery to `shortIdeal i` lying in the range of
`ordinaryPi` would need all of the following formal steps (or an alternative direct
principal-ideal relation that avoids factorization):

1. Identify the underlying fractional ideal of `fractionalRoot`/`shortIdeal` with
   the coerced integral pair `I_i=Ideal.span {eval(shortZ i),eval(shortU i)}`, and
   connect the exact integral-basis determinant to the formal field/ideal norm.
   `shortIdeal_sq` already proves the principal-square identity used here.
2. For each selected actual root Datum, turn the two residue calculations into
   `eval(shortZ i) ∈ d.primeIdeal.asIdeal` and
   `eval(shortU i) ∈ d.primeIdeal.asIdeal`. This yields divisibility/membership of
   the pair ideal in that named prime, not equality with the prime.
3. Determine the valuation at every prime divisor, handle multiple primes over the
   same rational `p`, deal separately with exceptional primes, and **exclude all
   extra ideals**. Then prove a genuine ideal-product equality
   `I_i = ∏ d.primeIdeal.asIdeal ^ e_d` (with multiplicities). The unfactored C and
   zero-residue hits in this directory do not do this.
4. Rewrite each selected prime as `rawPrime rawColumn` via the checked rawData
   entry and `K28Column.ofDatum`, and then as `ordinaryPrime j` where
   `FullData.keep j = rawColumn`. Supply the exponent vector supported on those
   retained indices and prove the resulting class equality for `ordinaryPi.apply`.

Until those steps are supplied, the table is only exact external norm/factor and
local residue evidence. It does not establish class membership, non-membership,
or generation.
