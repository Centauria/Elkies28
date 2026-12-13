# Uniform raw-CSR principal relations

## Attained interface

`proof/K28UniformCSRPrincipalRelations.lean` proves a generic relation directly
for decoded raw CSR coordinates, without retained-coordinate enumeration and
without injectivity of the selected actual primes.

The main theorem is

```lean
Amod_mulVec_characterEvaluation_of_rootCert_mapDomain
```

It concludes, for every compact root character,

```lean
Amod.mulVec (characterEvaluation χ) i = 0
```

from the following explicit inputs:

* the actual norm identity and `a,b` raw root data, all `hb`/`hr` atoms, and the
  rational-prime norm cover;
* `hprime : rawPrime (cert j).original = primeOfCert (cert j)` for each selected
  root certificate;
* injectivity of `cert.original` (**coordinates only**, needed to reindex the raw
  CSR sum);
* exact decoded CSR entries;
* fibre parity
  `e v mod 2 = (finiteExponents selectedPrime selectedCoefficients v) mod 2`;
* genuine `SmallRawCoordinate` evidence for every nonzero unselected decoded raw
  coordinate.

There are no assumptions on injectivity of `primeOfCert ∘ cert` or `rawPrime`.
`finiteExponents` is `Finsupp.mapDomain`, so all signed integer coefficients in
an equal-prime fibre are added before reduction modulo two. Per-index parity is
not sufficient without injectivity, while this aggregate parity is sufficient.
No deleted raw entry is set to zero: actual decoded zero entries vanish by their
coefficient, and every nonzero unselected entry must satisfy `hsmall`.

Additional proved lemmas are:

* `below_rawPrime`, identifying the rational prime below a raw prime with the
  actual raw column's rational-prime field;
* `rawPrincipalExponents_rawPrime_of_rootCert`, the exact raw-coordinate norm
  factorization formula after `hprime`, `hb`, and `hr`;
* `eq_primeOfCert_of_scaledRaw_mem`, Kummer uniqueness directly from scaledRaw
  ideal membership and a root certificate, with no `Datum` enumeration;
* `outside_cancellation_of_rootCert_prime_cover`, deriving outside-prime
  cancellation from `SmallNine`, the norm cover, root congruences, and the c1
  valuation atoms;
* `row_relation_of_principal_mapDomain_modTwo`, the noninjective generic
  principal relation using aggregate `finiteExponents` parity;
* `decoded_raw_character_sum_zero_of_rootCert_mapDomain`, the raw decoded-sum
  statement.

## What the raw data cannot provide automatically

`RootCert.original` is only an index. `rawPrime_of_mem` identifies a raw prime
with the prime already stored in a `Column`; `Column` carries no raw-root field.
`rawCert92928_original` gives actual raw-coordinate placement and
`rawOriginal92928_injective` gives coordinate injectivity, but neither proves a
link from compact `primeOfCert` to ordinary `rawPrime`. Raw cubic-root
congruence alone does not select among multiple primes over the same rational
prime. Thus `hprime` is retained rather than hidden: to discharge it from the
current raw data one still needs the actual `ofDatum` membership/getElem
identification (and then `primeOfCert_certOfDatum`), or an equivalent actual
column equality.

The valuation reduction is otherwise direct: at a certified root,
`rawPrincipalExponents_primeOfCert_eq_norm_factorization` uses the exact two norm
bounds plus `count_c1Unit_primeOfCert = 0`. The new raw-coordinate theorem is a
proved one-step application after `hprime`, not a separate normalization claim.

No actual row 89675 certificate was repeated or added: the complete representative
already exists in `proof/K28ResidualRow89675.lean`. Lead still needs to replay
this new interface independently.

## Build receipt

Exactly two complete `lake env lean proof/K28UniformCSRPrincipalRelations.lean
-j1 -o .lake/build/lib/lean/K28UniformCSRPrincipalRelations.olean` runs were
used, each with a 15-minute tool budget and actual OLEans.

* `build-01.log`: return code 1. Two location-specific proof errors were found:
  a missing `.symm` at line 114 for the range witness orientation, and the
  nonexistent `Finsupp.not_mem_support_iff.mp` at line 148 (as then numbered).
  Those declarations consequently generated downstream `sorryAx` audit failures
  in that failed run; it is not a valid build receipt.
* `build-02.log`: return code 0 after reversing that equality and proving zero
  outside support via `Finsupp.mem_support_iff.mpr`. This is the whole-file RC.
  All seven exported theorems pass `assert_axioms_only`, with only
  `[propext, Classical.choice, Quot.sound]` reported. One nonsemantic linter
  warning remains for unused `hp` in `eq_primeOfCert_of_scaledRaw_mem`.

No shared proof source, generated data, lake metadata, RouteA file, or file
outside the delegated proof/research paths was edited.

## Lead review and independent replay

The lead read the complete production file and independently compiled all 276
lines. The whole-file replay returned **RC 0** in **20236 ms**, with unchanged
source SHA-256
`BF01FC7E39192946133E45B568CA077693A45110263953BCD78551C5CAE73703`.
The exact output is preserved in `lead-replay.stdout.log` and the process/hash
receipt in `lead-replay-result.txt`.

All seven exact signatures and strict axiom assertions were inspected. Each
one uses only `[propext, Classical.choice, Quot.sound]`; the sole observation
is the previously documented harmless unused-argument linter warning. The sole
remaining numerical/data burden is genuine valuation/support evidence, not a
renamed assumption of universal row vanishing or module generation.

In particular, no automatic conclusion from individual raw-prime coefficients
was added while integrating the duplicate-prime support. `mapDomain` adds the
integer coefficients over a fibre before reduction modulo 2. Exact equality
of each indexed coefficient to the raw principal valuation does not by itself
imply the desired aggregate parity in a nontrivial fibre. The retained
`hparity` is therefore mathematically substantive and handles precisely this
issue, rather than silently treating different raw coordinates as different
actual primes.

The registered build log and compact receipt are recorded separately, with
provenance referred to the same production source hash. The registry entry was
added by the lead; the delegated proof file itself was not modified.

Actual `lake build K28UniformCSRPrincipalRelations:leanArts` returned **RC 0**
in **31353 ms**, source hash unchanged. The receipt is
`registered-build.result.txt`; its named output contains all seven strict
standard-three-axiom checks and ends in a successful build. The complete
multi-hundred-thousand-line dependency transcript remains untracked.
