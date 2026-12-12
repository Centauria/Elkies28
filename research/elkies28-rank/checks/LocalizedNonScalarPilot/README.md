# Localized row-0 prime certificate (B4 pilot)

## Lean-accepted result

`proof/K28LocalizedNonScalarPilot.lean` proves, for the historical row-0 data
`a=-14793034398038`, `b=3`, at the **actual** maximal-order prime

```text
primeOfCert (cert01792 110)   -- p=16607, raw root r=6359
```

all of the following:

1. at every height-one prime, including `p | c1`,
   `rawPrincipalExponents = scaledRawExponents - count(span(c1Unit))`;
2. the raw principal exponent at this `primeOfCert` is `1`;
3. the scaled raw exponent is `1`, and the principal-ideal count of `c1Unit`
   at that same prime is `0`;
4. `cert01792 110` has zero-based `original = 1917`;
5. the local raw-table row at genuine original column `1917` is exactly the
   ideal `primeOfCert row0_p16607_cert`;
6. consequently the raw principal exponent is `1` at
   `rawPrime (1917 : Fin 92945)`;
7. the actual zero-based retained identity at this point is
   `FullData.keep (1917 : Fin 92638) = (1917 : Fin 92945)`;
8. `ordinaryPrime (1917 : Fin 92638) = primeOfCert row0_p16607_cert`,
   and its raw principal exponent is `1`;
9. the genuine signed matrix entry at retained coordinate 1917 is
   `FullData.A.row (0 : Fin 149155) (1917 : Fin 92638) = (1 : ℤ)`.

The new route uses `row0_datum102_mem_c009` at C009 zero-based leaf position
117, the explicit membership path through T00N001, T01N000, and T02N000
(same pattern as the accepted `ScalarRows/H003.lean:1380-1396`), and
`rawPrime_ofDatum_of_mem`. Ideal equality uses the existing
`primeOfCert_certOfDatum`, whose proof identifies both constructions by their
span presentations via `Datum.primeIdeal_eq_span`. In general no retained keep
index is inferred from the original index: the accepted pointwise keep equality
was separately checked against the literal `FullData` payload.

The two rational-prime divisibilities proving the scaled exponent are checked
against the exact integer norm formula, not against the TSV's evaluation.
The proof uses `K28LinearFactorNorm.norm_sub_mul_theta` and
`K28ValuationAtoms.{raw,scaled}RawExponents_primeOfCert_of_norm`.

## Exact audit

Command, from `D:\Spaces\Lean\Elkies28-line1`:

```text
lake env lean proof/K28LocalizedNonScalarPilot.lean -j 1
```

The final transport compilation, `lean-transport.log`, has literal Lean exit
code **0** (`LEAN_RAW_EXIT=0`). It prints and strictly audits both
`row0_cert_rawPrime` and `row0_raw_at_actual_rawPrime`. Both use only
`propext, Classical.choice, Quot.sound`; neither has `sorryAx`. The four
`assert_axioms_only` commands all report `axioms ok` for the two new results
as well as the two old valuation results.
No `sorry` or new axiom is present. The module is registered in the lakefile;
this command additionally checks the entire file directly from source imports.
A separate literal kernel check has the negative result
`row0_keep_1600_ne_1917 : FullData.keep 1600 ≠ 1917`; its strict audit passes
in `lean-retained.log` with literal `LEAN_RETAINED_EXIT=0` and axioms only
`propext, Quot.sound`. The positive target was actually tested and was proved
false, not assumed. The corrected actual target is proved in the final whole-file
`lean-ordinary1917.log`, with actual `LEAN_ORDINARY1917_EXIT=0`:
`row0_keep_1917`, `row0_ordinaryPrime_cert`, and `row0_matrix_entry` all pass
and have `axioms ok` from `assert_axioms_only`. The two pointwise keep/matrix
facts use only `propext, Quot.sound`; the ideal transport and raw exponent
`row0_raw_at_ordinaryPrime` additionally use `Classical.choice`. Thus `rawPrime
1917` is **not** retained coordinate 1600, but it **is** retained coordinate
1917. No full row relation is asserted.
Before the final raw route, rejected exploratory append paths were not
accepted as evidence; only the final successful H003-style path is claimed.
The file has no added retained-semantics import and does not require the full
matrix all-entry/order audits.
Never confuse the Tee-Object wrapper's status with the embedded Lean exit code.

## Honest remaining classification for a full local row-0 relation

The following data was externally discovered and is **not claimed as new Lean
proof**, except for the single `p=16607` theorem above:

- Positive ordinary generic exponents occur at
  `((p, root ordinal), raw index, raw root) =`
  `((619,3),121,116), ((2203,1),331,1353), ((7193,3),928,7138),
  ((7283,2),933,1429), ((8747,1),1090,5441), ((16607,1),1917,6359),
  ((25153,1),2779,23980), ((112663,1),10643,77493)`, all exponent `1`.
- Farther norm factors `p=256181,277883,385141,570233` have selected positive
  exponent `1`; their exact certificate/retained-coordinate pairing remains
  open in this pilot (indices `9346,9299,9454,8602` are dropped coordinates).
- Special rational-prime `19` fibre has raw signed exponent `-1` at `(19,1)`.
  Its scaled valuation lies at the other branch of the fibre; recover the
  actual ramified branch exponent using `K28Nineteen.simple_ramification`
  (`e=1`), `ramified_ramification` (`e=2`), and `primesOver_eq_pair` before
  attaching a principal-relation coordinate. The raw exponent is signed and
  is **not** the norm-adic valuation by itself.
- The remaining signed contributions are exactly the eight negative external
  row entries `(2,1):1, (2,2):-10, (5,1):1, (5,2):-3, (7,1):-2,
  (11,1):-1, (13,1):-2, (17,2):-2` together with `(19,1):-1`.
  Their genuinely missing last relation is at the **nondeleted `2 j2`**:
  the scaled object has valuation `20` there while the `c1` polar denominator
  has multiplicity `10`, yielding the external raw signed `-10`. This dyadic
  fibre needs the exact `K28Nineteen`-style classification/identification for
  `K28Special.Two.thetaAddOnePrime` versus `RamifiedTwoRepair.ramifiedTwo`;
  no equality of those candidates is assumed here. At simple fibres the
  integer-norm divisibility certificates still need to be instantiated, and
  their relation transport to `ordinaryPrime` proved.

To conclude `ordinaryPi (FullData.A 0) = 0` one must additionally establish the
complete `rawPrincipalExponents = finiteExponents` equality (including all
other-fibre zero coordinates and injective label/transport bookkeeping). The
existing bridge `ordinaryPi_eq_zero_of_principalExponents_eq` can then finish
the class sum. **No complete row-0 `ordinaryPi` equality is claimed here.**
Likewise no GF(2) rank, whole non-scalar generation, complete `p | c1` fibre
classification, or all-149155 assertion was made by this pilot.

## Artifacts

- `proof/K28LocalizedNonScalarPilot.lean`: final strict certificate.
- `lean-ordinary1917.log`: final complete pilot, actual retained-column/single
  matrix-entry checks, all strict axiom guards, and `LEAN_ORDINARY1917_EXIT=0`.
- `lean-transport.log`: earlier complete pilot and real raw-column audit.
- `lean-final.log`: earlier complete valuation-only baseline exit/axiom audit.
- `compact-audit.json`, `compact-audit.log`: external certificate scan.
- `datum-map.json`, `datum-map.log`: external ordinary root/producer lookup,
  including the `1917 / K28R009.datum102 / r=6359 / t=6588` selection.
- `discovery.json`: external row-0 norm factorization/Tsv snapshot only.
