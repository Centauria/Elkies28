# First retained local-square row: lead verification

## Accepted scope

`proof/K28RetainedResidueSemantics.lean` is now a whole-file Lean component.
It defines

```lean
datumAt (j : Fin 20) := K28RootDatumAdapter.toDatum (rootCertificate j)
```

and proves the actual ideal equality

```lean
K28OrdinaryPresentation.ordinaryPrime (retainedCoordinate j) =
  (datumAt j).primeIdeal
```

for each `j`, using the already audited root/datum transport. Candidate zero
is the genuine `Elkies28.K28R000.datum003`, with raw column 18, rational prime
41, and translated root zero. It is not identified using an ordinary/raw label,
an unproved `FullData.keep` identity, or numerical primality alone.

The main proved statement is

```lean
theorem candidate_localSquare_iff (i : Fin 22) :
    IsSquare (algebraMap K28Cubic.K (New.LocField
      (K28OrdinaryPresentation.ordinaryPrime (retainedCoordinate 0)))
      (shortUnit i : K28Cubic.K)) ↔ residueDetectionMatrix 0 i = 0
```

It therefore connects the first of the twenty selected retained primes to all
22 short element local-square bits. It does **not** prove the remaining 19 rows,
ordinary class-character evaluations, or ordinary modulo-square generation.

## Mathematical inputs and actual proof route

- `two_not_mem_of_ne_two` proves the required odd-place condition using the
  actual `LiesOver` ideal and integer divisibility. The explicit
  `(d.rationalPrime : ℤ) ∣ (2 : ℤ)` normalization is relevant.
- `candidate_prime_absNorm` and `candidate_prime_inertiaDeg` prove from the
  actual prime identity that the chosen ideal has norm 41 and inertia degree 1.
- `candidate_eta_root` checks the concrete `ZMod 41` equation with
  `decide+kernel`. The residue formula uses the actual integral-triple basis
  `1, theta, eta` and `residueMap_eval`, not an assumed coefficient identity.
- `candidate_residue` and `candidate_residue_ne_zero` explicitly verify all 22
  residues through the genuine datum residue map.
- The finite-field quadratic-character computations use
  `K28ZModBinaryPower.quadraticChar_eq_of_stagedPow` and literal binary-power
  certificates. The required `Fact (Nat.Prime 41)` instance is established
  before theorem statements that need `Field (ZMod 41)`; putting it only inside
  a later proof block did not suffice.
- The main local-square step uses the fully qualified
  `K28RetainedResidueLocalSquare.Datum.isSquare_residue_iff_isSquare_algebraMap`.
  Dot notation would incorrectly search the unrelated `K28RootDatum.Datum`
  namespace. The proof keeps the required `K → New.LocField v` composite map
  rather than rewriting the goal into an integer-ring direct-map form that does
  not match this theorem.

There is no `sorry`, `admit`, new axiom, `native_decide`, or changed ordinary
curve/rank object. Field units `shortUnit i : Kˣ` are not silently promoted to
algebraic-ring units, and no positivity or ordinary-character-support condition
has been invented for them.

## Verification

After deleting only a redundant `change`, the final source SHA256 is
`3D5C93D7D1976EA4016E30F57917106D636475A0B02E76F06E2069B886C58D48`.
The registered command

```text
lake build K28RetainedResidueSemantics:leanArts
```

returned 0 in 30840.6864 ms, ending with `Build completed successfully`.
The actual signature is visible at `registered.stdout.log:318504-318507`.
The eleven assertions at `:318508-318518`, including
`candidate_localSquare_iff`, all use exactly
`[propext, Classical.choice, Quot.sound]`.

The first bounded subagent failed its attempts; its budget-exhausted report and
logs are historical diagnostics, not the accepted state. The lead repaired the
integer divisibility, pre-statement field instance, namespace and embedding
orientation, and separately repeated the full registered build. That process
does not promote the failed subagent report to evidence of Lean success.

Compiler transcripts, probes and replay `.txt` files remain local and are not
staged by this component. In particular, the build's dependency replay count
is not a claim that 440 arithmetic cases have all been proved.

## Remaining gap

This is a local-square result for the short elements themselves. To use it as a
matrix of ordinary characters, one still needs genuine supported ordinary
quadratic characters associated to those field units, with positivity,
odd/finite valuation and S-local-square evidence, or another proved connection
to the ordinary class groups. The remaining 19 selected prime rows also need
their independent arithmetic certificates.

Neither ordinary retained generation, correction-class coverage, δ=0,
the complete non-scalar row interval, nor the original rank=28 theorem is
asserted by this finite local-square component.
