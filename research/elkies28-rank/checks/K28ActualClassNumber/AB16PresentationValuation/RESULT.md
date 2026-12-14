# AB16: exact two-adic valuation of the actual presented quotient

## Exact statements

The module `proof/K28AB16PresentationValuation.lean` proves:

```lean
theorem presented_card_factorization_two :
    (Nat.card Presented).factorization 2 = 20

theorem presented_card_two_pow_dvd :
    2 ^ 20 ∣ Nat.card Presented

theorem presented_card_not_two_pow_succ_dvd :
    ¬ 2 ^ 21 ∣ Nat.card Presented

theorem presented_card_eq_two_pow_twenty_of_lt_two_pow_succ
    (hlt : Nat.card Presented < 2 ^ 21) :
    Nat.card Presented = 2 ^ 20

theorem presented_card_lt_two_pow_succ_iff :
    Nat.card Presented < 2 ^ 21 ↔ Nat.card Presented = 2 ^ 20
```

These statements are unconditional: they require no `hrows`, `hgen`, `hpi`,
minor bound, or determinant certificate.

## Mechanism

AB12 gives `Nat.card Presented = 2^20 * m` with `m` odd.  Since `m` is odd,
`m.factorization 2 = 0`, while `(2^20).factorization 2 = 20`; multiplicativity
of `Nat.factorization` gives the exact valuation.  Divisibility and
non-divisibility by `2^20` and `2^21` follow from
`Nat.prime_two.pow_dvd_iff_le_factorization`.  For the upper-bound
equivalence, write `Nat.card Presented = 2^20 * m`; if it is below `2^21`,
then `m > 0` and `m < 2`, hence `m = 1`.

## Verification

- Fresh source elaboration: `.scratch/k28-ab16-build-02`, return code 0,
  peak job bytes `14,718,246,912`, elapsed `28.408 s`.
- Independent audit:
  `research/elkies28-rank/checks/K28ActualClassNumber/AB16PresentationValuation/Audit.lean`.
- Raw `#print axioms` and `assert_axioms_only` show only `propext`,
  `Classical.choice`, `Quot.sound`.

## Cache boundary

The AB16 source was elaborated fresh; imports came from the AB12/AB11/AB10/
AB6/AB5/AB4/AB3/AB2 replay caches, the historical literal-fresh and
four-assembly split caches, and the base `.lake` build.  This is not a cold
build.

## Impact and limits

AB16 fixes the full two-primary contribution to `Nat.card Presented`
unconditionally, and shows that the remaining global-index gap is exactly the
odd factor (equivalently the upper bound `Nat.card Presented < 2^21`).  It
does not prove that upper bound or the exact odd factor, so A6 remains open.
