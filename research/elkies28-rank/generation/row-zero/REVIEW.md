# First complete non-scalar localized row

`proof/K28LocalizedFirstNonScalarRow.lean` proves, for the original `a0=-14793034398038`, `b0=3` and every real small-localized square-class character,

```text
Amod.mulVec (characterEvaluation χ) (0 : Fin 149155) = 0.
```

The proof uses the signed raw coefficients, all nine vanishing small-prime terms, twelve actual datum/principal valuation atoms and real outside-prime cancellation. It does not assume global raw-prime injectivity or that an ordinary integral row is zero.

`proof/K28LocalizedFirstNonScalarRowSupport.lean` exports the raw/retained lookup, signed support evaluation and the local twelve-prime injectivity theorem. `proof/K28FirstRowRaw.lean` is the independently committed raw-sum component.

## Lead verification

- `lake build K28LocalizedFirstNonScalarRow:leanArts` returned `FIRST_ROW_LEAD_RC=0` in 184712 ms. Before/after proof-source SHA-256 was unchanged: `09F19330D3B3065F9D3DE853E5E03F3E2AB27B0C68B4D3D39D255C2BEFB0211C`. This Lake run used the established dependency artifact cache; it is not represented as a fresh rebuild of the entire dependency graph.
- The concrete declaration-level output and standard-three-axiom checks are retained in `first-row-composed-compile-03.log`.
- Independently importing the helper in `SupportLeadAudit.lean` returned `SUPPORT_AUDIT_RC=0`; its eight `assert_axioms_only` checks are in `support-lead-audit.stdout.log`.
- The large dependency replay stdout `lead-build.stdout.log` is deliberately not a submitted proof log. The short declaration/axiom output above is the useful reproducible checkpoint.

This is one complete localized row, not completion of all certified rows, modulo-square generation, or `rank_elkies28`.
