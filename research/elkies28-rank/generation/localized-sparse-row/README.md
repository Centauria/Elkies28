# Localized sparse-row certificate

Lean source: `proof/K28LocalizedSparseRow.lean`.

## Mathematical route

The theorem `Amod_mulVec_characterEvaluation_of_decoded_sparse_row` consumes an actual decoded signed-CSR row `es`, finite selected datums and retained coordinates, exact scaled-principal-ideal norm data, actual selected prime equalities, finite selected-prime injectivity, and raw-principal exponent data. It concludes

`∀ χ : Character, K28TwoLocal.Amod.mulVec (characterEvaluation χ) i = 0`.

It does **not** assume or conclude an ordinary integer relation. The genuine class-sum zero-extension identity is evaluated through `χ ∘ modTwoQuot ∘ ordinaryToSmall`, then combined with `row_relation_of_principal_modTwo`.

The full raw decoded sum uses `keep ∘ retained` only for selected coordinates. Coordinate injectivity of this finite family follows from selected height-one prime injectivity. Every other coordinate with nonzero `lookup es c.val` must supply `p.Prime`, `below (rawPrime c) = p`, and a nine-small-prime disjunction. Such a term is killed by real small-place transport; merely being deleted by `keep` is not used as a vanishing argument.

`outside_cancellation_of_prime_cover_with_small` extends the outside interface to norm covers containing any of 2, 3, 5, 7, 11, 13, 17, 19, 48463, rather than only factors of `c1`.

## Required per-row arithmetic inputs

1. Raw integers `a,b`, `hab`, exact `Ideal.span {scaledRaw a b}.absNorm = N`.
2. Finite `datum`, `retained`, actual `ordinaryPrime (retained j) = (datum j).primeIdeal`, and injectivity of that selected prime family.
3. Actual scaled membership at every selected datum and `¬ (datum_j.rationalPrime : ℤ) ∣ b`. Membership can be generated with `scaledRaw_mem_datum_of_norm_dvd` from the datum root/column facts and algebraic norm divisibility.
4. A prime cover `p.Prime → p ∣ N → SmallNine p ∨ ∃ j, p = (datum j).rationalPrime` from a literal norm factorization.
5. Actual decode equality for row `i`.
6. For each selected coordinate, the integer equality `lookup es (FullData.keep (retained j)).val = rawPrincipalExponents a b hab (datum j).primeIdeal`.
7. For every nonzero decoded coordinate outside selected `keep ∘ retained`, an actual raw-prime below-prime and nine-small certificate. This includes genuinely nonzero deleted terms.

Unique-column decoding can help generate these facts, but is not smuggled in as a substitute for coefficient or ideal equalities. Global `rawPrime`/`ordinaryPrime` injectivity, ordinary integer-kernel exactness, complete presentations, GRH, and mod-two generation are absent.

## Build evidence

At most two whole-file attempts are allowed. Attempt 1 uses an explicit output:

`lake env lean -j1 -o .lake/build/lib/lean/K28LocalizedSparseRow.olean proof/K28LocalizedSparseRow.lean`.

The exact source, complete merged output, and return code of each attempt are retained beside this README. No build success is inferred from file existence.

### Attempt 1 outcome

Attempt 1 crashed with Windows stack-overflow exit `3221226505` (recorded by PowerShell in signed form as `-1073740791`). Its log contains only `Stack overflow detected. Aborting.`; no Lean source diagnostic, signature check, or axiom assertion completed. No `.lake/build/lib/lean/K28LocalizedSparseRow.olean` was produced. Attempt 2 omits code generation and lowers `maxRecDepth` to 100000 to isolate whole-file elaboration, without changing the mathematical declarations.

### Attempt 2 outcome and post-build status

Attempt 2 returned RC 1 with two source errors:

- At line 171, `exact (hsum.trans hselected)` reached the lowered recursion cap during final unification.
- At line 205, `rw [hdecode]` did not unfold the `raw ... .row` expression by itself.

The nine-small outside theorem, zero-extension evaluator, and finite-sum reindexer passed `assert_axioms_only` with exactly `propext`, `Classical.choice`, and `Quot.sound`. The two decoded/endpoint declarations were rejected only after error-generated `sorryAx` appeared; this is not a written axiom or a successful audit.

The source has two proof-only repairs after those attempts: an explicit `Int.cast_smul_eq_zsmul (ZMod 2)` conversion at each finite-sum term, and an explicit `rfl` intermediate expanding `raw ... .row` to `lookup (decode ...)` before rewriting `hdecode`. The lead independently replayed the complete repaired file at `-j1`, with explicit `.olean` and `.ilean` output. The current actual result is `SPARSE_EXPLICIT_RC=0` in `lead-replay-result.txt`. `lead-replay.stdout.log` prints the real theorem signatures and passes all six strict `assert_axioms_only` checks, including both decoded-row endpoints, using exactly `propext`, `Classical.choice`, and `Quot.sound`.

This validates the general construction only. It does not supply any per-row certificate beyond the separately audited first non-scalar row, and does not prove ordinary square generation or the original rank theorem.
