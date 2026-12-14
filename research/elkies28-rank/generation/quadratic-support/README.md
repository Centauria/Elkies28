# Quadratic support: local converse and all-place parity

## Scope and status

Target: prove the genuine inertia converse for `New.inertiaGroup_le_ker_quadQZChar`, for an arbitrary place `A` above an odd finite place, and then derive the ordinary ideal-class-character statement from the verified Kummer identity. No registry/import changes or existing-source edits are made here.

Source: `proof/K28QuadraticSupport.lean`.

The proof uses the existing tame-inertia transitivity theorem
`New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`
(`proof/Lib/ClassField/Places/TameInertia.lean:179`). For odd `log (v a)`, write it as `2*k+1`, set `u=a*π^(2*k+2)` and `β=r*π^(k+1)`, with `r^2=a`. Then `u` is itself a uniformizer and `β^2=u`. Inertia transitivity on the local decomposition-field local Galois datum sends `β` to `-β`, whereas kernel membership fixes `r` and hence `β`. Since `Ω` has characteristic zero and `β≠0`, this is a contradiction.

Using an arbitrary uniformizer `u` (rather than trying to force `β^2=π`) is essential: the parity hypothesis concerns valuations, so it does not make the original unit part trivial.

## Attempt 1 (rejected)

`lake env lean proof/K28QuadraticSupport.lean -o proof/K28QuadraticSupport.olean -i proof/K28QuadraticSupport.ilean` returned 1; see `attempt1.log`. The initial exponent signs incorrectly normalized an odd valuation (`u=a*π^(-2*k)` left residual exponent `1+4*k` instead of `-1`). Two API errors were independent elaboration issues: the scalar-tower rewrite needed the fully qualified `IsScalarTower.algebraMap_apply`, and inertia transitivity has the uniformizer argument before its positivity argument. No valid `.olean` or `.ilean` was claimed.

## Attempt 2 (rejected)

`lake env lean proof/K28QuadraticSupport.lean -o proof/K28QuadraticSupport.olean -i proof/K28QuadraticSupport.ilean` returned 1; see `attempt2.log`. The attempted `u=a*π^(2*k)` gave exponent `1`, not the uniformizer exponent `-1`. This follows from `WithZero.log_exp`/`WithZero.exp_log` (`Mathlib/Algebra/GroupWithZero/WithZero.lean:414-415`). The scalar tower `simp` also hit maximum recursion, the local element had to be coerced to a global algebra equivalence, and `CharZero.neg_eq_self_iff` needed `.mp h_eq`, whose result is consumed by `hβ_ne`, rather than `.mpr hβ_ne`. The axiom assertions rejected `sorryAx`; no successful compilation was claimed.

## Attempt 3 (main-authorized replay, rejected on one residual coercion)

`lake env lean proof/K28QuadraticSupport.lean -o proof/K28QuadraticSupport.olean -i proof/K28QuadraticSupport.ilean` returned 1; see `attempt3.log`. The repaired source uses `u=a*π^(2*k+2)`, `β=r*π^(k+1)`, an explicit `huF_val` scalar-tower rewriting step, a local-to-global coercion on `g`, and `hβ_ne (CharZero.neg_eq_self_iff.mp ...)`. All of these, including `New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq`, elaborated successfully. The only proof error was the residual coercion mismatch in the action on `r`: the target displayed `↑g r`, whereas `hg_r` still displayed `↑g • r`.

Immediately after this replay, `change (g : Gal(New.Ω/K)) r = r at hg_r` was inserted before that rewrite. Per the authorized replay limit, **this one-line coercion repair has not been independently replayed**. No theorem here is claimed locally green, and failed-build `.olean`/`.ilean` outputs must not be treated as receipts. Main should replay the exact current file and allow the explicit axiom assertions to decide acceptance.

## Lead validation of the final repair

The final source (99 lines) was reviewed and built by the lead using the
registered `lake build K28QuadraticSupport:leanArts`. It returned zero in
30806 ms, ending `Build completed successfully (29589 jobs)`. Its source hash
is `4CABCE5DC2EF3539FC53589D16FEE8D05F9271D513FB2DA92A65F3E8146CF775`.

The two genuinely exported theorems are
`K28Backward.even_valuation_of_quadQZChar_inertia_le` and
`K28Backward.even_valuation_of_classCharacter`. Both print the intended actual
odd-place statements and pass strict `assert_axioms_only` using exactly
`propext`, `Classical.choice`, and `Quot.sound`. Thus the residual coercion
repair is now verified; the above failure logs are only historical attempts.
The final build transcript is `lead-registered.stdout.log`.

The result says nothing beyond its precise local support conclusion. In
particular it does not assert S-unit membership, principality of the correction
ideal, ordinary class generation, or rank=28.

## Lead strengthening to all finite places

The old auxiliary `h2` assumption is not used by the inertia-transitivity proof.
It has therefore been removed from that helper, rather than supplying any
fictitious non-divisibility witness at dyadic places. The genuine full
`galoisQZOfClassCharacter_eq_quadQZChar` identity is used explicitly before
applying `galoisQZOfClassCharacter_inertia`.

The new exported theorem is
`K28Backward.even_valuation_of_classCharacter_all_places`: the radicand has even
logarithmic valuation at every finite place. The old odd-place corollary is kept
for API compatibility. This does not construct the half-ideal or assert that it
is principal; the class correction remains genuine.

The lead direct repair returned `EVERYWHERE_SUPPORT_REPAIR_RC=0` in 14039.7388 ms,
with three standard-three-only axiom assertions. The registered build of both
`K28QuadraticSupport:leanArts` and the actual `K28LocalizedKummerTriviality`
consumer returned `EVERYWHERE_AND_CONSUMER_RC=0` in 84142.4253 ms, source SHA256
`420A771A7492B330200E10FD0DC187A9933E404D690154618C866BD0A73BE6AB`.
The first strengthening attempt forgot to rewrite the inertia proof through the
full character identity and correctly failed its last axiom assertion; that
failure was fixed before acceptance. No replay `.txt`, large dependency
transcript, or compiled artifact is proposed for this documentation commit.
