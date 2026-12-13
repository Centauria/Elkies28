# Ordinary quadratic class characters: local squares

## Result

`proof/K28QuadraticLocalSquare.lean` proves the requested odd-prime theorem
`K28Backward.isSquare_loc_of_classCharacter_prime_trivial` with the original
conclusion

```lean
IsSquare (algebraMap K (New.LocField v) a.val)
```

and no local-square or Frobenius-evaluation assumption. The hypotheses are
exactly quadraticity of the ordinary ideal-class character, its Kummer radical
identity and maximality, oddness of the finite place, and triviality at the
prime's class.

The proof uses only the established ordinary Kummer dictionaries:

1. `exists_isFrob_localArtin_eq_inv` sends the local uniformizer to inverse
   Frobenius, and `galoisHomOfClassCharacter_apply` evaluates the global class
   character on this idele.
2. Quadraticity removes the inverse. Thus `hv : κ v.classGroupMk = 1` makes
   the local Kummer character trivial on the uniformizer after rewriting by
   `galoisQZOfClassCharacter_eq_quadQZChar hκ2 hα hαtop`.
3. `even_valuation_of_classCharacter hκ2 hα hαtop h2` supplies even valuation,
   and `New.hilbertSymbol_uniformizer_eq_one_iff h2` converts local Artin
   triviality, through `New.hilbertSymbol_eq_one_iff`, to the desired square.

## Verification

Both complete checks were run individually from
`D:\Spaces\Lean\Elkies28-line1`, each as a single `lake env lean` job with
explicit `.olean` and `.ilean` outputs. The successful command was

```powershell
lake env lean `
  -o "D:\Spaces\Lean\Elkies28-line1\research\elkies28-rank\generation\quadratic-local-square\K28QuadraticLocalSquare.olean" `
  -i "D:\Spaces\Lean\Elkies28-line1\research\elkies28-rank\generation\quadratic-local-square\K28QuadraticLocalSquare.ilean" `
  "D:\Spaces\Lean\Elkies28-line1\proof\K28QuadraticLocalSquare.lean"
```

Its output was captured in `attempt-2.log`; it exited successfully and printed

```text
axioms ok: K28Backward.isSquare_loc_of_classCharacter_prime_trivial uses [propext, Classical.choice, Quot.sound]
```

The successful artifacts are `K28QuadraticLocalSquare.olean` (196696 bytes)
and `K28QuadraticLocalSquare.ilean` (12366 bytes). The failed first attempt is
preserved in `attempt-1.log`; its only source error was qualifying
`abelianLift` as `New.abelianLift` instead of `New.QZChar.abelianLift`.
There is no `sorry`, `admit`, new axiom, or `native_decide` in the proof.

The lead independently registered `K28QuadraticLocalSquare` and successfully
replayed `lake build K28QuadraticLocalSquare:leanArts`. The module itself was
built in 15 seconds; total replay time was 27298 ms. Its output includes
`Build completed successfully (29591 jobs)` and the same strict standard-three
axiom result. The immutable reviewed source SHA-256 is
`490FDC513A0E913E422CC1932FE04F06973B9453DAFDFD5C5BAF50D6B92EB0D7`.
The local build transcript and result receipt remain local, rather than being
committed as replay text files.

## Scope: arbitrary finite places

No all-finite-place extension is asserted. The final step specifically uses
the odd-place equivalence between triviality of the uniformizer Hilbert symbol
and completed squareness, together with the odd-place even-valuation theorem.
Source inspection did not find a general finite-place theorem converting
local Artin/Frobenius triviality directly to `IsSquare` in `LocField`.

For `2 ∈ v.asIdeal`, the needed additional mathematical interface is a local
splitting/norm-group criterion: triviality of the Kummer character on the
local Artin map (including inertia and a uniformizer) must imply the whole
decomposition group fixes the square root, and splitting of that quadratic
extension must yield a square in the completion. A wild-unramified or
local-norm theorem of this form would remove `h2`; it was not available in the
inspected library, so no unsupported closed claim was added. Work in this
directory establishes no modulo-square generation or rank-28 statement.
