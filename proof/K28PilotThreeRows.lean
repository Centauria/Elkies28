import K28PilotLocalizedRows
import K28LocalizedNextRow
import K28Audit.AxiomCheck

/-! # Three concrete rows in the actual certified source family

Exactly three selected Krylov indices are collected here.  This is not a
universal source-row-family relation and asserts no class generation.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28PilotThreeRows
noncomputable section
open scoped Classical

open Elkies28.K28LocalizedMod2Characters Elkies28.K28TwoLocal
open Elkies28.K28CertifiedRowKernel Elkies28.K28PilotLocalizedRows

/-- Literal indices of the three independently validated arithmetic pilots. -/
def pilotThreePositions : Fin 3 → Fin 92618 := ![11730, 57766, 4720]

/-- Each member of this explicit three-element indexed family satisfies the
real localized mod-two row equation.  No other Krylov row is covered. -/
theorem localizedRows_at_pilotThreePositions (χ : Character) (j : Fin 3) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotThreePositions j)) = 0 := by
  fin_cases j
  · exact localizedRowZero_at_certifiedIndex χ
  · exact localizedRowOne_at_certifiedIndex χ
  · exact Elkies28.K28LocalizedNextRow.localizedNextRow_at_certifiedIndex χ

#print sig localizedRows_at_pilotThreePositions
assert_axioms_only localizedRows_at_pilotThreePositions

end
end Elkies28.K28PilotThreeRows
