import K28LocalizedFirstNonScalarRow
import K28LocalizedRowOne
import K28PilotCertifiedRowIndices
import K28Audit.AxiomCheck

/-! # Two concrete localized rows in the certified source family

These statements place the proved source-row-0 and source-row-1 equations at
actual Krylov indices.  The family `pilotPositions` contains exactly these two
positions.  This is not a proof of the full family required by
`K28CertifiedLocalizedRowEndpoint`, nor a claim of ordinary square generation.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28PilotLocalizedRows
noncomputable section
open scoped Classical

open Elkies28.K28LocalizedMod2Characters Elkies28.K28TwoLocal
open Elkies28.K28CertifiedRowKernel Elkies28.K28PilotIndices

/-- The proved matrix row zero, at its actual Krylov position. -/
theorem localizedRowZero_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (11730 : Fin 92618)) = 0 := by
  rw [certifiedRow_11730]
  exact Elkies28.K28LocalizedFirstNonScalarRow.firstNonScalarLocalizedRow χ

/-- The proved matrix row one, at its actual (not raw=retained) Krylov
position. -/
theorem localizedRowOne_at_certifiedIndex (χ : Character) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (57766 : Fin 92618)) = 0 := by
  rw [certifiedRow_57766]
  exact Elkies28.K28LocalizedRowOne.localizedRowOne χ

/-- The two verified pilot indices, distinguished from matrix source indices. -/
def pilotPositions : Fin 2 → Fin 92618 := ![11730, 57766]

/-- Both explicit members of the literal two-position family satisfy the real
localized row equation. No quantification over all other selected rows occurs. -/
theorem localizedRows_at_pilotPositions (χ : Character) (j : Fin 2) :
    Amod.mulVec (characterEvaluation χ) (certifiedRow (pilotPositions j)) = 0 := by
  fin_cases j
  · exact localizedRowZero_at_certifiedIndex χ
  · exact localizedRowOne_at_certifiedIndex χ

#print sig localizedRowZero_at_certifiedIndex
#print sig localizedRowOne_at_certifiedIndex
#print sig localizedRows_at_pilotPositions

assert_axioms_only localizedRowZero_at_certifiedIndex
assert_axioms_only localizedRowOne_at_certifiedIndex
assert_axioms_only localizedRows_at_pilotPositions

end
end Elkies28.K28PilotLocalizedRows
