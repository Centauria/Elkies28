import K28LocalizedRawRelations
import RawRoot.C92672
import roots.K28Z045
import K28Audit.AxiomCheck

/-!
Bounded data-layer control for B4.

This file checks one ordinary raw-list entry against the independently stored
compact root certificate.  It intentionally does not infer a family-wide
lookup, raw-prime injectivity, or a retained-column identification.
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 200000

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28RootCertificateLookupProbe

noncomputable section

open Elkies28.K28OrdinaryPresentation Elkies28.K28CompactRoot
open Elkies28.K28RootDatum Elkies28.K28Column
open Elkies28.K28LocalizedRawRelations Elkies28.K28ValuationAtoms

/-- The independently generated compact-root entry for original column 92942. -/
def cert92942 : RootCert :=
  Elkies28.K28CompactRoot.RawRoot.cert92672 (253 : Fin 256)

/-- It is exactly the compact certificate obtained from the ordinary datum,
including the original raw model and translated root semantics. -/
theorem cert92942_eq_certOfDatum :
    cert92942 = certOfDatum Elkies28.K28Z045.datum525 (by decide) := by
  rfl

/-- The literal entry belongs to the actual leaf raw-data list. -/
theorem datum92942_mem_C464 :
    ofDatum Elkies28.K28Z045.datum525 ∈ Elkies28.K28C464.rawData := by
  apply List.mem_iff_getElem.mpr
  exact ⟨142, by decide, rfl⟩

/-- The literal entry belongs to the actual complete 92945-column list. -/
theorem datum92942_mem_rawData :
    ofDatum Elkies28.K28Z045.datum525 ∈ rawData := by
  have hc := datum92942_mem_C464
  have hn : ofDatum Elkies28.K28Z045.datum525 ∈ Elkies28.K28T00N058.rawData := by
    rw [Elkies28.K28T00N058.rawData]
    simp only [List.mem_append]
    exact Or.inl hc
  have hm : ofDatum Elkies28.K28Z045.datum525 ∈ Elkies28.K28T01N007.rawData := by
    rw [Elkies28.K28T01N007.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr hn)
  change ofDatum Elkies28.K28Z045.datum525 ∈ Elkies28.K28T02N000.rawData
  rw [Elkies28.K28T02N000.rawData]
  simp only [List.mem_append]
  exact Or.inl (Or.inr hm)

/-- Bounded actual-prime bridge at raw 92942, prime 1202629.  Both sides are
original `rawPrime`/`primeOfCert` objects, not numerical column labels. -/
theorem raw92942_eq_primeOfCert :
    rawPrime (⟨92942, by decide⟩ : Fin 92945) = primeOfCert cert92942 := by
  have hd : rawPrime (⟨92942, by decide⟩ : Fin 92945) =
      Elkies28.K28Z045.datum525.primeIdeal :=
    rawPrime_ofDatum_of_mem Elkies28.K28Z045.datum525 datum92942_mem_rawData
      (⟨92942, by decide⟩ : Fin 92945) (by decide)
  rw [← primeOfCert_certOfDatum Elkies28.K28Z045.datum525 (by decide)] at hd
  rw [cert92942_eq_certOfDatum]
  exact hd

/-- The compact entry has the exact original-column and prime data. -/
theorem cert92942_original_and_p :
    cert92942.original = (⟨92942, by decide⟩ : Fin 92945) ∧ cert92942.p = 1202629 := by
  exact ⟨rfl, rfl⟩

end
end Elkies28.K28RootCertificateLookupProbe

#print sig Elkies28.K28RootCertificateLookupProbe.cert92942_eq_certOfDatum
#print sig Elkies28.K28RootCertificateLookupProbe.datum92942_mem_rawData
#print sig Elkies28.K28RootCertificateLookupProbe.raw92942_eq_primeOfCert
#print sig Elkies28.K28RootCertificateLookupProbe.cert92942_original_and_p

assert_axioms_only Elkies28.K28RootCertificateLookupProbe.cert92942_eq_certOfDatum
assert_axioms_only Elkies28.K28RootCertificateLookupProbe.datum92942_mem_C464
assert_axioms_only Elkies28.K28RootCertificateLookupProbe.datum92942_mem_rawData
assert_axioms_only Elkies28.K28RootCertificateLookupProbe.raw92942_eq_primeOfCert
assert_axioms_only Elkies28.K28RootCertificateLookupProbe.cert92942_original_and_p
