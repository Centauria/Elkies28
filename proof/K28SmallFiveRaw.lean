import K28SmallFiveMinor
import K28RawLookup
import K28Special
import K28Audit.AxiomCheck

/-!
# The five literal retained coordinates are actual raw maximal-order primes

This file deliberately stops before class-group localization. It gives a small
reusable cache boundary for the genuine raw-column lookup, rather than assuming
that raw index, retained index and original certificate labels coincide.
-/

open Elkies28 Elkies28.K28Special Elkies28.K28Column
open Elkies28.K28OrdinaryPresentation Elkies28.K28RawLookup

namespace Elkies28.K28SmallFiveCertificate
noncomputable section
set_option maxRecDepth 1000000

/-- The raw certificates of the five selected genuine rational small primes. -/
noncomputable def specialColumns : Fin 5 → Column :=
  ![column000, column005, column011, column014, column4899]

/-- The actual literal retained-table mapping in all five cases. -/
theorem keep_coord (i : Fin 5) :
    FullData.keep (coord i) =
      ⟨(specialColumns i).rawColumn, by fin_cases i <;> decide⟩ := by
  fin_cases i <;> rfl

private lemma special_mem_rawData000 (c : Column)
    (h : c ∈ Elkies28.K28C000.rawData) : c ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N000.rawData, List.mem_append]
  tauto

private lemma special_mem_rawData024 (c : Column)
    (h : c ∈ Elkies28.K28C024.rawData) : c ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  tauto

/-- A direct finite lookup avoids comparing whole prime-certificate structures. -/
private lemma mem_at_list_index (c : Column) (l : List Column) (i : ℕ)
    (hi : i < l.length) (hc : l[i]'hi = c) : c ∈ l := by
  rw [← hc]
  exact List.getElem_mem hi

lemma specialColumns_mem_rawData (i : Fin 5) : specialColumns i ∈ rawData := by
  fin_cases i
  · apply special_mem_rawData000
    change column000 ∈ Elkies28.K28C000.rawData
    exact mem_at_list_index column000 Elkies28.K28C000.rawData 0 (by decide) rfl
  · apply special_mem_rawData000
    change column005 ∈ Elkies28.K28C000.rawData
    exact mem_at_list_index column005 Elkies28.K28C000.rawData 5 (by decide) rfl
  · apply special_mem_rawData000
    change column011 ∈ Elkies28.K28C000.rawData
    exact mem_at_list_index column011 Elkies28.K28C000.rawData 11 (by decide) rfl
  · apply special_mem_rawData000
    change column014 ∈ Elkies28.K28C000.rawData
    exact mem_at_list_index column014 Elkies28.K28C000.rawData 14 (by decide) rfl
  · apply special_mem_rawData024
    change column4899 ∈ Elkies28.K28C024.rawData
    exact mem_at_list_index column4899 Elkies28.K28C024.rawData 99 (by decide) rfl

/-- Actual membership in the original raw-data family identifies the prime. -/
theorem ordinaryPrime_coord (i : Fin 5) :
    ordinaryPrime (coord i) = (specialColumns i).prime := by
  rw [ordinaryPrime, keep_coord]
  exact K28RawLookup.rawPrime_of_mem (specialColumns_mem_rawData i) _ (by
    fin_cases i <;> decide)

end
end Elkies28.K28SmallFiveCertificate

#print sig Elkies28.K28SmallFiveCertificate.keep_coord
#print sig Elkies28.K28SmallFiveCertificate.ordinaryPrime_coord
assert_axioms_only Elkies28.K28SmallFiveCertificate.keep_coord
assert_axioms_only Elkies28.K28SmallFiveCertificate.ordinaryPrime_coord
