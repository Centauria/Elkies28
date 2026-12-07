import SparseScalarProducer
import K28RawPrimeLookupFinal

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28ScalarFactorization.Rows

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime Elkies28.K28RootDatum
open Elkies28.K28OrdinaryPresentation

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option linter.style.haveILetI false
/-- Fully split scalar CSR row 144146, above 789961. -/
theorem row_144146 : ordinaryPi (FullData.A.row (144146 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789961) := ⟨Elkies28.K28Z015.datum600.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144146 : Fin 149155) 789961
    Elkies28.K28Z015.datum600.translatedRoot Elkies28.K28Z015.datum601.translatedRoot Elkies28.K28Z015.datum602.translatedRoot
    Elkies28.K28Z015.datum600.exponent Elkies28.K28Z015.datum601.exponent Elkies28.K28Z015.datum602.exponent
    Elkies28.K28Z015.datum600.root Elkies28.K28Z015.datum601.root Elkies28.K28Z015.datum602.root
    63017 63018 63019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum600 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum600 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum600 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum600 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum600 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum601 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum601 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum601 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum601 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum601 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum602 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum602 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum602 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum602 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum602 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144146) =
      [(63017, 2), (63018, 2), (63019, 2)])

/-- Fully split scalar CSR row 144147, above 789967. -/
theorem row_144147 : ordinaryPi (FullData.A.row (144147 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 789967) := ⟨Elkies28.K28Z015.datum603.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144147 : Fin 149155) 789967
    Elkies28.K28Z015.datum603.translatedRoot Elkies28.K28Z015.datum604.translatedRoot Elkies28.K28Z015.datum605.translatedRoot
    Elkies28.K28Z015.datum603.exponent Elkies28.K28Z015.datum604.exponent Elkies28.K28Z015.datum605.exponent
    Elkies28.K28Z015.datum603.root Elkies28.K28Z015.datum604.root Elkies28.K28Z015.datum605.root
    63020 63021 63022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum603 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum603 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum603 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum603 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum603 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum604 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum604 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum604 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum604 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum604 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum605 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum605 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum605 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum605 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum605 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144147) =
      [(63020, 2), (63021, 2), (63022, 2)])

/-- Fully split scalar CSR row 144148, above 790021. -/
theorem row_144148 : ordinaryPi (FullData.A.row (144148 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790021) := ⟨Elkies28.K28Z015.datum608.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144148 : Fin 149155) 790021
    Elkies28.K28Z015.datum608.translatedRoot Elkies28.K28Z015.datum609.translatedRoot Elkies28.K28Z015.datum610.translatedRoot
    Elkies28.K28Z015.datum608.exponent Elkies28.K28Z015.datum609.exponent Elkies28.K28Z015.datum610.exponent
    Elkies28.K28Z015.datum608.root Elkies28.K28Z015.datum609.root Elkies28.K28Z015.datum610.root
    63025 63026 63027
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum608 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum608 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum608 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum608 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum608 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum609 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum609 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum609 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum609 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum609 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum610 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum610 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum610 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum610 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum610 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63027, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144148) =
      [(63025, 2), (63026, 2), (63027, 2)])

/-- Fully split scalar CSR row 144149, above 790043. -/
theorem row_144149 : ordinaryPi (FullData.A.row (144149 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790043) := ⟨Elkies28.K28Z015.datum612.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144149 : Fin 149155) 790043
    Elkies28.K28Z015.datum612.translatedRoot Elkies28.K28Z015.datum613.translatedRoot Elkies28.K28Z015.datum614.translatedRoot
    Elkies28.K28Z015.datum612.exponent Elkies28.K28Z015.datum613.exponent Elkies28.K28Z015.datum614.exponent
    Elkies28.K28Z015.datum612.root Elkies28.K28Z015.datum613.root Elkies28.K28Z015.datum614.root
    63029 63030 63031
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum612 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum612 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum612 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum612 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum612 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63029, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum613 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum613 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum613 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum613 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum613 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63030, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum614 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum614 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum614 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum614 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum614 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63031, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144149) =
      [(63029, 2), (63030, 2), (63031, 2)])

/-- Fully split scalar CSR row 144150, above 790169. -/
theorem row_144150 : ordinaryPi (FullData.A.row (144150 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790169) := ⟨Elkies28.K28Z015.datum619.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144150 : Fin 149155) 790169
    Elkies28.K28Z015.datum619.translatedRoot Elkies28.K28Z015.datum620.translatedRoot Elkies28.K28Z015.datum621.translatedRoot
    Elkies28.K28Z015.datum619.exponent Elkies28.K28Z015.datum620.exponent Elkies28.K28Z015.datum621.exponent
    Elkies28.K28Z015.datum619.root Elkies28.K28Z015.datum620.root Elkies28.K28Z015.datum621.root
    63036 63037 63038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum619 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum619 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum619 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum619 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum619 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum620 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum620 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum620 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum620 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum620 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum621 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum621 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum621 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum621 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum621 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144150) =
      [(63036, 2), (63037, 2), (63038, 2)])

/-- Fully split scalar CSR row 144151, above 790189. -/
theorem row_144151 : ordinaryPi (FullData.A.row (144151 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790189) := ⟨Elkies28.K28Z015.datum622.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144151 : Fin 149155) 790189
    Elkies28.K28Z015.datum622.translatedRoot Elkies28.K28Z015.datum623.translatedRoot Elkies28.K28Z015.datum624.translatedRoot
    Elkies28.K28Z015.datum622.exponent Elkies28.K28Z015.datum623.exponent Elkies28.K28Z015.datum624.exponent
    Elkies28.K28Z015.datum622.root Elkies28.K28Z015.datum623.root Elkies28.K28Z015.datum624.root
    63039 63040 63041
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum622 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum622 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum622 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum622 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum622 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum623 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum623 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum623 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum623 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum623 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63040, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum624 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum624 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum624 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum624 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum624 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63041, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144151) =
      [(63039, 2), (63040, 2), (63041, 2)])

/-- Fully split scalar CSR row 144152, above 790241. -/
theorem row_144152 : ordinaryPi (FullData.A.row (144152 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790241) := ⟨Elkies28.K28Z015.datum627.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144152 : Fin 149155) 790241
    Elkies28.K28Z015.datum627.translatedRoot Elkies28.K28Z015.datum628.translatedRoot Elkies28.K28Z015.datum629.translatedRoot
    Elkies28.K28Z015.datum627.exponent Elkies28.K28Z015.datum628.exponent Elkies28.K28Z015.datum629.exponent
    Elkies28.K28Z015.datum627.root Elkies28.K28Z015.datum628.root Elkies28.K28Z015.datum629.root
    63044 63045 63046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum627 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum627 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum627 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum627 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum627 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum628 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum628 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum628 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum628 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum628 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum629 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum629 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum629 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum629 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum629 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144152) =
      [(63044, 2), (63045, 2), (63046, 2)])

/-- Fully split scalar CSR row 144153, above 790271. -/
theorem row_144153 : ordinaryPi (FullData.A.row (144153 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790271) := ⟨Elkies28.K28Z015.datum631.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144153 : Fin 149155) 790271
    Elkies28.K28Z015.datum631.translatedRoot Elkies28.K28Z015.datum632.translatedRoot Elkies28.K28Z015.datum633.translatedRoot
    Elkies28.K28Z015.datum631.exponent Elkies28.K28Z015.datum632.exponent Elkies28.K28Z015.datum633.exponent
    Elkies28.K28Z015.datum631.root Elkies28.K28Z015.datum632.root Elkies28.K28Z015.datum633.root
    63048 63049 63050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum631 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum631 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum631 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum631 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum631 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum632 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum632 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum632 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum632 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum632 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum633 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum633 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum633 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum633 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum633 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144153) =
      [(63048, 2), (63049, 2), (63050, 2)])

/-- Fully split scalar CSR row 144154, above 790277. -/
theorem row_144154 : ordinaryPi (FullData.A.row (144154 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790277) := ⟨Elkies28.K28Z015.datum634.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144154 : Fin 149155) 790277
    Elkies28.K28Z015.datum634.translatedRoot Elkies28.K28Z015.datum635.translatedRoot Elkies28.K28Z015.datum636.translatedRoot
    Elkies28.K28Z015.datum634.exponent Elkies28.K28Z015.datum635.exponent Elkies28.K28Z015.datum636.exponent
    Elkies28.K28Z015.datum634.root Elkies28.K28Z015.datum635.root Elkies28.K28Z015.datum636.root
    63051 63052 63053
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum634 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum634 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum634 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum634 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum634 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum635 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum635 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum635 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum635 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum635 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum636 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum636 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum636 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum636 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum636 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63053, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144154) =
      [(63051, 2), (63052, 2), (63053, 2)])

/-- Fully split scalar CSR row 144155, above 790481. -/
theorem row_144155 : ordinaryPi (FullData.A.row (144155 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790481) := ⟨Elkies28.K28Z015.datum648.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144155 : Fin 149155) 790481
    Elkies28.K28Z015.datum648.translatedRoot Elkies28.K28Z015.datum649.translatedRoot Elkies28.K28Z015.datum650.translatedRoot
    Elkies28.K28Z015.datum648.exponent Elkies28.K28Z015.datum649.exponent Elkies28.K28Z015.datum650.exponent
    Elkies28.K28Z015.datum648.root Elkies28.K28Z015.datum649.root Elkies28.K28Z015.datum650.root
    63065 63066 63067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum648 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum648 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum648 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum648 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum648 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum649 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum649 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum649 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum649 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum649 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum650 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum650 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum650 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum650 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum650 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144155) =
      [(63065, 2), (63066, 2), (63067, 2)])

/-- Fully split scalar CSR row 144156, above 790513. -/
theorem row_144156 : ordinaryPi (FullData.A.row (144156 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790513) := ⟨Elkies28.K28Z015.datum652.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144156 : Fin 149155) 790513
    Elkies28.K28Z015.datum652.translatedRoot Elkies28.K28Z015.datum653.translatedRoot Elkies28.K28Z015.datum654.translatedRoot
    Elkies28.K28Z015.datum652.exponent Elkies28.K28Z015.datum653.exponent Elkies28.K28Z015.datum654.exponent
    Elkies28.K28Z015.datum652.root Elkies28.K28Z015.datum653.root Elkies28.K28Z015.datum654.root
    63069 63070 63071
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum652 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum652 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum652 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum652 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum652 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63069, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum653 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum653 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum653 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum653 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum653 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum654 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum654 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum654 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum654 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum654 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63071, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144156) =
      [(63069, 2), (63070, 2), (63071, 2)])

/-- Fully split scalar CSR row 144157, above 790649. -/
theorem row_144157 : ordinaryPi (FullData.A.row (144157 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790649) := ⟨Elkies28.K28Z015.datum660.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144157 : Fin 149155) 790649
    Elkies28.K28Z015.datum660.translatedRoot Elkies28.K28Z015.datum661.translatedRoot Elkies28.K28Z015.datum662.translatedRoot
    Elkies28.K28Z015.datum660.exponent Elkies28.K28Z015.datum661.exponent Elkies28.K28Z015.datum662.exponent
    Elkies28.K28Z015.datum660.root Elkies28.K28Z015.datum661.root Elkies28.K28Z015.datum662.root
    63077 63078 63079
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum660 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum660 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum660 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum660 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum660 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63077, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum661 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum661 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum661 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum661 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum661 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63078, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum662 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum662 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum662 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum662 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum662 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63079, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144157) =
      [(63077, 2), (63078, 2), (63079, 2)])

/-- Fully split scalar CSR row 144158, above 790651. -/
theorem row_144158 : ordinaryPi (FullData.A.row (144158 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790651) := ⟨Elkies28.K28Z015.datum663.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144158 : Fin 149155) 790651
    Elkies28.K28Z015.datum663.translatedRoot Elkies28.K28Z015.datum664.translatedRoot Elkies28.K28Z015.datum665.translatedRoot
    Elkies28.K28Z015.datum663.exponent Elkies28.K28Z015.datum664.exponent Elkies28.K28Z015.datum665.exponent
    Elkies28.K28Z015.datum663.root Elkies28.K28Z015.datum664.root Elkies28.K28Z015.datum665.root
    63080 63081 63082
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum663 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum663 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum663 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum663 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum663 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63080, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum664 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum664 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum664 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum664 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum664 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63081, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum665 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum665 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum665 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum665 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum665 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63082, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144158) =
      [(63080, 2), (63081, 2), (63082, 2)])

/-- Fully split scalar CSR row 144159, above 790747. -/
theorem row_144159 : ordinaryPi (FullData.A.row (144159 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790747) := ⟨Elkies28.K28Z015.datum669.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144159 : Fin 149155) 790747
    Elkies28.K28Z015.datum669.translatedRoot Elkies28.K28Z015.datum670.translatedRoot Elkies28.K28Z015.datum671.translatedRoot
    Elkies28.K28Z015.datum669.exponent Elkies28.K28Z015.datum670.exponent Elkies28.K28Z015.datum671.exponent
    Elkies28.K28Z015.datum669.root Elkies28.K28Z015.datum670.root Elkies28.K28Z015.datum671.root
    63086 63087 63088
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum669 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum669 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum669 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum669 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum669 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum670 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum670 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum670 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum670 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum670 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum671 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum671 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum671 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63088, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144159) =
      [(63086, 2), (63087, 2), (63088, 2)])

/-- Fully split scalar CSR row 144160, above 790817. -/
theorem row_144160 : ordinaryPi (FullData.A.row (144160 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790817) := ⟨Elkies28.K28Z015.datum673.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144160 : Fin 149155) 790817
    Elkies28.K28Z015.datum673.translatedRoot Elkies28.K28Z015.datum674.translatedRoot Elkies28.K28Z015.datum675.translatedRoot
    Elkies28.K28Z015.datum673.exponent Elkies28.K28Z015.datum674.exponent Elkies28.K28Z015.datum675.exponent
    Elkies28.K28Z015.datum673.root Elkies28.K28Z015.datum674.root Elkies28.K28Z015.datum675.root
    63090 63091 63092
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum673 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum673 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum673 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum674 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum674 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum674 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum674 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum674 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63091, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum675 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum675 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum675 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum675 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum675 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63092, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144160) =
      [(63090, 2), (63091, 2), (63092, 2)])

/-- Fully split scalar CSR row 144161, above 790861. -/
theorem row_144161 : ordinaryPi (FullData.A.row (144161 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790861) := ⟨Elkies28.K28Z015.datum679.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144161 : Fin 149155) 790861
    Elkies28.K28Z015.datum679.translatedRoot Elkies28.K28Z015.datum680.translatedRoot Elkies28.K28Z015.datum681.translatedRoot
    Elkies28.K28Z015.datum679.exponent Elkies28.K28Z015.datum680.exponent Elkies28.K28Z015.datum681.exponent
    Elkies28.K28Z015.datum679.root Elkies28.K28Z015.datum680.root Elkies28.K28Z015.datum681.root
    63096 63097 63098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum679 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum679 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum679 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum680 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum680 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum680 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum681 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum681 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum681 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum681 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum681 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144161) =
      [(63096, 2), (63097, 2), (63098, 2)])

/-- Fully split scalar CSR row 144162, above 790927. -/
theorem row_144162 : ordinaryPi (FullData.A.row (144162 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790927) := ⟨Elkies28.K28Z015.datum683.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144162 : Fin 149155) 790927
    Elkies28.K28Z015.datum683.translatedRoot Elkies28.K28Z015.datum684.translatedRoot Elkies28.K28Z015.datum685.translatedRoot
    Elkies28.K28Z015.datum683.exponent Elkies28.K28Z015.datum684.exponent Elkies28.K28Z015.datum685.exponent
    Elkies28.K28Z015.datum683.root Elkies28.K28Z015.datum684.root Elkies28.K28Z015.datum685.root
    63100 63101 63102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum683 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum683 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum683 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum684 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum684 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum684 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum685 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum685 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum685 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144162) =
      [(63100, 2), (63101, 2), (63102, 2)])

/-- Fully split scalar CSR row 144163, above 790957. -/
theorem row_144163 : ordinaryPi (FullData.A.row (144163 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790957) := ⟨Elkies28.K28Z015.datum686.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144163 : Fin 149155) 790957
    Elkies28.K28Z015.datum686.translatedRoot Elkies28.K28Z015.datum687.translatedRoot Elkies28.K28Z015.datum688.translatedRoot
    Elkies28.K28Z015.datum686.exponent Elkies28.K28Z015.datum687.exponent Elkies28.K28Z015.datum688.exponent
    Elkies28.K28Z015.datum686.root Elkies28.K28Z015.datum687.root Elkies28.K28Z015.datum688.root
    63103 63104 63105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum686 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum686 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum686 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum687 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum687 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum687 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum688 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum688 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum688 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144163) =
      [(63103, 2), (63104, 2), (63105, 2)])

/-- Fully split scalar CSR row 144164, above 790961. -/
theorem row_144164 : ordinaryPi (FullData.A.row (144164 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790961) := ⟨Elkies28.K28Z015.datum689.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144164 : Fin 149155) 790961
    Elkies28.K28Z015.datum689.translatedRoot Elkies28.K28Z015.datum690.translatedRoot Elkies28.K28Z015.datum691.translatedRoot
    Elkies28.K28Z015.datum689.exponent Elkies28.K28Z015.datum690.exponent Elkies28.K28Z015.datum691.exponent
    Elkies28.K28Z015.datum689.root Elkies28.K28Z015.datum690.root Elkies28.K28Z015.datum691.root
    63106 63107 63108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum689 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum689 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum689 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum690 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum690 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum690 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum691 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum691 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum691 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144164) =
      [(63106, 2), (63107, 2), (63108, 2)])

/-- Fully split scalar CSR row 144165, above 790967. -/
theorem row_144165 : ordinaryPi (FullData.A.row (144165 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790967) := ⟨Elkies28.K28Z015.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144165 : Fin 149155) 790967
    Elkies28.K28Z015.datum692.translatedRoot Elkies28.K28Z015.datum693.translatedRoot Elkies28.K28Z015.datum694.translatedRoot
    Elkies28.K28Z015.datum692.exponent Elkies28.K28Z015.datum693.exponent Elkies28.K28Z015.datum694.exponent
    Elkies28.K28Z015.datum692.root Elkies28.K28Z015.datum693.root Elkies28.K28Z015.datum694.root
    63109 63110 63111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum692 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum692 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum692 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum693 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum693 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum693 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum694 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum694 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum694 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144165) =
      [(63109, 2), (63110, 2), (63111, 2)])

/-- Fully split scalar CSR row 144166, above 790969. -/
theorem row_144166 : ordinaryPi (FullData.A.row (144166 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790969) := ⟨Elkies28.K28Z015.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144166 : Fin 149155) 790969
    Elkies28.K28Z015.datum695.translatedRoot Elkies28.K28Z015.datum696.translatedRoot Elkies28.K28Z015.datum697.translatedRoot
    Elkies28.K28Z015.datum695.exponent Elkies28.K28Z015.datum696.exponent Elkies28.K28Z015.datum697.exponent
    Elkies28.K28Z015.datum695.root Elkies28.K28Z015.datum696.root Elkies28.K28Z015.datum697.root
    63112 63113 63114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum695 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum695 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum695 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum696 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum696 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum696 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum697 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum697 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum697 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144166) =
      [(63112, 2), (63113, 2), (63114, 2)])

/-- Fully split scalar CSR row 144167, above 790991. -/
theorem row_144167 : ordinaryPi (FullData.A.row (144167 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 790991) := ⟨Elkies28.K28Z015.datum698.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144167 : Fin 149155) 790991
    Elkies28.K28Z015.datum698.translatedRoot Elkies28.K28Z015.datum699.translatedRoot Elkies28.K28Z015.datum700.translatedRoot
    Elkies28.K28Z015.datum698.exponent Elkies28.K28Z015.datum699.exponent Elkies28.K28Z015.datum700.exponent
    Elkies28.K28Z015.datum698.root Elkies28.K28Z015.datum699.root Elkies28.K28Z015.datum700.root
    63115 63116 63117
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum698 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum698 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum698 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63115, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum699 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum699 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum699 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum700 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum700 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum700 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63117, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144167) =
      [(63115, 2), (63116, 2), (63117, 2)])

/-- Fully split scalar CSR row 144168, above 791159. -/
theorem row_144168 : ordinaryPi (FullData.A.row (144168 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 791159) := ⟨Elkies28.K28Z015.datum705.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144168 : Fin 149155) 791159
    Elkies28.K28Z015.datum705.translatedRoot Elkies28.K28Z015.datum706.translatedRoot Elkies28.K28Z015.datum707.translatedRoot
    Elkies28.K28Z015.datum705.exponent Elkies28.K28Z015.datum706.exponent Elkies28.K28Z015.datum707.exponent
    Elkies28.K28Z015.datum705.root Elkies28.K28Z015.datum706.root Elkies28.K28Z015.datum707.root
    63122 63123 63124
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum705 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum705 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum705 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum706 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum706 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum706 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum707 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum707 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum707 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum707 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum707 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63124, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144168) =
      [(63122, 2), (63123, 2), (63124, 2)])

/-- Fully split scalar CSR row 144169, above 791677. -/
theorem row_144169 : ordinaryPi (FullData.A.row (144169 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 791677) := ⟨Elkies28.K28Z015.datum727.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144169 : Fin 149155) 791677
    Elkies28.K28Z015.datum727.translatedRoot Elkies28.K28Z015.datum728.translatedRoot Elkies28.K28Z015.datum729.translatedRoot
    Elkies28.K28Z015.datum727.exponent Elkies28.K28Z015.datum728.exponent Elkies28.K28Z015.datum729.exponent
    Elkies28.K28Z015.datum727.root Elkies28.K28Z015.datum728.root Elkies28.K28Z015.datum729.root
    63144 63145 63146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum727 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum727 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum727 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum728 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum728 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum728 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum729 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum729 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum729 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144169) =
      [(63144, 2), (63145, 2), (63146, 2)])

/-- Fully split scalar CSR row 144170, above 791789. -/
theorem row_144170 : ordinaryPi (FullData.A.row (144170 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 791789) := ⟨Elkies28.K28Z015.datum733.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144170 : Fin 149155) 791789
    Elkies28.K28Z015.datum733.translatedRoot Elkies28.K28Z015.datum734.translatedRoot Elkies28.K28Z015.datum735.translatedRoot
    Elkies28.K28Z015.datum733.exponent Elkies28.K28Z015.datum734.exponent Elkies28.K28Z015.datum735.exponent
    Elkies28.K28Z015.datum733.root Elkies28.K28Z015.datum734.root Elkies28.K28Z015.datum735.root
    63150 63151 63152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum733 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum733 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum733 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum734 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum734 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum734 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum735 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum735 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum735 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144170) =
      [(63150, 2), (63151, 2), (63152, 2)])

/-- Fully split scalar CSR row 144171, above 791801. -/
theorem row_144171 : ordinaryPi (FullData.A.row (144171 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 791801) := ⟨Elkies28.K28Z015.datum736.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144171 : Fin 149155) 791801
    Elkies28.K28Z015.datum736.translatedRoot Elkies28.K28Z015.datum737.translatedRoot Elkies28.K28Z015.datum738.translatedRoot
    Elkies28.K28Z015.datum736.exponent Elkies28.K28Z015.datum737.exponent Elkies28.K28Z015.datum738.exponent
    Elkies28.K28Z015.datum736.root Elkies28.K28Z015.datum737.root Elkies28.K28Z015.datum738.root
    63153 63154 63155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum736 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum736 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum736 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum737 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum737 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum737 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum738 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum738 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum738 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum738 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum738 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144171) =
      [(63153, 2), (63154, 2), (63155, 2)])

/-- Fully split scalar CSR row 144172, above 791803. -/
theorem row_144172 : ordinaryPi (FullData.A.row (144172 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 791803) := ⟨Elkies28.K28Z015.datum739.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144172 : Fin 149155) 791803
    Elkies28.K28Z015.datum739.translatedRoot Elkies28.K28Z015.datum740.translatedRoot Elkies28.K28Z015.datum741.translatedRoot
    Elkies28.K28Z015.datum739.exponent Elkies28.K28Z015.datum740.exponent Elkies28.K28Z015.datum741.exponent
    Elkies28.K28Z015.datum739.root Elkies28.K28Z015.datum740.root Elkies28.K28Z015.datum741.root
    63156 63157 63158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum739 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum739 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum739 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum740 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum740 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum740 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum741 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum741 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum741 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144172) =
      [(63156, 2), (63157, 2), (63158, 2)])

/-- Fully split scalar CSR row 144173, above 791899. -/
theorem row_144173 : ordinaryPi (FullData.A.row (144173 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 791899) := ⟨Elkies28.K28Z015.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144173 : Fin 149155) 791899
    Elkies28.K28Z015.datum746.translatedRoot Elkies28.K28Z015.datum747.translatedRoot Elkies28.K28Z015.datum748.translatedRoot
    Elkies28.K28Z015.datum746.exponent Elkies28.K28Z015.datum747.exponent Elkies28.K28Z015.datum748.exponent
    Elkies28.K28Z015.datum746.root Elkies28.K28Z015.datum747.root Elkies28.K28Z015.datum748.root
    63163 63164 63165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum746 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum746 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum746 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum747 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum747 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum747 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum748 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum748 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum748 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144173) =
      [(63163, 2), (63164, 2), (63165, 2)])

/-- Fully split scalar CSR row 144174, above 792061. -/
theorem row_144174 : ordinaryPi (FullData.A.row (144174 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792061) := ⟨Elkies28.K28Z015.datum759.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144174 : Fin 149155) 792061
    Elkies28.K28Z015.datum759.translatedRoot Elkies28.K28Z015.datum760.translatedRoot Elkies28.K28Z015.datum761.translatedRoot
    Elkies28.K28Z015.datum759.exponent Elkies28.K28Z015.datum760.exponent Elkies28.K28Z015.datum761.exponent
    Elkies28.K28Z015.datum759.root Elkies28.K28Z015.datum760.root Elkies28.K28Z015.datum761.root
    63176 63177 63178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum759 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum759 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum759 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum760 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum760 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum760 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum761 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum761 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum761 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144174) =
      [(63176, 2), (63177, 2), (63178, 2)])

/-- Fully split scalar CSR row 144175, above 792073. -/
theorem row_144175 : ordinaryPi (FullData.A.row (144175 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792073) := ⟨Elkies28.K28Z015.datum763.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144175 : Fin 149155) 792073
    Elkies28.K28Z015.datum763.translatedRoot Elkies28.K28Z015.datum764.translatedRoot Elkies28.K28Z015.datum765.translatedRoot
    Elkies28.K28Z015.datum763.exponent Elkies28.K28Z015.datum764.exponent Elkies28.K28Z015.datum765.exponent
    Elkies28.K28Z015.datum763.root Elkies28.K28Z015.datum764.root Elkies28.K28Z015.datum765.root
    63180 63181 63182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum763 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum763 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum763 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum764 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum764 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum764 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum765 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum765 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum765 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144175) =
      [(63180, 2), (63181, 2), (63182, 2)])

/-- Fully split scalar CSR row 144176, above 792131. -/
theorem row_144176 : ordinaryPi (FullData.A.row (144176 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792131) := ⟨Elkies28.K28Z015.datum767.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144176 : Fin 149155) 792131
    Elkies28.K28Z015.datum767.translatedRoot Elkies28.K28Z015.datum768.translatedRoot Elkies28.K28Z015.datum769.translatedRoot
    Elkies28.K28Z015.datum767.exponent Elkies28.K28Z015.datum768.exponent Elkies28.K28Z015.datum769.exponent
    Elkies28.K28Z015.datum767.root Elkies28.K28Z015.datum768.root Elkies28.K28Z015.datum769.root
    63184 63185 63186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum767 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum767 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum767 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum768 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum768 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum768 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum769 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum769 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum769 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144176) =
      [(63184, 2), (63185, 2), (63186, 2)])

/-- Fully split scalar CSR row 144177, above 792179. -/
theorem row_144177 : ordinaryPi (FullData.A.row (144177 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792179) := ⟨Elkies28.K28Z015.datum772.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144177 : Fin 149155) 792179
    Elkies28.K28Z015.datum772.translatedRoot Elkies28.K28Z015.datum773.translatedRoot Elkies28.K28Z015.datum774.translatedRoot
    Elkies28.K28Z015.datum772.exponent Elkies28.K28Z015.datum773.exponent Elkies28.K28Z015.datum774.exponent
    Elkies28.K28Z015.datum772.root Elkies28.K28Z015.datum773.root Elkies28.K28Z015.datum774.root
    63189 63190 63191
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum772 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum772 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum772 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum773 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum773 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum773 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum774 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum774 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum774 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63191, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144177) =
      [(63189, 2), (63190, 2), (63191, 2)])

/-- Fully split scalar CSR row 144178, above 792229. -/
theorem row_144178 : ordinaryPi (FullData.A.row (144178 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792229) := ⟨Elkies28.K28Z015.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144178 : Fin 149155) 792229
    Elkies28.K28Z015.datum777.translatedRoot Elkies28.K28Z015.datum778.translatedRoot Elkies28.K28Z015.datum779.translatedRoot
    Elkies28.K28Z015.datum777.exponent Elkies28.K28Z015.datum778.exponent Elkies28.K28Z015.datum779.exponent
    Elkies28.K28Z015.datum777.root Elkies28.K28Z015.datum778.root Elkies28.K28Z015.datum779.root
    63194 63195 63196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum777 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum777 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum777 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum778 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum778 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum778 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum779 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum779 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum779 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144178) =
      [(63194, 2), (63195, 2), (63196, 2)])

/-- Fully split scalar CSR row 144179, above 792257. -/
theorem row_144179 : ordinaryPi (FullData.A.row (144179 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792257) := ⟨Elkies28.K28Z015.datum780.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144179 : Fin 149155) 792257
    Elkies28.K28Z015.datum780.translatedRoot Elkies28.K28Z015.datum781.translatedRoot Elkies28.K28Z015.datum782.translatedRoot
    Elkies28.K28Z015.datum780.exponent Elkies28.K28Z015.datum781.exponent Elkies28.K28Z015.datum782.exponent
    Elkies28.K28Z015.datum780.root Elkies28.K28Z015.datum781.root Elkies28.K28Z015.datum782.root
    63197 63198 63199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum780 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum780 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum780 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum781 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum781 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum781 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum782 ∈ Elkies28.K28C315.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum782 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum782 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144179) =
      [(63197, 2), (63198, 2), (63199, 2)])

/-- Fully split scalar CSR row 144180, above 792299. -/
theorem row_144180 : ordinaryPi (FullData.A.row (144180 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792299) := ⟨Elkies28.K28Z015.datum786.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144180 : Fin 149155) 792299
    Elkies28.K28Z015.datum786.translatedRoot Elkies28.K28Z015.datum787.translatedRoot Elkies28.K28Z015.datum788.translatedRoot
    Elkies28.K28Z015.datum786.exponent Elkies28.K28Z015.datum787.exponent Elkies28.K28Z015.datum788.exponent
    Elkies28.K28Z015.datum786.root Elkies28.K28Z015.datum787.root Elkies28.K28Z015.datum788.root
    63203 63204 63205
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum786 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum786 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum786 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum787 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum787 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum787 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum788 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum788 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum788 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63205, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144180) =
      [(63203, 2), (63204, 2), (63205, 2)])

/-- Fully split scalar CSR row 144181, above 792301. -/
theorem row_144181 : ordinaryPi (FullData.A.row (144181 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792301) := ⟨Elkies28.K28Z015.datum789.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144181 : Fin 149155) 792301
    Elkies28.K28Z015.datum789.translatedRoot Elkies28.K28Z015.datum790.translatedRoot Elkies28.K28Z015.datum791.translatedRoot
    Elkies28.K28Z015.datum789.exponent Elkies28.K28Z015.datum790.exponent Elkies28.K28Z015.datum791.exponent
    Elkies28.K28Z015.datum789.root Elkies28.K28Z015.datum790.root Elkies28.K28Z015.datum791.root
    63206 63207 63208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum789 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum789 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum789 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum790 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum790 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum790 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum791 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum791 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum791 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144181) =
      [(63206, 2), (63207, 2), (63208, 2)])

/-- Fully split scalar CSR row 144182, above 792317. -/
theorem row_144182 : ordinaryPi (FullData.A.row (144182 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792317) := ⟨Elkies28.K28Z015.datum793.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144182 : Fin 149155) 792317
    Elkies28.K28Z015.datum793.translatedRoot Elkies28.K28Z015.datum794.translatedRoot Elkies28.K28Z015.datum795.translatedRoot
    Elkies28.K28Z015.datum793.exponent Elkies28.K28Z015.datum794.exponent Elkies28.K28Z015.datum795.exponent
    Elkies28.K28Z015.datum793.root Elkies28.K28Z015.datum794.root Elkies28.K28Z015.datum795.root
    63210 63211 63212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum793 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum793 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum793 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum793 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum793 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum794 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum794 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum794 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum795 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum795 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum795 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144182) =
      [(63210, 2), (63211, 2), (63212, 2)])

/-- Fully split scalar CSR row 144183, above 792461. -/
theorem row_144183 : ordinaryPi (FullData.A.row (144183 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792461) := ⟨Elkies28.K28Z015.datum798.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144183 : Fin 149155) 792461
    Elkies28.K28Z015.datum798.translatedRoot Elkies28.K28Z015.datum799.translatedRoot Elkies28.K28Z015.datum800.translatedRoot
    Elkies28.K28Z015.datum798.exponent Elkies28.K28Z015.datum799.exponent Elkies28.K28Z015.datum800.exponent
    Elkies28.K28Z015.datum798.root Elkies28.K28Z015.datum799.root Elkies28.K28Z015.datum800.root
    63215 63216 63217
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum798 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum798 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum798 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum799 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum799 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum799 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum800 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum800 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum800 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63217, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144183) =
      [(63215, 2), (63216, 2), (63217, 2)])

/-- Fully split scalar CSR row 144184, above 792487. -/
theorem row_144184 : ordinaryPi (FullData.A.row (144184 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792487) := ⟨Elkies28.K28Z015.datum803.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144184 : Fin 149155) 792487
    Elkies28.K28Z015.datum803.translatedRoot Elkies28.K28Z015.datum804.translatedRoot Elkies28.K28Z015.datum805.translatedRoot
    Elkies28.K28Z015.datum803.exponent Elkies28.K28Z015.datum804.exponent Elkies28.K28Z015.datum805.exponent
    Elkies28.K28Z015.datum803.root Elkies28.K28Z015.datum804.root Elkies28.K28Z015.datum805.root
    63220 63221 63222
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum803 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum803 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum803 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum803 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum803 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum804 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum804 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum804 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum805 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum805 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum805 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63222, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144184) =
      [(63220, 2), (63221, 2), (63222, 2)])

/-- Fully split scalar CSR row 144185, above 792521. -/
theorem row_144185 : ordinaryPi (FullData.A.row (144185 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792521) := ⟨Elkies28.K28Z015.datum806.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144185 : Fin 149155) 792521
    Elkies28.K28Z015.datum806.translatedRoot Elkies28.K28Z015.datum807.translatedRoot Elkies28.K28Z015.datum808.translatedRoot
    Elkies28.K28Z015.datum806.exponent Elkies28.K28Z015.datum807.exponent Elkies28.K28Z015.datum808.exponent
    Elkies28.K28Z015.datum806.root Elkies28.K28Z015.datum807.root Elkies28.K28Z015.datum808.root
    63223 63224 63225
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum806 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum806 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum806 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63223, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum807 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum807 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum807 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum807 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum807 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum808 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum808 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum808 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum808 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum808 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63225, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144185) =
      [(63223, 2), (63224, 2), (63225, 2)])

/-- Fully split scalar CSR row 144186, above 792563. -/
theorem row_144186 : ordinaryPi (FullData.A.row (144186 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792563) := ⟨Elkies28.K28Z015.datum812.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144186 : Fin 149155) 792563
    Elkies28.K28Z015.datum812.translatedRoot Elkies28.K28Z015.datum813.translatedRoot Elkies28.K28Z015.datum814.translatedRoot
    Elkies28.K28Z015.datum812.exponent Elkies28.K28Z015.datum813.exponent Elkies28.K28Z015.datum814.exponent
    Elkies28.K28Z015.datum812.root Elkies28.K28Z015.datum813.root Elkies28.K28Z015.datum814.root
    63229 63230 63231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum812 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum812 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum812 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum813 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum813 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum813 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum814 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum814 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum814 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144186) =
      [(63229, 2), (63230, 2), (63231, 2)])

/-- Fully split scalar CSR row 144187, above 792601. -/
theorem row_144187 : ordinaryPi (FullData.A.row (144187 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792601) := ⟨Elkies28.K28Z015.datum816.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144187 : Fin 149155) 792601
    Elkies28.K28Z015.datum816.translatedRoot Elkies28.K28Z015.datum817.translatedRoot Elkies28.K28Z015.datum818.translatedRoot
    Elkies28.K28Z015.datum816.exponent Elkies28.K28Z015.datum817.exponent Elkies28.K28Z015.datum818.exponent
    Elkies28.K28Z015.datum816.root Elkies28.K28Z015.datum817.root Elkies28.K28Z015.datum818.root
    63233 63234 63235
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum816 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum816 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum816 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum817 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum817 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum817 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum818 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum818 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum818 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63235, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144187) =
      [(63233, 2), (63234, 2), (63235, 2)])

/-- Fully split scalar CSR row 144188, above 792679. -/
theorem row_144188 : ordinaryPi (FullData.A.row (144188 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792679) := ⟨Elkies28.K28Z015.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144188 : Fin 149155) 792679
    Elkies28.K28Z015.datum820.translatedRoot Elkies28.K28Z015.datum821.translatedRoot Elkies28.K28Z015.datum822.translatedRoot
    Elkies28.K28Z015.datum820.exponent Elkies28.K28Z015.datum821.exponent Elkies28.K28Z015.datum822.exponent
    Elkies28.K28Z015.datum820.root Elkies28.K28Z015.datum821.root Elkies28.K28Z015.datum822.root
    63237 63238 63239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum820 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum820 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum820 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum821 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum821 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum822 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum822 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum822 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144188) =
      [(63237, 2), (63238, 2), (63239, 2)])

/-- Fully split scalar CSR row 144189, above 792983. -/
theorem row_144189 : ordinaryPi (FullData.A.row (144189 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 792983) := ⟨Elkies28.K28Z015.datum832.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144189 : Fin 149155) 792983
    Elkies28.K28Z015.datum832.translatedRoot Elkies28.K28Z015.datum833.translatedRoot Elkies28.K28Z015.datum834.translatedRoot
    Elkies28.K28Z015.datum832.exponent Elkies28.K28Z015.datum833.exponent Elkies28.K28Z015.datum834.exponent
    Elkies28.K28Z015.datum832.root Elkies28.K28Z015.datum833.root Elkies28.K28Z015.datum834.root
    63249 63250 63251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum832 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum832 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum832 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum833 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum833 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum833 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum834 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum834 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum834 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144189) =
      [(63249, 2), (63250, 2), (63251, 2)])

/-- Fully split scalar CSR row 144190, above 793099. -/
theorem row_144190 : ordinaryPi (FullData.A.row (144190 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793099) := ⟨Elkies28.K28Z015.datum838.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144190 : Fin 149155) 793099
    Elkies28.K28Z015.datum838.translatedRoot Elkies28.K28Z015.datum839.translatedRoot Elkies28.K28Z015.datum840.translatedRoot
    Elkies28.K28Z015.datum838.exponent Elkies28.K28Z015.datum839.exponent Elkies28.K28Z015.datum840.exponent
    Elkies28.K28Z015.datum838.root Elkies28.K28Z015.datum839.root Elkies28.K28Z015.datum840.root
    63255 63256 63257
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum838 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum838 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum838 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum839 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum839 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum839 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum839 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum839 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum840 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum840 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum840 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63257, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144190) =
      [(63255, 2), (63256, 2), (63257, 2)])

/-- Fully split scalar CSR row 144191, above 793129. -/
theorem row_144191 : ordinaryPi (FullData.A.row (144191 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793129) := ⟨Elkies28.K28Z015.datum843.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144191 : Fin 149155) 793129
    Elkies28.K28Z015.datum843.translatedRoot Elkies28.K28Z015.datum844.translatedRoot Elkies28.K28Z015.datum845.translatedRoot
    Elkies28.K28Z015.datum843.exponent Elkies28.K28Z015.datum844.exponent Elkies28.K28Z015.datum845.exponent
    Elkies28.K28Z015.datum843.root Elkies28.K28Z015.datum844.root Elkies28.K28Z015.datum845.root
    63260 63261 63262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum843 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum843 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum843 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum844 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum844 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum844 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum845 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum845 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum845 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144191) =
      [(63260, 2), (63261, 2), (63262, 2)])

/-- Fully split scalar CSR row 144192, above 793399. -/
theorem row_144192 : ordinaryPi (FullData.A.row (144192 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793399) := ⟨Elkies28.K28Z015.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144192 : Fin 149155) 793399
    Elkies28.K28Z015.datum854.translatedRoot Elkies28.K28Z015.datum855.translatedRoot Elkies28.K28Z015.datum856.translatedRoot
    Elkies28.K28Z015.datum854.exponent Elkies28.K28Z015.datum855.exponent Elkies28.K28Z015.datum856.exponent
    Elkies28.K28Z015.datum854.root Elkies28.K28Z015.datum855.root Elkies28.K28Z015.datum856.root
    63271 63272 63273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum854 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum854 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum854 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum855 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum855 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum855 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum856 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum856 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum856 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144192) =
      [(63271, 2), (63272, 2), (63273, 2)])

/-- Fully split scalar CSR row 144193, above 793487. -/
theorem row_144193 : ordinaryPi (FullData.A.row (144193 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793487) := ⟨Elkies28.K28Z015.datum859.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144193 : Fin 149155) 793487
    Elkies28.K28Z015.datum859.translatedRoot Elkies28.K28Z015.datum860.translatedRoot Elkies28.K28Z015.datum861.translatedRoot
    Elkies28.K28Z015.datum859.exponent Elkies28.K28Z015.datum860.exponent Elkies28.K28Z015.datum861.exponent
    Elkies28.K28Z015.datum859.root Elkies28.K28Z015.datum860.root Elkies28.K28Z015.datum861.root
    63276 63277 63278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum859 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum859 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum859 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum860 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum860 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum860 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum861 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum861 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum861 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144193) =
      [(63276, 2), (63277, 2), (63278, 2)])

/-- Fully split scalar CSR row 144194, above 793699. -/
theorem row_144194 : ordinaryPi (FullData.A.row (144194 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793699) := ⟨Elkies28.K28Z015.datum875.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144194 : Fin 149155) 793699
    Elkies28.K28Z015.datum875.translatedRoot Elkies28.K28Z015.datum876.translatedRoot Elkies28.K28Z015.datum877.translatedRoot
    Elkies28.K28Z015.datum875.exponent Elkies28.K28Z015.datum876.exponent Elkies28.K28Z015.datum877.exponent
    Elkies28.K28Z015.datum875.root Elkies28.K28Z015.datum876.root Elkies28.K28Z015.datum877.root
    63292 63293 63294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum875 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum875 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum875 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum876 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum876 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum876 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum877 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum877 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum877 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144194) =
      [(63292, 2), (63293, 2), (63294, 2)])

/-- Fully split scalar CSR row 144195, above 793711. -/
theorem row_144195 : ordinaryPi (FullData.A.row (144195 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793711) := ⟨Elkies28.K28Z015.datum878.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144195 : Fin 149155) 793711
    Elkies28.K28Z015.datum878.translatedRoot Elkies28.K28Z015.datum879.translatedRoot Elkies28.K28Z015.datum880.translatedRoot
    Elkies28.K28Z015.datum878.exponent Elkies28.K28Z015.datum879.exponent Elkies28.K28Z015.datum880.exponent
    Elkies28.K28Z015.datum878.root Elkies28.K28Z015.datum879.root Elkies28.K28Z015.datum880.root
    63295 63296 63297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum878 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum878 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum879 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum879 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum879 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum880 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum880 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum880 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144195) =
      [(63295, 2), (63296, 2), (63297, 2)])

/-- Fully split scalar CSR row 144196, above 793739. -/
theorem row_144196 : ordinaryPi (FullData.A.row (144196 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793739) := ⟨Elkies28.K28Z015.datum884.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144196 : Fin 149155) 793739
    Elkies28.K28Z015.datum884.translatedRoot Elkies28.K28Z015.datum885.translatedRoot Elkies28.K28Z015.datum886.translatedRoot
    Elkies28.K28Z015.datum884.exponent Elkies28.K28Z015.datum885.exponent Elkies28.K28Z015.datum886.exponent
    Elkies28.K28Z015.datum884.root Elkies28.K28Z015.datum885.root Elkies28.K28Z015.datum886.root
    63301 63302 63303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum884 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum884 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum884 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum885 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum885 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum885 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum886 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum886 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum886 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144196) =
      [(63301, 2), (63302, 2), (63303, 2)])

/-- Fully split scalar CSR row 144197, above 793769. -/
theorem row_144197 : ordinaryPi (FullData.A.row (144197 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793769) := ⟨Elkies28.K28Z015.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144197 : Fin 149155) 793769
    Elkies28.K28Z015.datum887.translatedRoot Elkies28.K28Z015.datum888.translatedRoot Elkies28.K28Z015.datum889.translatedRoot
    Elkies28.K28Z015.datum887.exponent Elkies28.K28Z015.datum888.exponent Elkies28.K28Z015.datum889.exponent
    Elkies28.K28Z015.datum887.root Elkies28.K28Z015.datum888.root Elkies28.K28Z015.datum889.root
    63304 63305 63306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum887 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum887 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum887 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum888 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum888 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum888 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum889 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum889 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum889 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144197) =
      [(63304, 2), (63305, 2), (63306, 2)])

/-- Fully split scalar CSR row 144198, above 793787. -/
theorem row_144198 : ordinaryPi (FullData.A.row (144198 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793787) := ⟨Elkies28.K28Z015.datum890.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144198 : Fin 149155) 793787
    Elkies28.K28Z015.datum890.translatedRoot Elkies28.K28Z015.datum891.translatedRoot Elkies28.K28Z015.datum892.translatedRoot
    Elkies28.K28Z015.datum890.exponent Elkies28.K28Z015.datum891.exponent Elkies28.K28Z015.datum892.exponent
    Elkies28.K28Z015.datum890.root Elkies28.K28Z015.datum891.root Elkies28.K28Z015.datum892.root
    63307 63308 63309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum890 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum890 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum890 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum891 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum891 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum891 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum892 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum892 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum892 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144198) =
      [(63307, 2), (63308, 2), (63309, 2)])

/-- Fully split scalar CSR row 144199, above 793979. -/
theorem row_144199 : ordinaryPi (FullData.A.row (144199 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 793979) := ⟨Elkies28.K28Z015.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144199 : Fin 149155) 793979
    Elkies28.K28Z015.datum901.translatedRoot Elkies28.K28Z015.datum902.translatedRoot Elkies28.K28Z015.datum903.translatedRoot
    Elkies28.K28Z015.datum901.exponent Elkies28.K28Z015.datum902.exponent Elkies28.K28Z015.datum903.exponent
    Elkies28.K28Z015.datum901.root Elkies28.K28Z015.datum902.root Elkies28.K28Z015.datum903.root
    63318 63319 63320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum901 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum901 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum901 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum902 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum902 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum902 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum903 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum903 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum903 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144199) =
      [(63318, 2), (63319, 2), (63320, 2)])

/-- Fully split scalar CSR row 144200, above 794063. -/
theorem row_144200 : ordinaryPi (FullData.A.row (144200 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794063) := ⟨Elkies28.K28Z015.datum908.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144200 : Fin 149155) 794063
    Elkies28.K28Z015.datum908.translatedRoot Elkies28.K28Z015.datum909.translatedRoot Elkies28.K28Z015.datum910.translatedRoot
    Elkies28.K28Z015.datum908.exponent Elkies28.K28Z015.datum909.exponent Elkies28.K28Z015.datum910.exponent
    Elkies28.K28Z015.datum908.root Elkies28.K28Z015.datum909.root Elkies28.K28Z015.datum910.root
    63325 63326 63327
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum908 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum908 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum908 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum908 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum908 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63325, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum909 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum909 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum909 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum909 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum909 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum910 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum910 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum910 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63327, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144200) =
      [(63325, 2), (63326, 2), (63327, 2)])

/-- Fully split scalar CSR row 144201, above 794089. -/
theorem row_144201 : ordinaryPi (FullData.A.row (144201 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794089) := ⟨Elkies28.K28Z015.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144201 : Fin 149155) 794089
    Elkies28.K28Z015.datum913.translatedRoot Elkies28.K28Z015.datum914.translatedRoot Elkies28.K28Z015.datum915.translatedRoot
    Elkies28.K28Z015.datum913.exponent Elkies28.K28Z015.datum914.exponent Elkies28.K28Z015.datum915.exponent
    Elkies28.K28Z015.datum913.root Elkies28.K28Z015.datum914.root Elkies28.K28Z015.datum915.root
    63330 63331 63332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum913 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum913 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum913 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum914 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum914 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum914 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum915 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum915 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum915 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144201) =
      [(63330, 2), (63331, 2), (63332, 2)])

/-- Fully split scalar CSR row 144202, above 794153. -/
theorem row_144202 : ordinaryPi (FullData.A.row (144202 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794153) := ⟨Elkies28.K28Z015.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144202 : Fin 149155) 794153
    Elkies28.K28Z015.datum921.translatedRoot Elkies28.K28Z015.datum922.translatedRoot Elkies28.K28Z015.datum923.translatedRoot
    Elkies28.K28Z015.datum921.exponent Elkies28.K28Z015.datum922.exponent Elkies28.K28Z015.datum923.exponent
    Elkies28.K28Z015.datum921.root Elkies28.K28Z015.datum922.root Elkies28.K28Z015.datum923.root
    63338 63339 63340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum921 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum921 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum921 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum922 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum922 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum922 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum923 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum923 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144202) =
      [(63338, 2), (63339, 2), (63340, 2)])

/-- Fully split scalar CSR row 144203, above 794173. -/
theorem row_144203 : ordinaryPi (FullData.A.row (144203 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794173) := ⟨Elkies28.K28Z015.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144203 : Fin 149155) 794173
    Elkies28.K28Z015.datum925.translatedRoot Elkies28.K28Z015.datum926.translatedRoot Elkies28.K28Z015.datum927.translatedRoot
    Elkies28.K28Z015.datum925.exponent Elkies28.K28Z015.datum926.exponent Elkies28.K28Z015.datum927.exponent
    Elkies28.K28Z015.datum925.root Elkies28.K28Z015.datum926.root Elkies28.K28Z015.datum927.root
    63342 63343 63344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum925 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum925 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum925 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum926 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum926 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum926 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum927 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum927 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum927 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144203) =
      [(63342, 2), (63343, 2), (63344, 2)])

/-- Fully split scalar CSR row 144204, above 794179. -/
theorem row_144204 : ordinaryPi (FullData.A.row (144204 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794179) := ⟨Elkies28.K28Z015.datum928.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144204 : Fin 149155) 794179
    Elkies28.K28Z015.datum928.translatedRoot Elkies28.K28Z015.datum929.translatedRoot Elkies28.K28Z015.datum930.translatedRoot
    Elkies28.K28Z015.datum928.exponent Elkies28.K28Z015.datum929.exponent Elkies28.K28Z015.datum930.exponent
    Elkies28.K28Z015.datum928.root Elkies28.K28Z015.datum929.root Elkies28.K28Z015.datum930.root
    63345 63346 63347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum928 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum928 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum928 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum929 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum929 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum930 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum930 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144204) =
      [(63345, 2), (63346, 2), (63347, 2)])

/-- Fully split scalar CSR row 144205, above 794203. -/
theorem row_144205 : ordinaryPi (FullData.A.row (144205 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794203) := ⟨Elkies28.K28Z015.datum933.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144205 : Fin 149155) 794203
    Elkies28.K28Z015.datum933.translatedRoot Elkies28.K28Z015.datum934.translatedRoot Elkies28.K28Z015.datum935.translatedRoot
    Elkies28.K28Z015.datum933.exponent Elkies28.K28Z015.datum934.exponent Elkies28.K28Z015.datum935.exponent
    Elkies28.K28Z015.datum933.root Elkies28.K28Z015.datum934.root Elkies28.K28Z015.datum935.root
    63350 63351 63352
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum933 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum933 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum933 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum934 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum934 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum934 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum935 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum935 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum935 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63352, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144205) =
      [(63350, 2), (63351, 2), (63352, 2)])

/-- Fully split scalar CSR row 144206, above 794239. -/
theorem row_144206 : ordinaryPi (FullData.A.row (144206 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794239) := ⟨Elkies28.K28Z015.datum937.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144206 : Fin 149155) 794239
    Elkies28.K28Z015.datum937.translatedRoot Elkies28.K28Z015.datum938.translatedRoot Elkies28.K28Z015.datum939.translatedRoot
    Elkies28.K28Z015.datum937.exponent Elkies28.K28Z015.datum938.exponent Elkies28.K28Z015.datum939.exponent
    Elkies28.K28Z015.datum937.root Elkies28.K28Z015.datum938.root Elkies28.K28Z015.datum939.root
    63354 63355 63356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum937 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum937 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum937 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum938 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum938 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum938 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum939 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum939 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum939 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144206) =
      [(63354, 2), (63355, 2), (63356, 2)])

/-- Fully split scalar CSR row 144207, above 794249. -/
theorem row_144207 : ordinaryPi (FullData.A.row (144207 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794249) := ⟨Elkies28.K28Z015.datum940.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144207 : Fin 149155) 794249
    Elkies28.K28Z015.datum940.translatedRoot Elkies28.K28Z015.datum941.translatedRoot Elkies28.K28Z015.datum942.translatedRoot
    Elkies28.K28Z015.datum940.exponent Elkies28.K28Z015.datum941.exponent Elkies28.K28Z015.datum942.exponent
    Elkies28.K28Z015.datum940.root Elkies28.K28Z015.datum941.root Elkies28.K28Z015.datum942.root
    63357 63358 63359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum940 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum940 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum940 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum941 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum941 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum941 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum942 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum942 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum942 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144207) =
      [(63357, 2), (63358, 2), (63359, 2)])

/-- Fully split scalar CSR row 144208, above 794327. -/
theorem row_144208 : ordinaryPi (FullData.A.row (144208 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794327) := ⟨Elkies28.K28Z015.datum943.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144208 : Fin 149155) 794327
    Elkies28.K28Z015.datum943.translatedRoot Elkies28.K28Z015.datum944.translatedRoot Elkies28.K28Z015.datum945.translatedRoot
    Elkies28.K28Z015.datum943.exponent Elkies28.K28Z015.datum944.exponent Elkies28.K28Z015.datum945.exponent
    Elkies28.K28Z015.datum943.root Elkies28.K28Z015.datum944.root Elkies28.K28Z015.datum945.root
    63360 63361 63362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum943 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum943 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum943 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum944 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum944 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum944 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum945 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum945 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum945 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144208) =
      [(63360, 2), (63361, 2), (63362, 2)])

/-- Fully split scalar CSR row 144209, above 794407. -/
theorem row_144209 : ordinaryPi (FullData.A.row (144209 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794407) := ⟨Elkies28.K28Z015.datum950.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144209 : Fin 149155) 794407
    Elkies28.K28Z015.datum950.translatedRoot Elkies28.K28Z015.datum951.translatedRoot Elkies28.K28Z015.datum952.translatedRoot
    Elkies28.K28Z015.datum950.exponent Elkies28.K28Z015.datum951.exponent Elkies28.K28Z015.datum952.exponent
    Elkies28.K28Z015.datum950.root Elkies28.K28Z015.datum951.root Elkies28.K28Z015.datum952.root
    63367 63368 63369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum950 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum950 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum950 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum951 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum951 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum951 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum952 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum952 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum952 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144209) =
      [(63367, 2), (63368, 2), (63369, 2)])

/-- Fully split scalar CSR row 144210, above 794471. -/
theorem row_144210 : ordinaryPi (FullData.A.row (144210 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794471) := ⟨Elkies28.K28Z015.datum955.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144210 : Fin 149155) 794471
    Elkies28.K28Z015.datum955.translatedRoot Elkies28.K28Z015.datum956.translatedRoot Elkies28.K28Z015.datum957.translatedRoot
    Elkies28.K28Z015.datum955.exponent Elkies28.K28Z015.datum956.exponent Elkies28.K28Z015.datum957.exponent
    Elkies28.K28Z015.datum955.root Elkies28.K28Z015.datum956.root Elkies28.K28Z015.datum957.root
    63372 63373 63374
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum955 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum955 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum955 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum955 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum955 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63372, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum956 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum956 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum956 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum956 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum956 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum957 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum957 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum957 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum957 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum957 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63374, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144210) =
      [(63372, 2), (63373, 2), (63374, 2)])

/-- Fully split scalar CSR row 144211, above 794477. -/
theorem row_144211 : ordinaryPi (FullData.A.row (144211 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794477) := ⟨Elkies28.K28Z015.datum958.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144211 : Fin 149155) 794477
    Elkies28.K28Z015.datum958.translatedRoot Elkies28.K28Z015.datum959.translatedRoot Elkies28.K28Z015.datum960.translatedRoot
    Elkies28.K28Z015.datum958.exponent Elkies28.K28Z015.datum959.exponent Elkies28.K28Z015.datum960.exponent
    Elkies28.K28Z015.datum958.root Elkies28.K28Z015.datum959.root Elkies28.K28Z015.datum960.root
    63375 63376 63377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum958 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum958 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum958 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum958 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum958 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum959 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum959 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum959 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum960 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum960 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum960 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144211) =
      [(63375, 2), (63376, 2), (63377, 2)])

/-- Fully split scalar CSR row 144212, above 794531. -/
theorem row_144212 : ordinaryPi (FullData.A.row (144212 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794531) := ⟨Elkies28.K28Z015.datum964.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144212 : Fin 149155) 794531
    Elkies28.K28Z015.datum964.translatedRoot Elkies28.K28Z015.datum965.translatedRoot Elkies28.K28Z015.datum966.translatedRoot
    Elkies28.K28Z015.datum964.exponent Elkies28.K28Z015.datum965.exponent Elkies28.K28Z015.datum966.exponent
    Elkies28.K28Z015.datum964.root Elkies28.K28Z015.datum965.root Elkies28.K28Z015.datum966.root
    63381 63382 63383
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum964 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum964 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum964 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum965 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum965 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum965 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum965 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum965 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63382, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum966 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum966 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum966 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63383, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144212) =
      [(63381, 2), (63382, 2), (63383, 2)])

/-- Fully split scalar CSR row 144213, above 794551. -/
theorem row_144213 : ordinaryPi (FullData.A.row (144213 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794551) := ⟨Elkies28.K28Z015.datum969.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144213 : Fin 149155) 794551
    Elkies28.K28Z015.datum969.translatedRoot Elkies28.K28Z015.datum970.translatedRoot Elkies28.K28Z015.datum971.translatedRoot
    Elkies28.K28Z015.datum969.exponent Elkies28.K28Z015.datum970.exponent Elkies28.K28Z015.datum971.exponent
    Elkies28.K28Z015.datum969.root Elkies28.K28Z015.datum970.root Elkies28.K28Z015.datum971.root
    63386 63387 63388
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum969 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum969 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum969 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum970 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum970 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum970 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum970 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum970 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum971 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum971 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum971 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63388, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144213) =
      [(63386, 2), (63387, 2), (63388, 2)])

/-- Fully split scalar CSR row 144214, above 794557. -/
theorem row_144214 : ordinaryPi (FullData.A.row (144214 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794557) := ⟨Elkies28.K28Z015.datum972.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144214 : Fin 149155) 794557
    Elkies28.K28Z015.datum972.translatedRoot Elkies28.K28Z015.datum973.translatedRoot Elkies28.K28Z015.datum974.translatedRoot
    Elkies28.K28Z015.datum972.exponent Elkies28.K28Z015.datum973.exponent Elkies28.K28Z015.datum974.exponent
    Elkies28.K28Z015.datum972.root Elkies28.K28Z015.datum973.root Elkies28.K28Z015.datum974.root
    63389 63390 63391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum972 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum972 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum972 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum973 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum973 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum973 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum974 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum974 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum974 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144214) =
      [(63389, 2), (63390, 2), (63391, 2)])

/-- Fully split scalar CSR row 144215, above 794593. -/
theorem row_144215 : ordinaryPi (FullData.A.row (144215 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794593) := ⟨Elkies28.K28Z015.datum977.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144215 : Fin 149155) 794593
    Elkies28.K28Z015.datum977.translatedRoot Elkies28.K28Z015.datum978.translatedRoot Elkies28.K28Z015.datum979.translatedRoot
    Elkies28.K28Z015.datum977.exponent Elkies28.K28Z015.datum978.exponent Elkies28.K28Z015.datum979.exponent
    Elkies28.K28Z015.datum977.root Elkies28.K28Z015.datum978.root Elkies28.K28Z015.datum979.root
    63394 63395 63396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum977 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum977 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum978 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum978 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum978 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum979 ∈ Elkies28.K28C316.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum979 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum979 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144215) =
      [(63394, 2), (63395, 2), (63396, 2)])

/-- Fully split scalar CSR row 144216, above 794831. -/
theorem row_144216 : ordinaryPi (FullData.A.row (144216 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794831) := ⟨Elkies28.K28Z015.datum988.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144216 : Fin 149155) 794831
    Elkies28.K28Z015.datum988.translatedRoot Elkies28.K28Z015.datum989.translatedRoot Elkies28.K28Z015.datum990.translatedRoot
    Elkies28.K28Z015.datum988.exponent Elkies28.K28Z015.datum989.exponent Elkies28.K28Z015.datum990.exponent
    Elkies28.K28Z015.datum988.root Elkies28.K28Z015.datum989.root Elkies28.K28Z015.datum990.root
    63405 63406 63407
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum988 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum988 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum988 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum989 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum989 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum989 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum990 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum990 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum990 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63407, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144216) =
      [(63405, 2), (63406, 2), (63407, 2)])

/-- Fully split scalar CSR row 144217, above 794879. -/
theorem row_144217 : ordinaryPi (FullData.A.row (144217 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 794879) := ⟨Elkies28.K28Z015.datum991.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144217 : Fin 149155) 794879
    Elkies28.K28Z015.datum991.translatedRoot Elkies28.K28Z015.datum992.translatedRoot Elkies28.K28Z015.datum993.translatedRoot
    Elkies28.K28Z015.datum991.exponent Elkies28.K28Z015.datum992.exponent Elkies28.K28Z015.datum993.exponent
    Elkies28.K28Z015.datum991.root Elkies28.K28Z015.datum992.root Elkies28.K28Z015.datum993.root
    63408 63409 63410
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum991 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum991 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum991 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum992 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum992 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum992 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum993 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum993 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum993 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63410, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144217) =
      [(63408, 2), (63409, 2), (63410, 2)])

/-- Fully split scalar CSR row 144218, above 795007. -/
theorem row_144218 : ordinaryPi (FullData.A.row (144218 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795007) := ⟨Elkies28.K28Z016.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144218 : Fin 149155) 795007
    Elkies28.K28Z016.datum001.translatedRoot Elkies28.K28Z016.datum002.translatedRoot Elkies28.K28Z016.datum003.translatedRoot
    Elkies28.K28Z016.datum001.exponent Elkies28.K28Z016.datum002.exponent Elkies28.K28Z016.datum003.exponent
    Elkies28.K28Z016.datum001.root Elkies28.K28Z016.datum002.root Elkies28.K28Z016.datum003.root
    63418 63419 63420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum001 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum001 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum001 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum002 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum002 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum003 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum003 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum003 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144218) =
      [(63418, 2), (63419, 2), (63420, 2)])

/-- Fully split scalar CSR row 144219, above 795079. -/
theorem row_144219 : ordinaryPi (FullData.A.row (144219 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795079) := ⟨Elkies28.K28Z016.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144219 : Fin 149155) 795079
    Elkies28.K28Z016.datum006.translatedRoot Elkies28.K28Z016.datum007.translatedRoot Elkies28.K28Z016.datum008.translatedRoot
    Elkies28.K28Z016.datum006.exponent Elkies28.K28Z016.datum007.exponent Elkies28.K28Z016.datum008.exponent
    Elkies28.K28Z016.datum006.root Elkies28.K28Z016.datum007.root Elkies28.K28Z016.datum008.root
    63423 63424 63425
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum006 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum006 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum006 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum007 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum007 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum007 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum008 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum008 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum008 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63425, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144219) =
      [(63423, 2), (63424, 2), (63425, 2)])

/-- Fully split scalar CSR row 144220, above 795187. -/
theorem row_144220 : ordinaryPi (FullData.A.row (144220 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795187) := ⟨Elkies28.K28Z016.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144220 : Fin 149155) 795187
    Elkies28.K28Z016.datum014.translatedRoot Elkies28.K28Z016.datum015.translatedRoot Elkies28.K28Z016.datum016.translatedRoot
    Elkies28.K28Z016.datum014.exponent Elkies28.K28Z016.datum015.exponent Elkies28.K28Z016.datum016.exponent
    Elkies28.K28Z016.datum014.root Elkies28.K28Z016.datum015.root Elkies28.K28Z016.datum016.root
    63431 63432 63433
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum014 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum014 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum014 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum015 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum015 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum015 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum016 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum016 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum016 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63433, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144220) =
      [(63431, 2), (63432, 2), (63433, 2)])

/-- Fully split scalar CSR row 144221, above 795203. -/
theorem row_144221 : ordinaryPi (FullData.A.row (144221 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795203) := ⟨Elkies28.K28Z016.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144221 : Fin 149155) 795203
    Elkies28.K28Z016.datum017.translatedRoot Elkies28.K28Z016.datum018.translatedRoot Elkies28.K28Z016.datum019.translatedRoot
    Elkies28.K28Z016.datum017.exponent Elkies28.K28Z016.datum018.exponent Elkies28.K28Z016.datum019.exponent
    Elkies28.K28Z016.datum017.root Elkies28.K28Z016.datum018.root Elkies28.K28Z016.datum019.root
    63434 63435 63436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum017 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum017 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum017 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum018 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum018 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum018 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum019 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum019 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum019 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144221) =
      [(63434, 2), (63435, 2), (63436, 2)])

/-- Fully split scalar CSR row 144222, above 795217. -/
theorem row_144222 : ordinaryPi (FullData.A.row (144222 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795217) := ⟨Elkies28.K28Z016.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144222 : Fin 149155) 795217
    Elkies28.K28Z016.datum020.translatedRoot Elkies28.K28Z016.datum021.translatedRoot Elkies28.K28Z016.datum022.translatedRoot
    Elkies28.K28Z016.datum020.exponent Elkies28.K28Z016.datum021.exponent Elkies28.K28Z016.datum022.exponent
    Elkies28.K28Z016.datum020.root Elkies28.K28Z016.datum021.root Elkies28.K28Z016.datum022.root
    63437 63438 63439
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum020 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum020 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum020 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum021 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum021 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum021 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63438, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum022 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum022 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum022 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63439, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144222) =
      [(63437, 2), (63438, 2), (63439, 2)])

/-- Fully split scalar CSR row 144223, above 795299. -/
theorem row_144223 : ordinaryPi (FullData.A.row (144223 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795299) := ⟨Elkies28.K28Z016.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144223 : Fin 149155) 795299
    Elkies28.K28Z016.datum027.translatedRoot Elkies28.K28Z016.datum028.translatedRoot Elkies28.K28Z016.datum029.translatedRoot
    Elkies28.K28Z016.datum027.exponent Elkies28.K28Z016.datum028.exponent Elkies28.K28Z016.datum029.exponent
    Elkies28.K28Z016.datum027.root Elkies28.K28Z016.datum028.root Elkies28.K28Z016.datum029.root
    63444 63445 63446
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum027 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum027 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum027 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum028 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum028 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum028 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63445, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum029 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum029 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum029 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63446, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144223) =
      [(63444, 2), (63445, 2), (63446, 2)])

/-- Fully split scalar CSR row 144224, above 795527. -/
theorem row_144224 : ordinaryPi (FullData.A.row (144224 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795527) := ⟨Elkies28.K28Z016.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144224 : Fin 149155) 795527
    Elkies28.K28Z016.datum041.translatedRoot Elkies28.K28Z016.datum042.translatedRoot Elkies28.K28Z016.datum043.translatedRoot
    Elkies28.K28Z016.datum041.exponent Elkies28.K28Z016.datum042.exponent Elkies28.K28Z016.datum043.exponent
    Elkies28.K28Z016.datum041.root Elkies28.K28Z016.datum042.root Elkies28.K28Z016.datum043.root
    63458 63459 63460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum041 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum041 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum041 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum042 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum042 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum042 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum043 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum043 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144224) =
      [(63458, 2), (63459, 2), (63460, 2)])

/-- Fully split scalar CSR row 144225, above 795581. -/
theorem row_144225 : ordinaryPi (FullData.A.row (144225 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795581) := ⟨Elkies28.K28Z016.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144225 : Fin 149155) 795581
    Elkies28.K28Z016.datum046.translatedRoot Elkies28.K28Z016.datum047.translatedRoot Elkies28.K28Z016.datum048.translatedRoot
    Elkies28.K28Z016.datum046.exponent Elkies28.K28Z016.datum047.exponent Elkies28.K28Z016.datum048.exponent
    Elkies28.K28Z016.datum046.root Elkies28.K28Z016.datum047.root Elkies28.K28Z016.datum048.root
    63463 63464 63465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum046 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum046 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum046 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum047 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum047 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum047 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum048 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum048 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum048 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144225) =
      [(63463, 2), (63464, 2), (63465, 2)])

/-- Fully split scalar CSR row 144226, above 795601. -/
theorem row_144226 : ordinaryPi (FullData.A.row (144226 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795601) := ⟨Elkies28.K28Z016.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144226 : Fin 149155) 795601
    Elkies28.K28Z016.datum050.translatedRoot Elkies28.K28Z016.datum051.translatedRoot Elkies28.K28Z016.datum052.translatedRoot
    Elkies28.K28Z016.datum050.exponent Elkies28.K28Z016.datum051.exponent Elkies28.K28Z016.datum052.exponent
    Elkies28.K28Z016.datum050.root Elkies28.K28Z016.datum051.root Elkies28.K28Z016.datum052.root
    63467 63468 63469
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum050 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum050 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum050 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum051 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum051 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum051 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum052 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum052 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum052 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63469, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144226) =
      [(63467, 2), (63468, 2), (63469, 2)])

/-- Fully split scalar CSR row 144227, above 795647. -/
theorem row_144227 : ordinaryPi (FullData.A.row (144227 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795647) := ⟨Elkies28.K28Z016.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144227 : Fin 149155) 795647
    Elkies28.K28Z016.datum054.translatedRoot Elkies28.K28Z016.datum055.translatedRoot Elkies28.K28Z016.datum056.translatedRoot
    Elkies28.K28Z016.datum054.exponent Elkies28.K28Z016.datum055.exponent Elkies28.K28Z016.datum056.exponent
    Elkies28.K28Z016.datum054.root Elkies28.K28Z016.datum055.root Elkies28.K28Z016.datum056.root
    63471 63472 63473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum054 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum054 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum054 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum055 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum055 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum055 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum056 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum056 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum056 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144227) =
      [(63471, 2), (63472, 2), (63473, 2)])

/-- Fully split scalar CSR row 144228, above 795703. -/
theorem row_144228 : ordinaryPi (FullData.A.row (144228 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795703) := ⟨Elkies28.K28Z016.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144228 : Fin 149155) 795703
    Elkies28.K28Z016.datum061.translatedRoot Elkies28.K28Z016.datum062.translatedRoot Elkies28.K28Z016.datum063.translatedRoot
    Elkies28.K28Z016.datum061.exponent Elkies28.K28Z016.datum062.exponent Elkies28.K28Z016.datum063.exponent
    Elkies28.K28Z016.datum061.root Elkies28.K28Z016.datum062.root Elkies28.K28Z016.datum063.root
    63478 63479 63480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum061 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum061 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum061 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum062 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum062 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum062 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum063 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum063 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum063 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144228) =
      [(63478, 2), (63479, 2), (63480, 2)])

/-- Fully split scalar CSR row 144229, above 795763. -/
theorem row_144229 : ordinaryPi (FullData.A.row (144229 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795763) := ⟨Elkies28.K28Z016.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144229 : Fin 149155) 795763
    Elkies28.K28Z016.datum067.translatedRoot Elkies28.K28Z016.datum068.translatedRoot Elkies28.K28Z016.datum069.translatedRoot
    Elkies28.K28Z016.datum067.exponent Elkies28.K28Z016.datum068.exponent Elkies28.K28Z016.datum069.exponent
    Elkies28.K28Z016.datum067.root Elkies28.K28Z016.datum068.root Elkies28.K28Z016.datum069.root
    63484 63485 63486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum067 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum067 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum067 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum068 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum068 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum068 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum069 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum069 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum069 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144229) =
      [(63484, 2), (63485, 2), (63486, 2)])

/-- Fully split scalar CSR row 144230, above 795803. -/
theorem row_144230 : ordinaryPi (FullData.A.row (144230 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795803) := ⟨Elkies28.K28Z016.datum073.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144230 : Fin 149155) 795803
    Elkies28.K28Z016.datum073.translatedRoot Elkies28.K28Z016.datum074.translatedRoot Elkies28.K28Z016.datum075.translatedRoot
    Elkies28.K28Z016.datum073.exponent Elkies28.K28Z016.datum074.exponent Elkies28.K28Z016.datum075.exponent
    Elkies28.K28Z016.datum073.root Elkies28.K28Z016.datum074.root Elkies28.K28Z016.datum075.root
    63490 63491 63492
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum073 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum073 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum073 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum074 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum074 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum074 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum075 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum075 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum075 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum075 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum075 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63492, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144230) =
      [(63490, 2), (63491, 2), (63492, 2)])

/-- Fully split scalar CSR row 144231, above 795913. -/
theorem row_144231 : ordinaryPi (FullData.A.row (144231 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795913) := ⟨Elkies28.K28Z016.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144231 : Fin 149155) 795913
    Elkies28.K28Z016.datum079.translatedRoot Elkies28.K28Z016.datum080.translatedRoot Elkies28.K28Z016.datum081.translatedRoot
    Elkies28.K28Z016.datum079.exponent Elkies28.K28Z016.datum080.exponent Elkies28.K28Z016.datum081.exponent
    Elkies28.K28Z016.datum079.root Elkies28.K28Z016.datum080.root Elkies28.K28Z016.datum081.root
    63496 63497 63498
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum079 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum079 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum079 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum080 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum080 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum080 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum081 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum081 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum081 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63498, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144231) =
      [(63496, 2), (63497, 2), (63498, 2)])

/-- Fully split scalar CSR row 144232, above 795941. -/
theorem row_144232 : ordinaryPi (FullData.A.row (144232 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795941) := ⟨Elkies28.K28Z016.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144232 : Fin 149155) 795941
    Elkies28.K28Z016.datum083.translatedRoot Elkies28.K28Z016.datum084.translatedRoot Elkies28.K28Z016.datum085.translatedRoot
    Elkies28.K28Z016.datum083.exponent Elkies28.K28Z016.datum084.exponent Elkies28.K28Z016.datum085.exponent
    Elkies28.K28Z016.datum083.root Elkies28.K28Z016.datum084.root Elkies28.K28Z016.datum085.root
    63500 63501 63502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum083 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum083 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum083 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum084 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum084 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum084 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum085 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum085 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum085 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144232) =
      [(63500, 2), (63501, 2), (63502, 2)])

/-- Fully split scalar CSR row 144233, above 795997. -/
theorem row_144233 : ordinaryPi (FullData.A.row (144233 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 795997) := ⟨Elkies28.K28Z016.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144233 : Fin 149155) 795997
    Elkies28.K28Z016.datum089.translatedRoot Elkies28.K28Z016.datum090.translatedRoot Elkies28.K28Z016.datum091.translatedRoot
    Elkies28.K28Z016.datum089.exponent Elkies28.K28Z016.datum090.exponent Elkies28.K28Z016.datum091.exponent
    Elkies28.K28Z016.datum089.root Elkies28.K28Z016.datum090.root Elkies28.K28Z016.datum091.root
    63506 63507 63508
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum089 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum089 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum089 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum090 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum090 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum090 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum091 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum091 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum091 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63508, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144233) =
      [(63506, 2), (63507, 2), (63508, 2)])

/-- Fully split scalar CSR row 144234, above 796063. -/
theorem row_144234 : ordinaryPi (FullData.A.row (144234 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796063) := ⟨Elkies28.K28Z016.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144234 : Fin 149155) 796063
    Elkies28.K28Z016.datum093.translatedRoot Elkies28.K28Z016.datum094.translatedRoot Elkies28.K28Z016.datum095.translatedRoot
    Elkies28.K28Z016.datum093.exponent Elkies28.K28Z016.datum094.exponent Elkies28.K28Z016.datum095.exponent
    Elkies28.K28Z016.datum093.root Elkies28.K28Z016.datum094.root Elkies28.K28Z016.datum095.root
    63510 63511 63512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum093 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum093 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum093 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum094 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum094 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum094 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum095 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum095 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum095 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144234) =
      [(63510, 2), (63511, 2), (63512, 2)])

/-- Fully split scalar CSR row 144235, above 796171. -/
theorem row_144235 : ordinaryPi (FullData.A.row (144235 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796171) := ⟨Elkies28.K28Z016.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144235 : Fin 149155) 796171
    Elkies28.K28Z016.datum101.translatedRoot Elkies28.K28Z016.datum102.translatedRoot Elkies28.K28Z016.datum103.translatedRoot
    Elkies28.K28Z016.datum101.exponent Elkies28.K28Z016.datum102.exponent Elkies28.K28Z016.datum103.exponent
    Elkies28.K28Z016.datum101.root Elkies28.K28Z016.datum102.root Elkies28.K28Z016.datum103.root
    63518 63519 63520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum101 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum101 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum101 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum102 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum102 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum102 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum103 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum103 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum103 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144235) =
      [(63518, 2), (63519, 2), (63520, 2)])

/-- Fully split scalar CSR row 144236, above 796181. -/
theorem row_144236 : ordinaryPi (FullData.A.row (144236 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796181) := ⟨Elkies28.K28Z016.datum104.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144236 : Fin 149155) 796181
    Elkies28.K28Z016.datum104.translatedRoot Elkies28.K28Z016.datum105.translatedRoot Elkies28.K28Z016.datum106.translatedRoot
    Elkies28.K28Z016.datum104.exponent Elkies28.K28Z016.datum105.exponent Elkies28.K28Z016.datum106.exponent
    Elkies28.K28Z016.datum104.root Elkies28.K28Z016.datum105.root Elkies28.K28Z016.datum106.root
    63521 63522 63523
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum104 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum104 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum104 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum105 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum105 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum106 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum106 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum106 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63523, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144236) =
      [(63521, 2), (63522, 2), (63523, 2)])

/-- Fully split scalar CSR row 144237, above 796217. -/
theorem row_144237 : ordinaryPi (FullData.A.row (144237 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796217) := ⟨Elkies28.K28Z016.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144237 : Fin 149155) 796217
    Elkies28.K28Z016.datum108.translatedRoot Elkies28.K28Z016.datum109.translatedRoot Elkies28.K28Z016.datum110.translatedRoot
    Elkies28.K28Z016.datum108.exponent Elkies28.K28Z016.datum109.exponent Elkies28.K28Z016.datum110.exponent
    Elkies28.K28Z016.datum108.root Elkies28.K28Z016.datum109.root Elkies28.K28Z016.datum110.root
    63525 63526 63527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum108 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum108 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum108 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum109 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum109 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum109 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum110 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum110 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum110 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144237) =
      [(63525, 2), (63526, 2), (63527, 2)])

/-- Fully split scalar CSR row 144238, above 796493. -/
theorem row_144238 : ordinaryPi (FullData.A.row (144238 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796493) := ⟨Elkies28.K28Z016.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144238 : Fin 149155) 796493
    Elkies28.K28Z016.datum121.translatedRoot Elkies28.K28Z016.datum122.translatedRoot Elkies28.K28Z016.datum123.translatedRoot
    Elkies28.K28Z016.datum121.exponent Elkies28.K28Z016.datum122.exponent Elkies28.K28Z016.datum123.exponent
    Elkies28.K28Z016.datum121.root Elkies28.K28Z016.datum122.root Elkies28.K28Z016.datum123.root
    63538 63539 63540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum121 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum121 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum121 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum122 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum122 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum122 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum123 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum123 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum123 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144238) =
      [(63538, 2), (63539, 2), (63540, 2)])

/-- Fully split scalar CSR row 144239, above 796561. -/
theorem row_144239 : ordinaryPi (FullData.A.row (144239 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796561) := ⟨Elkies28.K28Z016.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144239 : Fin 149155) 796561
    Elkies28.K28Z016.datum126.translatedRoot Elkies28.K28Z016.datum127.translatedRoot Elkies28.K28Z016.datum128.translatedRoot
    Elkies28.K28Z016.datum126.exponent Elkies28.K28Z016.datum127.exponent Elkies28.K28Z016.datum128.exponent
    Elkies28.K28Z016.datum126.root Elkies28.K28Z016.datum127.root Elkies28.K28Z016.datum128.root
    63543 63544 63545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum126 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum126 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum127 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum127 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum127 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum128 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum128 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum128 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144239) =
      [(63543, 2), (63544, 2), (63545, 2)])

/-- Fully split scalar CSR row 144240, above 796591. -/
theorem row_144240 : ordinaryPi (FullData.A.row (144240 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796591) := ⟨Elkies28.K28Z016.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144240 : Fin 149155) 796591
    Elkies28.K28Z016.datum130.translatedRoot Elkies28.K28Z016.datum131.translatedRoot Elkies28.K28Z016.datum132.translatedRoot
    Elkies28.K28Z016.datum130.exponent Elkies28.K28Z016.datum131.exponent Elkies28.K28Z016.datum132.exponent
    Elkies28.K28Z016.datum130.root Elkies28.K28Z016.datum131.root Elkies28.K28Z016.datum132.root
    63547 63548 63549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum130 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum130 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum130 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum131 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum131 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum131 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum132 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum132 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum132 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144240) =
      [(63547, 2), (63548, 2), (63549, 2)])

/-- Fully split scalar CSR row 144241, above 796619. -/
theorem row_144241 : ordinaryPi (FullData.A.row (144241 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796619) := ⟨Elkies28.K28Z016.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144241 : Fin 149155) 796619
    Elkies28.K28Z016.datum133.translatedRoot Elkies28.K28Z016.datum134.translatedRoot Elkies28.K28Z016.datum135.translatedRoot
    Elkies28.K28Z016.datum133.exponent Elkies28.K28Z016.datum134.exponent Elkies28.K28Z016.datum135.exponent
    Elkies28.K28Z016.datum133.root Elkies28.K28Z016.datum134.root Elkies28.K28Z016.datum135.root
    63550 63551 63552
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum133 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum133 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum133 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum134 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum134 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum134 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum135 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum135 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum135 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63552, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144241) =
      [(63550, 2), (63551, 2), (63552, 2)])

/-- Fully split scalar CSR row 144242, above 796687. -/
theorem row_144242 : ordinaryPi (FullData.A.row (144242 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796687) := ⟨Elkies28.K28Z016.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144242 : Fin 149155) 796687
    Elkies28.K28Z016.datum138.translatedRoot Elkies28.K28Z016.datum139.translatedRoot Elkies28.K28Z016.datum140.translatedRoot
    Elkies28.K28Z016.datum138.exponent Elkies28.K28Z016.datum139.exponent Elkies28.K28Z016.datum140.exponent
    Elkies28.K28Z016.datum138.root Elkies28.K28Z016.datum139.root Elkies28.K28Z016.datum140.root
    63555 63556 63557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum138 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum138 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum138 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum139 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum139 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum139 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum140 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum140 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum140 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144242) =
      [(63555, 2), (63556, 2), (63557, 2)])

/-- Fully split scalar CSR row 144243, above 796709. -/
theorem row_144243 : ordinaryPi (FullData.A.row (144243 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796709) := ⟨Elkies28.K28Z016.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144243 : Fin 149155) 796709
    Elkies28.K28Z016.datum142.translatedRoot Elkies28.K28Z016.datum143.translatedRoot Elkies28.K28Z016.datum144.translatedRoot
    Elkies28.K28Z016.datum142.exponent Elkies28.K28Z016.datum143.exponent Elkies28.K28Z016.datum144.exponent
    Elkies28.K28Z016.datum142.root Elkies28.K28Z016.datum143.root Elkies28.K28Z016.datum144.root
    63559 63560 63561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum142 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum142 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum142 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum143 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum143 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum143 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum144 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum144 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum144 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144243) =
      [(63559, 2), (63560, 2), (63561, 2)])

/-- Fully split scalar CSR row 144244, above 796801. -/
theorem row_144244 : ordinaryPi (FullData.A.row (144244 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 796801) := ⟨Elkies28.K28Z016.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144244 : Fin 149155) 796801
    Elkies28.K28Z016.datum152.translatedRoot Elkies28.K28Z016.datum153.translatedRoot Elkies28.K28Z016.datum154.translatedRoot
    Elkies28.K28Z016.datum152.exponent Elkies28.K28Z016.datum153.exponent Elkies28.K28Z016.datum154.exponent
    Elkies28.K28Z016.datum152.root Elkies28.K28Z016.datum153.root Elkies28.K28Z016.datum154.root
    63569 63570 63571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum152 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum152 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum152 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum153 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum153 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum153 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum154 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum154 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum154 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144244) =
      [(63569, 2), (63570, 2), (63571, 2)])

/-- Fully split scalar CSR row 144245, above 797003. -/
theorem row_144245 : ordinaryPi (FullData.A.row (144245 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 797003) := ⟨Elkies28.K28Z016.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (144245 : Fin 149155) 797003
    Elkies28.K28Z016.datum164.translatedRoot Elkies28.K28Z016.datum165.translatedRoot Elkies28.K28Z016.datum166.translatedRoot
    Elkies28.K28Z016.datum164.exponent Elkies28.K28Z016.datum165.exponent Elkies28.K28Z016.datum166.exponent
    Elkies28.K28Z016.datum164.root Elkies28.K28Z016.datum165.root Elkies28.K28Z016.datum166.root
    63581 63582 63583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum164 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum164 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum164 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum165 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum165 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum165 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum166 ∈ Elkies28.K28C317.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum166 ∈ Elkies28.K28T00N039.rawData := by
        rw [Elkies28.K28T00N039.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum166 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨63583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 144245) =
      [(63581, 2), (63582, 2), (63583, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
