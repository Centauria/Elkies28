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
/-- Fully split scalar CSR row 142346, above 642737. -/
theorem row_142346 : ordinaryPi (FullData.A.row (142346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 642737) := ⟨Elkies28.K28Z004.datum714.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142346 : Fin 149155) 642737
    Elkies28.K28Z004.datum714.translatedRoot Elkies28.K28Z004.datum715.translatedRoot Elkies28.K28Z004.datum716.translatedRoot
    Elkies28.K28Z004.datum714.exponent Elkies28.K28Z004.datum715.exponent Elkies28.K28Z004.datum716.exponent
    Elkies28.K28Z004.datum714.root Elkies28.K28Z004.datum715.root Elkies28.K28Z004.datum716.root
    52131 52132 52133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum714 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum714 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum714 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum715 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum715 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum715 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum716 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum716 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum716 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142346) =
      [(52131, 2), (52132, 2), (52133, 2)])

/-- Fully split scalar CSR row 142347, above 642997. -/
theorem row_142347 : ordinaryPi (FullData.A.row (142347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 642997) := ⟨Elkies28.K28Z004.datum731.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142347 : Fin 149155) 642997
    Elkies28.K28Z004.datum731.translatedRoot Elkies28.K28Z004.datum732.translatedRoot Elkies28.K28Z004.datum733.translatedRoot
    Elkies28.K28Z004.datum731.exponent Elkies28.K28Z004.datum732.exponent Elkies28.K28Z004.datum733.exponent
    Elkies28.K28Z004.datum731.root Elkies28.K28Z004.datum732.root Elkies28.K28Z004.datum733.root
    52148 52149 52150
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum731 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum731 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum731 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52148, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum732 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum732 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum732 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum732 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum732 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum733 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum733 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum733 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52150, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142347) =
      [(52148, 2), (52149, 2), (52150, 2)])

/-- Fully split scalar CSR row 142348, above 643217. -/
theorem row_142348 : ordinaryPi (FullData.A.row (142348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643217) := ⟨Elkies28.K28Z004.datum743.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142348 : Fin 149155) 643217
    Elkies28.K28Z004.datum743.translatedRoot Elkies28.K28Z004.datum744.translatedRoot Elkies28.K28Z004.datum745.translatedRoot
    Elkies28.K28Z004.datum743.exponent Elkies28.K28Z004.datum744.exponent Elkies28.K28Z004.datum745.exponent
    Elkies28.K28Z004.datum743.root Elkies28.K28Z004.datum744.root Elkies28.K28Z004.datum745.root
    52160 52161 52162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum743 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum743 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum743 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum744 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum744 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum744 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum745 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum745 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum745 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142348) =
      [(52160, 2), (52161, 2), (52162, 2)])

/-- Fully split scalar CSR row 142349, above 643243. -/
theorem row_142349 : ordinaryPi (FullData.A.row (142349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643243) := ⟨Elkies28.K28Z004.datum747.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142349 : Fin 149155) 643243
    Elkies28.K28Z004.datum747.translatedRoot Elkies28.K28Z004.datum748.translatedRoot Elkies28.K28Z004.datum749.translatedRoot
    Elkies28.K28Z004.datum747.exponent Elkies28.K28Z004.datum748.exponent Elkies28.K28Z004.datum749.exponent
    Elkies28.K28Z004.datum747.root Elkies28.K28Z004.datum748.root Elkies28.K28Z004.datum749.root
    52164 52165 52166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum747 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum747 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum747 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum748 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum748 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum748 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum749 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum749 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum749 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142349) =
      [(52164, 2), (52165, 2), (52166, 2)])

/-- Fully split scalar CSR row 142350, above 643453. -/
theorem row_142350 : ordinaryPi (FullData.A.row (142350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643453) := ⟨Elkies28.K28Z004.datum754.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142350 : Fin 149155) 643453
    Elkies28.K28Z004.datum754.translatedRoot Elkies28.K28Z004.datum755.translatedRoot Elkies28.K28Z004.datum756.translatedRoot
    Elkies28.K28Z004.datum754.exponent Elkies28.K28Z004.datum755.exponent Elkies28.K28Z004.datum756.exponent
    Elkies28.K28Z004.datum754.root Elkies28.K28Z004.datum755.root Elkies28.K28Z004.datum756.root
    52171 52172 52173
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum754 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum754 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum754 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum754 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum754 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52171, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum755 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum755 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum755 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum755 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum755 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum756 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum756 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum756 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52173, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142350) =
      [(52171, 2), (52172, 2), (52173, 2)])

/-- Fully split scalar CSR row 142351, above 643507. -/
theorem row_142351 : ordinaryPi (FullData.A.row (142351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643507) := ⟨Elkies28.K28Z004.datum758.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142351 : Fin 149155) 643507
    Elkies28.K28Z004.datum758.translatedRoot Elkies28.K28Z004.datum759.translatedRoot Elkies28.K28Z004.datum760.translatedRoot
    Elkies28.K28Z004.datum758.exponent Elkies28.K28Z004.datum759.exponent Elkies28.K28Z004.datum760.exponent
    Elkies28.K28Z004.datum758.root Elkies28.K28Z004.datum759.root Elkies28.K28Z004.datum760.root
    52175 52176 52177
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum758 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum758 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum758 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum759 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum759 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum759 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum760 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum760 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum760 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52177, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142351) =
      [(52175, 2), (52176, 2), (52177, 2)])

/-- Fully split scalar CSR row 142352, above 643523. -/
theorem row_142352 : ordinaryPi (FullData.A.row (142352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643523) := ⟨Elkies28.K28Z004.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142352 : Fin 149155) 643523
    Elkies28.K28Z004.datum761.translatedRoot Elkies28.K28Z004.datum762.translatedRoot Elkies28.K28Z004.datum763.translatedRoot
    Elkies28.K28Z004.datum761.exponent Elkies28.K28Z004.datum762.exponent Elkies28.K28Z004.datum763.exponent
    Elkies28.K28Z004.datum761.root Elkies28.K28Z004.datum762.root Elkies28.K28Z004.datum763.root
    52178 52179 52180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum761 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum761 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum761 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum762 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum762 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum762 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum763 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum763 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum763 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142352) =
      [(52178, 2), (52179, 2), (52180, 2)])

/-- Fully split scalar CSR row 142353, above 643583. -/
theorem row_142353 : ordinaryPi (FullData.A.row (142353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643583) := ⟨Elkies28.K28Z004.datum766.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142353 : Fin 149155) 643583
    Elkies28.K28Z004.datum766.translatedRoot Elkies28.K28Z004.datum767.translatedRoot Elkies28.K28Z004.datum768.translatedRoot
    Elkies28.K28Z004.datum766.exponent Elkies28.K28Z004.datum767.exponent Elkies28.K28Z004.datum768.exponent
    Elkies28.K28Z004.datum766.root Elkies28.K28Z004.datum767.root Elkies28.K28Z004.datum768.root
    52183 52184 52185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum766 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum766 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum766 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum767 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum767 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum767 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum768 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum768 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum768 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142353) =
      [(52183, 2), (52184, 2), (52185, 2)])

/-- Fully split scalar CSR row 142354, above 643633. -/
theorem row_142354 : ordinaryPi (FullData.A.row (142354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643633) := ⟨Elkies28.K28Z004.datum771.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142354 : Fin 149155) 643633
    Elkies28.K28Z004.datum771.translatedRoot Elkies28.K28Z004.datum772.translatedRoot Elkies28.K28Z004.datum773.translatedRoot
    Elkies28.K28Z004.datum771.exponent Elkies28.K28Z004.datum772.exponent Elkies28.K28Z004.datum773.exponent
    Elkies28.K28Z004.datum771.root Elkies28.K28Z004.datum772.root Elkies28.K28Z004.datum773.root
    52188 52189 52190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum771 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum771 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum771 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum772 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum772 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum772 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum773 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum773 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum773 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142354) =
      [(52188, 2), (52189, 2), (52190, 2)])

/-- Fully split scalar CSR row 142355, above 643723. -/
theorem row_142355 : ordinaryPi (FullData.A.row (142355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643723) := ⟨Elkies28.K28Z004.datum780.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142355 : Fin 149155) 643723
    Elkies28.K28Z004.datum780.translatedRoot Elkies28.K28Z004.datum781.translatedRoot Elkies28.K28Z004.datum782.translatedRoot
    Elkies28.K28Z004.datum780.exponent Elkies28.K28Z004.datum781.exponent Elkies28.K28Z004.datum782.exponent
    Elkies28.K28Z004.datum780.root Elkies28.K28Z004.datum781.root Elkies28.K28Z004.datum782.root
    52197 52198 52199
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum780 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum780 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum780 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum781 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum781 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum781 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum781 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum781 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52198, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum782 ∈ Elkies28.K28C260.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum782 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum782 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52199, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142355) =
      [(52197, 2), (52198, 2), (52199, 2)])

/-- Fully split scalar CSR row 142356, above 643781. -/
theorem row_142356 : ordinaryPi (FullData.A.row (142356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643781) := ⟨Elkies28.K28Z004.datum785.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142356 : Fin 149155) 643781
    Elkies28.K28Z004.datum785.translatedRoot Elkies28.K28Z004.datum786.translatedRoot Elkies28.K28Z004.datum787.translatedRoot
    Elkies28.K28Z004.datum785.exponent Elkies28.K28Z004.datum786.exponent Elkies28.K28Z004.datum787.exponent
    Elkies28.K28Z004.datum785.root Elkies28.K28Z004.datum786.root Elkies28.K28Z004.datum787.root
    52202 52203 52204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum785 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum785 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum785 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum786 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum786 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum786 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum787 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum787 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum787 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum787 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum787 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142356) =
      [(52202, 2), (52203, 2), (52204, 2)])

/-- Fully split scalar CSR row 142357, above 643879. -/
theorem row_142357 : ordinaryPi (FullData.A.row (142357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643879) := ⟨Elkies28.K28Z004.datum790.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142357 : Fin 149155) 643879
    Elkies28.K28Z004.datum790.translatedRoot Elkies28.K28Z004.datum791.translatedRoot Elkies28.K28Z004.datum792.translatedRoot
    Elkies28.K28Z004.datum790.exponent Elkies28.K28Z004.datum791.exponent Elkies28.K28Z004.datum792.exponent
    Elkies28.K28Z004.datum790.root Elkies28.K28Z004.datum791.root Elkies28.K28Z004.datum792.root
    52207 52208 52209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum790 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum790 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum790 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum791 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum791 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum791 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum792 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum792 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum792 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum792 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum792 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142357) =
      [(52207, 2), (52208, 2), (52209, 2)])

/-- Fully split scalar CSR row 142358, above 643957. -/
theorem row_142358 : ordinaryPi (FullData.A.row (142358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 643957) := ⟨Elkies28.K28Z004.datum796.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142358 : Fin 149155) 643957
    Elkies28.K28Z004.datum796.translatedRoot Elkies28.K28Z004.datum797.translatedRoot Elkies28.K28Z004.datum798.translatedRoot
    Elkies28.K28Z004.datum796.exponent Elkies28.K28Z004.datum797.exponent Elkies28.K28Z004.datum798.exponent
    Elkies28.K28Z004.datum796.root Elkies28.K28Z004.datum797.root Elkies28.K28Z004.datum798.root
    52213 52214 52215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum796 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum796 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum796 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum797 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum797 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum797 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum798 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum798 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum798 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142358) =
      [(52213, 2), (52214, 2), (52215, 2)])

/-- Fully split scalar CSR row 142359, above 644057. -/
theorem row_142359 : ordinaryPi (FullData.A.row (142359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644057) := ⟨Elkies28.K28Z004.datum804.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142359 : Fin 149155) 644057
    Elkies28.K28Z004.datum804.translatedRoot Elkies28.K28Z004.datum805.translatedRoot Elkies28.K28Z004.datum806.translatedRoot
    Elkies28.K28Z004.datum804.exponent Elkies28.K28Z004.datum805.exponent Elkies28.K28Z004.datum806.exponent
    Elkies28.K28Z004.datum804.root Elkies28.K28Z004.datum805.root Elkies28.K28Z004.datum806.root
    52221 52222 52223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum804 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum804 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum804 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum805 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum805 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum805 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum806 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum806 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum806 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142359) =
      [(52221, 2), (52222, 2), (52223, 2)])

/-- Fully split scalar CSR row 142360, above 644117. -/
theorem row_142360 : ordinaryPi (FullData.A.row (142360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644117) := ⟨Elkies28.K28Z004.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142360 : Fin 149155) 644117
    Elkies28.K28Z004.datum809.translatedRoot Elkies28.K28Z004.datum810.translatedRoot Elkies28.K28Z004.datum811.translatedRoot
    Elkies28.K28Z004.datum809.exponent Elkies28.K28Z004.datum810.exponent Elkies28.K28Z004.datum811.exponent
    Elkies28.K28Z004.datum809.root Elkies28.K28Z004.datum810.root Elkies28.K28Z004.datum811.root
    52226 52227 52228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum809 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum809 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum809 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum810 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum810 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum810 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum811 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum811 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum811 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142360) =
      [(52226, 2), (52227, 2), (52228, 2)])

/-- Fully split scalar CSR row 142361, above 644129. -/
theorem row_142361 : ordinaryPi (FullData.A.row (142361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644129) := ⟨Elkies28.K28Z004.datum812.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142361 : Fin 149155) 644129
    Elkies28.K28Z004.datum812.translatedRoot Elkies28.K28Z004.datum813.translatedRoot Elkies28.K28Z004.datum814.translatedRoot
    Elkies28.K28Z004.datum812.exponent Elkies28.K28Z004.datum813.exponent Elkies28.K28Z004.datum814.exponent
    Elkies28.K28Z004.datum812.root Elkies28.K28Z004.datum813.root Elkies28.K28Z004.datum814.root
    52229 52230 52231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum812 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum812 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum812 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum813 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum813 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum813 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum814 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum814 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum814 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142361) =
      [(52229, 2), (52230, 2), (52231, 2)])

/-- Fully split scalar CSR row 142362, above 644131. -/
theorem row_142362 : ordinaryPi (FullData.A.row (142362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644131) := ⟨Elkies28.K28Z004.datum815.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142362 : Fin 149155) 644131
    Elkies28.K28Z004.datum815.translatedRoot Elkies28.K28Z004.datum816.translatedRoot Elkies28.K28Z004.datum817.translatedRoot
    Elkies28.K28Z004.datum815.exponent Elkies28.K28Z004.datum816.exponent Elkies28.K28Z004.datum817.exponent
    Elkies28.K28Z004.datum815.root Elkies28.K28Z004.datum816.root Elkies28.K28Z004.datum817.root
    52232 52233 52234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum815 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum815 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum815 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum816 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum816 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum816 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum817 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum817 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum817 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142362) =
      [(52232, 2), (52233, 2), (52234, 2)])

/-- Fully split scalar CSR row 142363, above 644297. -/
theorem row_142363 : ordinaryPi (FullData.A.row (142363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644297) := ⟨Elkies28.K28Z004.datum828.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142363 : Fin 149155) 644297
    Elkies28.K28Z004.datum828.translatedRoot Elkies28.K28Z004.datum829.translatedRoot Elkies28.K28Z004.datum830.translatedRoot
    Elkies28.K28Z004.datum828.exponent Elkies28.K28Z004.datum829.exponent Elkies28.K28Z004.datum830.exponent
    Elkies28.K28Z004.datum828.root Elkies28.K28Z004.datum829.root Elkies28.K28Z004.datum830.root
    52245 52246 52247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum828 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum828 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum828 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum829 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum829 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum829 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum830 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum830 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum830 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142363) =
      [(52245, 2), (52246, 2), (52247, 2)])

/-- Fully split scalar CSR row 142364, above 644353. -/
theorem row_142364 : ordinaryPi (FullData.A.row (142364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644353) := ⟨Elkies28.K28Z004.datum833.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142364 : Fin 149155) 644353
    Elkies28.K28Z004.datum833.translatedRoot Elkies28.K28Z004.datum834.translatedRoot Elkies28.K28Z004.datum835.translatedRoot
    Elkies28.K28Z004.datum833.exponent Elkies28.K28Z004.datum834.exponent Elkies28.K28Z004.datum835.exponent
    Elkies28.K28Z004.datum833.root Elkies28.K28Z004.datum834.root Elkies28.K28Z004.datum835.root
    52250 52251 52252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum833 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum833 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum833 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum834 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum834 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum834 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum835 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum835 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum835 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142364) =
      [(52250, 2), (52251, 2), (52252, 2)])

/-- Fully split scalar CSR row 142365, above 644411. -/
theorem row_142365 : ordinaryPi (FullData.A.row (142365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644411) := ⟨Elkies28.K28Z004.datum840.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142365 : Fin 149155) 644411
    Elkies28.K28Z004.datum840.translatedRoot Elkies28.K28Z004.datum841.translatedRoot Elkies28.K28Z004.datum842.translatedRoot
    Elkies28.K28Z004.datum840.exponent Elkies28.K28Z004.datum841.exponent Elkies28.K28Z004.datum842.exponent
    Elkies28.K28Z004.datum840.root Elkies28.K28Z004.datum841.root Elkies28.K28Z004.datum842.root
    52257 52258 52259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum840 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum840 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum840 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum841 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum841 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum841 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum842 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum842 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum842 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142365) =
      [(52257, 2), (52258, 2), (52259, 2)])

/-- Fully split scalar CSR row 142366, above 644447. -/
theorem row_142366 : ordinaryPi (FullData.A.row (142366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644447) := ⟨Elkies28.K28Z004.datum843.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142366 : Fin 149155) 644447
    Elkies28.K28Z004.datum843.translatedRoot Elkies28.K28Z004.datum844.translatedRoot Elkies28.K28Z004.datum845.translatedRoot
    Elkies28.K28Z004.datum843.exponent Elkies28.K28Z004.datum844.exponent Elkies28.K28Z004.datum845.exponent
    Elkies28.K28Z004.datum843.root Elkies28.K28Z004.datum844.root Elkies28.K28Z004.datum845.root
    52260 52261 52262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum843 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum843 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum843 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum844 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum844 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum844 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum844 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum844 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum845 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum845 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum845 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum845 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum845 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142366) =
      [(52260, 2), (52261, 2), (52262, 2)])

/-- Fully split scalar CSR row 142367, above 644531. -/
theorem row_142367 : ordinaryPi (FullData.A.row (142367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644531) := ⟨Elkies28.K28Z004.datum850.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142367 : Fin 149155) 644531
    Elkies28.K28Z004.datum850.translatedRoot Elkies28.K28Z004.datum851.translatedRoot Elkies28.K28Z004.datum852.translatedRoot
    Elkies28.K28Z004.datum850.exponent Elkies28.K28Z004.datum851.exponent Elkies28.K28Z004.datum852.exponent
    Elkies28.K28Z004.datum850.root Elkies28.K28Z004.datum851.root Elkies28.K28Z004.datum852.root
    52267 52268 52269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum850 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum850 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum850 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum851 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum851 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum851 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum852 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum852 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum852 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142367) =
      [(52267, 2), (52268, 2), (52269, 2)])

/-- Fully split scalar CSR row 142368, above 644549. -/
theorem row_142368 : ordinaryPi (FullData.A.row (142368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644549) := ⟨Elkies28.K28Z004.datum853.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142368 : Fin 149155) 644549
    Elkies28.K28Z004.datum853.translatedRoot Elkies28.K28Z004.datum854.translatedRoot Elkies28.K28Z004.datum855.translatedRoot
    Elkies28.K28Z004.datum853.exponent Elkies28.K28Z004.datum854.exponent Elkies28.K28Z004.datum855.exponent
    Elkies28.K28Z004.datum853.root Elkies28.K28Z004.datum854.root Elkies28.K28Z004.datum855.root
    52270 52271 52272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum853 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum853 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum853 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum854 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum854 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum854 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum855 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum855 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum855 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142368) =
      [(52270, 2), (52271, 2), (52272, 2)])

/-- Fully split scalar CSR row 142369, above 644557. -/
theorem row_142369 : ordinaryPi (FullData.A.row (142369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644557) := ⟨Elkies28.K28Z004.datum856.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142369 : Fin 149155) 644557
    Elkies28.K28Z004.datum856.translatedRoot Elkies28.K28Z004.datum857.translatedRoot Elkies28.K28Z004.datum858.translatedRoot
    Elkies28.K28Z004.datum856.exponent Elkies28.K28Z004.datum857.exponent Elkies28.K28Z004.datum858.exponent
    Elkies28.K28Z004.datum856.root Elkies28.K28Z004.datum857.root Elkies28.K28Z004.datum858.root
    52273 52274 52275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum856 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum856 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum856 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum857 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum857 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum857 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum858 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum858 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum858 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142369) =
      [(52273, 2), (52274, 2), (52275, 2)])

/-- Fully split scalar CSR row 142370, above 644669. -/
theorem row_142370 : ordinaryPi (FullData.A.row (142370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644669) := ⟨Elkies28.K28Z004.datum866.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142370 : Fin 149155) 644669
    Elkies28.K28Z004.datum866.translatedRoot Elkies28.K28Z004.datum867.translatedRoot Elkies28.K28Z004.datum868.translatedRoot
    Elkies28.K28Z004.datum866.exponent Elkies28.K28Z004.datum867.exponent Elkies28.K28Z004.datum868.exponent
    Elkies28.K28Z004.datum866.root Elkies28.K28Z004.datum867.root Elkies28.K28Z004.datum868.root
    52283 52284 52285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum866 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum866 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum866 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum867 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum867 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum867 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum868 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum868 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum868 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142370) =
      [(52283, 2), (52284, 2), (52285, 2)])

/-- Fully split scalar CSR row 142371, above 644687. -/
theorem row_142371 : ordinaryPi (FullData.A.row (142371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644687) := ⟨Elkies28.K28Z004.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142371 : Fin 149155) 644687
    Elkies28.K28Z004.datum870.translatedRoot Elkies28.K28Z004.datum871.translatedRoot Elkies28.K28Z004.datum872.translatedRoot
    Elkies28.K28Z004.datum870.exponent Elkies28.K28Z004.datum871.exponent Elkies28.K28Z004.datum872.exponent
    Elkies28.K28Z004.datum870.root Elkies28.K28Z004.datum871.root Elkies28.K28Z004.datum872.root
    52287 52288 52289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum870 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum870 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum870 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum871 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum871 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum871 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum872 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum872 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum872 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142371) =
      [(52287, 2), (52288, 2), (52289, 2)])

/-- Fully split scalar CSR row 142372, above 644717. -/
theorem row_142372 : ordinaryPi (FullData.A.row (142372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644717) := ⟨Elkies28.K28Z004.datum874.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142372 : Fin 149155) 644717
    Elkies28.K28Z004.datum874.translatedRoot Elkies28.K28Z004.datum875.translatedRoot Elkies28.K28Z004.datum876.translatedRoot
    Elkies28.K28Z004.datum874.exponent Elkies28.K28Z004.datum875.exponent Elkies28.K28Z004.datum876.exponent
    Elkies28.K28Z004.datum874.root Elkies28.K28Z004.datum875.root Elkies28.K28Z004.datum876.root
    52291 52292 52293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum874 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum874 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum874 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum875 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum875 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum875 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum876 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum876 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum876 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142372) =
      [(52291, 2), (52292, 2), (52293, 2)])

/-- Fully split scalar CSR row 142373, above 644783. -/
theorem row_142373 : ordinaryPi (FullData.A.row (142373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644783) := ⟨Elkies28.K28Z004.datum880.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142373 : Fin 149155) 644783
    Elkies28.K28Z004.datum880.translatedRoot Elkies28.K28Z004.datum881.translatedRoot Elkies28.K28Z004.datum882.translatedRoot
    Elkies28.K28Z004.datum880.exponent Elkies28.K28Z004.datum881.exponent Elkies28.K28Z004.datum882.exponent
    Elkies28.K28Z004.datum880.root Elkies28.K28Z004.datum881.root Elkies28.K28Z004.datum882.root
    52297 52298 52299
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum880 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum880 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum880 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum881 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum881 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum881 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum882 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum882 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum882 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52299, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142373) =
      [(52297, 2), (52298, 2), (52299, 2)])

/-- Fully split scalar CSR row 142374, above 644789. -/
theorem row_142374 : ordinaryPi (FullData.A.row (142374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644789) := ⟨Elkies28.K28Z004.datum883.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142374 : Fin 149155) 644789
    Elkies28.K28Z004.datum883.translatedRoot Elkies28.K28Z004.datum884.translatedRoot Elkies28.K28Z004.datum885.translatedRoot
    Elkies28.K28Z004.datum883.exponent Elkies28.K28Z004.datum884.exponent Elkies28.K28Z004.datum885.exponent
    Elkies28.K28Z004.datum883.root Elkies28.K28Z004.datum884.root Elkies28.K28Z004.datum885.root
    52300 52301 52302
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum883 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum883 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum883 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum884 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum884 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum884 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum885 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum885 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum885 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52302, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142374) =
      [(52300, 2), (52301, 2), (52302, 2)])

/-- Fully split scalar CSR row 142375, above 644911. -/
theorem row_142375 : ordinaryPi (FullData.A.row (142375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644911) := ⟨Elkies28.K28Z004.datum891.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142375 : Fin 149155) 644911
    Elkies28.K28Z004.datum891.translatedRoot Elkies28.K28Z004.datum892.translatedRoot Elkies28.K28Z004.datum893.translatedRoot
    Elkies28.K28Z004.datum891.exponent Elkies28.K28Z004.datum892.exponent Elkies28.K28Z004.datum893.exponent
    Elkies28.K28Z004.datum891.root Elkies28.K28Z004.datum892.root Elkies28.K28Z004.datum893.root
    52308 52309 52310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum891 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum891 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum891 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum892 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum892 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum892 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum893 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum893 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum893 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142375) =
      [(52308, 2), (52309, 2), (52310, 2)])

/-- Fully split scalar CSR row 142376, above 644977. -/
theorem row_142376 : ordinaryPi (FullData.A.row (142376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644977) := ⟨Elkies28.K28Z004.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142376 : Fin 149155) 644977
    Elkies28.K28Z004.datum895.translatedRoot Elkies28.K28Z004.datum896.translatedRoot Elkies28.K28Z004.datum897.translatedRoot
    Elkies28.K28Z004.datum895.exponent Elkies28.K28Z004.datum896.exponent Elkies28.K28Z004.datum897.exponent
    Elkies28.K28Z004.datum895.root Elkies28.K28Z004.datum896.root Elkies28.K28Z004.datum897.root
    52312 52313 52314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum895 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum895 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum895 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum896 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum896 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum896 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum897 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum897 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum897 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142376) =
      [(52312, 2), (52313, 2), (52314, 2)])

/-- Fully split scalar CSR row 142377, above 644999. -/
theorem row_142377 : ordinaryPi (FullData.A.row (142377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 644999) := ⟨Elkies28.K28Z004.datum898.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142377 : Fin 149155) 644999
    Elkies28.K28Z004.datum898.translatedRoot Elkies28.K28Z004.datum899.translatedRoot Elkies28.K28Z004.datum900.translatedRoot
    Elkies28.K28Z004.datum898.exponent Elkies28.K28Z004.datum899.exponent Elkies28.K28Z004.datum900.exponent
    Elkies28.K28Z004.datum898.root Elkies28.K28Z004.datum899.root Elkies28.K28Z004.datum900.root
    52315 52316 52317
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum898 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum898 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum898 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum898 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum898 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum899 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum899 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum899 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum899 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum899 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52316, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum900 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum900 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum900 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum900 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum900 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52317, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142377) =
      [(52315, 2), (52316, 2), (52317, 2)])

/-- Fully split scalar CSR row 142378, above 645013. -/
theorem row_142378 : ordinaryPi (FullData.A.row (142378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645013) := ⟨Elkies28.K28Z004.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142378 : Fin 149155) 645013
    Elkies28.K28Z004.datum901.translatedRoot Elkies28.K28Z004.datum902.translatedRoot Elkies28.K28Z004.datum903.translatedRoot
    Elkies28.K28Z004.datum901.exponent Elkies28.K28Z004.datum902.exponent Elkies28.K28Z004.datum903.exponent
    Elkies28.K28Z004.datum901.root Elkies28.K28Z004.datum902.root Elkies28.K28Z004.datum903.root
    52318 52319 52320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum901 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum901 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum901 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum902 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum902 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum902 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum903 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum903 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum903 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142378) =
      [(52318, 2), (52319, 2), (52320, 2)])

/-- Fully split scalar CSR row 142379, above 645019. -/
theorem row_142379 : ordinaryPi (FullData.A.row (142379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645019) := ⟨Elkies28.K28Z004.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142379 : Fin 149155) 645019
    Elkies28.K28Z004.datum904.translatedRoot Elkies28.K28Z004.datum905.translatedRoot Elkies28.K28Z004.datum906.translatedRoot
    Elkies28.K28Z004.datum904.exponent Elkies28.K28Z004.datum905.exponent Elkies28.K28Z004.datum906.exponent
    Elkies28.K28Z004.datum904.root Elkies28.K28Z004.datum905.root Elkies28.K28Z004.datum906.root
    52321 52322 52323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum904 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum904 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum904 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum905 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum905 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum905 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum906 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum906 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum906 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142379) =
      [(52321, 2), (52322, 2), (52323, 2)])

/-- Fully split scalar CSR row 142380, above 645077. -/
theorem row_142380 : ordinaryPi (FullData.A.row (142380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645077) := ⟨Elkies28.K28Z004.datum910.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142380 : Fin 149155) 645077
    Elkies28.K28Z004.datum910.translatedRoot Elkies28.K28Z004.datum911.translatedRoot Elkies28.K28Z004.datum912.translatedRoot
    Elkies28.K28Z004.datum910.exponent Elkies28.K28Z004.datum911.exponent Elkies28.K28Z004.datum912.exponent
    Elkies28.K28Z004.datum910.root Elkies28.K28Z004.datum911.root Elkies28.K28Z004.datum912.root
    52327 52328 52329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum910 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum910 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum910 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum911 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum911 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum911 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum912 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum912 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum912 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142380) =
      [(52327, 2), (52328, 2), (52329, 2)])

/-- Fully split scalar CSR row 142381, above 645097. -/
theorem row_142381 : ordinaryPi (FullData.A.row (142381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645097) := ⟨Elkies28.K28Z004.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142381 : Fin 149155) 645097
    Elkies28.K28Z004.datum915.translatedRoot Elkies28.K28Z004.datum916.translatedRoot Elkies28.K28Z004.datum917.translatedRoot
    Elkies28.K28Z004.datum915.exponent Elkies28.K28Z004.datum916.exponent Elkies28.K28Z004.datum917.exponent
    Elkies28.K28Z004.datum915.root Elkies28.K28Z004.datum916.root Elkies28.K28Z004.datum917.root
    52332 52333 52334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum915 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum915 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum915 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum916 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum916 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum916 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum917 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum917 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum917 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142381) =
      [(52332, 2), (52333, 2), (52334, 2)])

/-- Fully split scalar CSR row 142382, above 645313. -/
theorem row_142382 : ordinaryPi (FullData.A.row (142382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645313) := ⟨Elkies28.K28Z004.datum920.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142382 : Fin 149155) 645313
    Elkies28.K28Z004.datum920.translatedRoot Elkies28.K28Z004.datum921.translatedRoot Elkies28.K28Z004.datum922.translatedRoot
    Elkies28.K28Z004.datum920.exponent Elkies28.K28Z004.datum921.exponent Elkies28.K28Z004.datum922.exponent
    Elkies28.K28Z004.datum920.root Elkies28.K28Z004.datum921.root Elkies28.K28Z004.datum922.root
    52337 52338 52339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum920 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum920 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum920 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum921 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum921 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum921 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum922 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum922 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum922 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142382) =
      [(52337, 2), (52338, 2), (52339, 2)])

/-- Fully split scalar CSR row 142383, above 645431. -/
theorem row_142383 : ordinaryPi (FullData.A.row (142383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645431) := ⟨Elkies28.K28Z004.datum927.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142383 : Fin 149155) 645431
    Elkies28.K28Z004.datum927.translatedRoot Elkies28.K28Z004.datum928.translatedRoot Elkies28.K28Z004.datum929.translatedRoot
    Elkies28.K28Z004.datum927.exponent Elkies28.K28Z004.datum928.exponent Elkies28.K28Z004.datum929.exponent
    Elkies28.K28Z004.datum927.root Elkies28.K28Z004.datum928.root Elkies28.K28Z004.datum929.root
    52344 52345 52346
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum927 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum927 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum927 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum928 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum928 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum928 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum929 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum929 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum929 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52346, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142383) =
      [(52344, 2), (52345, 2), (52346, 2)])

/-- Fully split scalar CSR row 142384, above 645443. -/
theorem row_142384 : ordinaryPi (FullData.A.row (142384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645443) := ⟨Elkies28.K28Z004.datum931.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142384 : Fin 149155) 645443
    Elkies28.K28Z004.datum931.translatedRoot Elkies28.K28Z004.datum932.translatedRoot Elkies28.K28Z004.datum933.translatedRoot
    Elkies28.K28Z004.datum931.exponent Elkies28.K28Z004.datum932.exponent Elkies28.K28Z004.datum933.exponent
    Elkies28.K28Z004.datum931.root Elkies28.K28Z004.datum932.root Elkies28.K28Z004.datum933.root
    52348 52349 52350
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum931 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum931 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum931 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum932 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum932 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum932 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum933 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum933 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum933 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52350, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142384) =
      [(52348, 2), (52349, 2), (52350, 2)])

/-- Fully split scalar CSR row 142385, above 645467. -/
theorem row_142385 : ordinaryPi (FullData.A.row (142385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645467) := ⟨Elkies28.K28Z004.datum934.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142385 : Fin 149155) 645467
    Elkies28.K28Z004.datum934.translatedRoot Elkies28.K28Z004.datum935.translatedRoot Elkies28.K28Z004.datum936.translatedRoot
    Elkies28.K28Z004.datum934.exponent Elkies28.K28Z004.datum935.exponent Elkies28.K28Z004.datum936.exponent
    Elkies28.K28Z004.datum934.root Elkies28.K28Z004.datum935.root Elkies28.K28Z004.datum936.root
    52351 52352 52353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum934 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum934 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum934 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum935 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum935 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum935 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum936 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum936 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum936 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142385) =
      [(52351, 2), (52352, 2), (52353, 2)])

/-- Fully split scalar CSR row 142386, above 645481. -/
theorem row_142386 : ordinaryPi (FullData.A.row (142386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645481) := ⟨Elkies28.K28Z004.datum937.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142386 : Fin 149155) 645481
    Elkies28.K28Z004.datum937.translatedRoot Elkies28.K28Z004.datum938.translatedRoot Elkies28.K28Z004.datum939.translatedRoot
    Elkies28.K28Z004.datum937.exponent Elkies28.K28Z004.datum938.exponent Elkies28.K28Z004.datum939.exponent
    Elkies28.K28Z004.datum937.root Elkies28.K28Z004.datum938.root Elkies28.K28Z004.datum939.root
    52354 52355 52356
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum937 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum937 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum937 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum938 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum938 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum938 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum939 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum939 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum939 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52356, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142386) =
      [(52354, 2), (52355, 2), (52356, 2)])

/-- Fully split scalar CSR row 142387, above 645527. -/
theorem row_142387 : ordinaryPi (FullData.A.row (142387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645527) := ⟨Elkies28.K28Z004.datum943.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142387 : Fin 149155) 645527
    Elkies28.K28Z004.datum943.translatedRoot Elkies28.K28Z004.datum944.translatedRoot Elkies28.K28Z004.datum945.translatedRoot
    Elkies28.K28Z004.datum943.exponent Elkies28.K28Z004.datum944.exponent Elkies28.K28Z004.datum945.exponent
    Elkies28.K28Z004.datum943.root Elkies28.K28Z004.datum944.root Elkies28.K28Z004.datum945.root
    52360 52361 52362
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum943 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum943 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum943 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52360, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum944 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum944 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum944 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum945 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum945 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum945 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52362, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142387) =
      [(52360, 2), (52361, 2), (52362, 2)])

/-- Fully split scalar CSR row 142388, above 645577. -/
theorem row_142388 : ordinaryPi (FullData.A.row (142388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645577) := ⟨Elkies28.K28Z004.datum946.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142388 : Fin 149155) 645577
    Elkies28.K28Z004.datum946.translatedRoot Elkies28.K28Z004.datum947.translatedRoot Elkies28.K28Z004.datum948.translatedRoot
    Elkies28.K28Z004.datum946.exponent Elkies28.K28Z004.datum947.exponent Elkies28.K28Z004.datum948.exponent
    Elkies28.K28Z004.datum946.root Elkies28.K28Z004.datum947.root Elkies28.K28Z004.datum948.root
    52363 52364 52365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum946 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum946 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum946 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum947 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum947 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum947 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum948 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum948 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum948 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142388) =
      [(52363, 2), (52364, 2), (52365, 2)])

/-- Fully split scalar CSR row 142389, above 645583. -/
theorem row_142389 : ordinaryPi (FullData.A.row (142389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645583) := ⟨Elkies28.K28Z004.datum950.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142389 : Fin 149155) 645583
    Elkies28.K28Z004.datum950.translatedRoot Elkies28.K28Z004.datum951.translatedRoot Elkies28.K28Z004.datum952.translatedRoot
    Elkies28.K28Z004.datum950.exponent Elkies28.K28Z004.datum951.exponent Elkies28.K28Z004.datum952.exponent
    Elkies28.K28Z004.datum950.root Elkies28.K28Z004.datum951.root Elkies28.K28Z004.datum952.root
    52367 52368 52369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum950 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum950 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum950 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum951 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum951 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum951 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum952 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum952 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum952 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142389) =
      [(52367, 2), (52368, 2), (52369, 2)])

/-- Fully split scalar CSR row 142390, above 645691. -/
theorem row_142390 : ordinaryPi (FullData.A.row (142390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645691) := ⟨Elkies28.K28Z004.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142390 : Fin 149155) 645691
    Elkies28.K28Z004.datum961.translatedRoot Elkies28.K28Z004.datum962.translatedRoot Elkies28.K28Z004.datum963.translatedRoot
    Elkies28.K28Z004.datum961.exponent Elkies28.K28Z004.datum962.exponent Elkies28.K28Z004.datum963.exponent
    Elkies28.K28Z004.datum961.root Elkies28.K28Z004.datum962.root Elkies28.K28Z004.datum963.root
    52378 52379 52380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum961 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum961 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum962 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum962 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum962 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum963 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum963 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum963 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142390) =
      [(52378, 2), (52379, 2), (52380, 2)])

/-- Fully split scalar CSR row 142391, above 645833. -/
theorem row_142391 : ordinaryPi (FullData.A.row (142391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645833) := ⟨Elkies28.K28Z004.datum971.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142391 : Fin 149155) 645833
    Elkies28.K28Z004.datum971.translatedRoot Elkies28.K28Z004.datum972.translatedRoot Elkies28.K28Z004.datum973.translatedRoot
    Elkies28.K28Z004.datum971.exponent Elkies28.K28Z004.datum972.exponent Elkies28.K28Z004.datum973.exponent
    Elkies28.K28Z004.datum971.root Elkies28.K28Z004.datum972.root Elkies28.K28Z004.datum973.root
    52388 52389 52390
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum971 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum971 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum971 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum971 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum971 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum972 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum972 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum972 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum973 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum973 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum973 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52390, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142391) =
      [(52388, 2), (52389, 2), (52390, 2)])

/-- Fully split scalar CSR row 142392, above 645877. -/
theorem row_142392 : ordinaryPi (FullData.A.row (142392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645877) := ⟨Elkies28.K28Z004.datum975.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142392 : Fin 149155) 645877
    Elkies28.K28Z004.datum975.translatedRoot Elkies28.K28Z004.datum976.translatedRoot Elkies28.K28Z004.datum977.translatedRoot
    Elkies28.K28Z004.datum975.exponent Elkies28.K28Z004.datum976.exponent Elkies28.K28Z004.datum977.exponent
    Elkies28.K28Z004.datum975.root Elkies28.K28Z004.datum976.root Elkies28.K28Z004.datum977.root
    52392 52393 52394
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum975 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum975 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum975 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum975 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum975 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52392, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum976 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum976 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum976 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum977 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum977 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum977 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52394, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142392) =
      [(52392, 2), (52393, 2), (52394, 2)])

/-- Fully split scalar CSR row 142393, above 645889. -/
theorem row_142393 : ordinaryPi (FullData.A.row (142393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645889) := ⟨Elkies28.K28Z004.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142393 : Fin 149155) 645889
    Elkies28.K28Z004.datum978.translatedRoot Elkies28.K28Z004.datum979.translatedRoot Elkies28.K28Z004.datum980.translatedRoot
    Elkies28.K28Z004.datum978.exponent Elkies28.K28Z004.datum979.exponent Elkies28.K28Z004.datum980.exponent
    Elkies28.K28Z004.datum978.root Elkies28.K28Z004.datum979.root Elkies28.K28Z004.datum980.root
    52395 52396 52397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum978 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum978 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum978 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum979 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum979 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum979 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum980 ∈ Elkies28.K28C261.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum980 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum980 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142393) =
      [(52395, 2), (52396, 2), (52397, 2)])

/-- Fully split scalar CSR row 142394, above 645937. -/
theorem row_142394 : ordinaryPi (FullData.A.row (142394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 645937) := ⟨Elkies28.K28Z004.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142394 : Fin 149155) 645937
    Elkies28.K28Z004.datum984.translatedRoot Elkies28.K28Z004.datum985.translatedRoot Elkies28.K28Z004.datum986.translatedRoot
    Elkies28.K28Z004.datum984.exponent Elkies28.K28Z004.datum985.exponent Elkies28.K28Z004.datum986.exponent
    Elkies28.K28Z004.datum984.root Elkies28.K28Z004.datum985.root Elkies28.K28Z004.datum986.root
    52401 52402 52403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum984 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum984 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum984 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum985 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum985 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum985 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum986 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum986 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum986 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142394) =
      [(52401, 2), (52402, 2), (52403, 2)])

/-- Fully split scalar CSR row 142395, above 646027. -/
theorem row_142395 : ordinaryPi (FullData.A.row (142395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646027) := ⟨Elkies28.K28Z004.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142395 : Fin 149155) 646027
    Elkies28.K28Z004.datum989.translatedRoot Elkies28.K28Z004.datum990.translatedRoot Elkies28.K28Z004.datum991.translatedRoot
    Elkies28.K28Z004.datum989.exponent Elkies28.K28Z004.datum990.exponent Elkies28.K28Z004.datum991.exponent
    Elkies28.K28Z004.datum989.root Elkies28.K28Z004.datum990.root Elkies28.K28Z004.datum991.root
    52406 52407 52408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum989 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum989 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum989 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum990 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum990 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum990 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum991 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum991 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum991 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142395) =
      [(52406, 2), (52407, 2), (52408, 2)])

/-- Fully split scalar CSR row 142396, above 646169. -/
theorem row_142396 : ordinaryPi (FullData.A.row (142396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646169) := ⟨Elkies28.K28Z004.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142396 : Fin 149155) 646169
    Elkies28.K28Z004.datum997.translatedRoot Elkies28.K28Z004.datum998.translatedRoot Elkies28.K28Z004.datum999.translatedRoot
    Elkies28.K28Z004.datum997.exponent Elkies28.K28Z004.datum998.exponent Elkies28.K28Z004.datum999.exponent
    Elkies28.K28Z004.datum997.root Elkies28.K28Z004.datum998.root Elkies28.K28Z004.datum999.root
    52414 52415 52416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum997 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum997 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum997 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum998 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum998 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum999 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum999 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142396) =
      [(52414, 2), (52415, 2), (52416, 2)])

/-- Fully split scalar CSR row 142397, above 646237. -/
theorem row_142397 : ordinaryPi (FullData.A.row (142397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646237) := ⟨Elkies28.K28Z005.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142397 : Fin 149155) 646237
    Elkies28.K28Z005.datum002.translatedRoot Elkies28.K28Z005.datum003.translatedRoot Elkies28.K28Z005.datum004.translatedRoot
    Elkies28.K28Z005.datum002.exponent Elkies28.K28Z005.datum003.exponent Elkies28.K28Z005.datum004.exponent
    Elkies28.K28Z005.datum002.root Elkies28.K28Z005.datum003.root Elkies28.K28Z005.datum004.root
    52419 52420 52421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum002 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum002 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum003 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum003 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum003 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum004 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum004 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum004 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142397) =
      [(52419, 2), (52420, 2), (52421, 2)])

/-- Fully split scalar CSR row 142398, above 646259. -/
theorem row_142398 : ordinaryPi (FullData.A.row (142398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646259) := ⟨Elkies28.K28Z005.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142398 : Fin 149155) 646259
    Elkies28.K28Z005.datum005.translatedRoot Elkies28.K28Z005.datum006.translatedRoot Elkies28.K28Z005.datum007.translatedRoot
    Elkies28.K28Z005.datum005.exponent Elkies28.K28Z005.datum006.exponent Elkies28.K28Z005.datum007.exponent
    Elkies28.K28Z005.datum005.root Elkies28.K28Z005.datum006.root Elkies28.K28Z005.datum007.root
    52422 52423 52424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum005 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum005 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum005 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum006 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum006 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum006 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum007 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum007 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum007 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142398) =
      [(52422, 2), (52423, 2), (52424, 2)])

/-- Fully split scalar CSR row 142399, above 646421. -/
theorem row_142399 : ordinaryPi (FullData.A.row (142399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646421) := ⟨Elkies28.K28Z005.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142399 : Fin 149155) 646421
    Elkies28.K28Z005.datum016.translatedRoot Elkies28.K28Z005.datum017.translatedRoot Elkies28.K28Z005.datum018.translatedRoot
    Elkies28.K28Z005.datum016.exponent Elkies28.K28Z005.datum017.exponent Elkies28.K28Z005.datum018.exponent
    Elkies28.K28Z005.datum016.root Elkies28.K28Z005.datum017.root Elkies28.K28Z005.datum018.root
    52433 52434 52435
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum016 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum016 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum016 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum017 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum017 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum017 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum018 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum018 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum018 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52435, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142399) =
      [(52433, 2), (52434, 2), (52435, 2)])

/-- Fully split scalar CSR row 142400, above 646453. -/
theorem row_142400 : ordinaryPi (FullData.A.row (142400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646453) := ⟨Elkies28.K28Z005.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142400 : Fin 149155) 646453
    Elkies28.K28Z005.datum019.translatedRoot Elkies28.K28Z005.datum020.translatedRoot Elkies28.K28Z005.datum021.translatedRoot
    Elkies28.K28Z005.datum019.exponent Elkies28.K28Z005.datum020.exponent Elkies28.K28Z005.datum021.exponent
    Elkies28.K28Z005.datum019.root Elkies28.K28Z005.datum020.root Elkies28.K28Z005.datum021.root
    52436 52437 52438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum019 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum019 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum019 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum020 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum020 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum020 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum021 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum021 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum021 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142400) =
      [(52436, 2), (52437, 2), (52438, 2)])

/-- Fully split scalar CSR row 142401, above 646631. -/
theorem row_142401 : ordinaryPi (FullData.A.row (142401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646631) := ⟨Elkies28.K28Z005.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142401 : Fin 149155) 646631
    Elkies28.K28Z005.datum031.translatedRoot Elkies28.K28Z005.datum032.translatedRoot Elkies28.K28Z005.datum033.translatedRoot
    Elkies28.K28Z005.datum031.exponent Elkies28.K28Z005.datum032.exponent Elkies28.K28Z005.datum033.exponent
    Elkies28.K28Z005.datum031.root Elkies28.K28Z005.datum032.root Elkies28.K28Z005.datum033.root
    52448 52449 52450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum031 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum031 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum031 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum032 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum032 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum032 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum033 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum033 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum033 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142401) =
      [(52448, 2), (52449, 2), (52450, 2)])

/-- Fully split scalar CSR row 142402, above 646889. -/
theorem row_142402 : ordinaryPi (FullData.A.row (142402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646889) := ⟨Elkies28.K28Z005.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142402 : Fin 149155) 646889
    Elkies28.K28Z005.datum041.translatedRoot Elkies28.K28Z005.datum042.translatedRoot Elkies28.K28Z005.datum043.translatedRoot
    Elkies28.K28Z005.datum041.exponent Elkies28.K28Z005.datum042.exponent Elkies28.K28Z005.datum043.exponent
    Elkies28.K28Z005.datum041.root Elkies28.K28Z005.datum042.root Elkies28.K28Z005.datum043.root
    52458 52459 52460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum041 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum041 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum041 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum042 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum042 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum042 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum043 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum043 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142402) =
      [(52458, 2), (52459, 2), (52460, 2)])

/-- Fully split scalar CSR row 142403, above 646913. -/
theorem row_142403 : ordinaryPi (FullData.A.row (142403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646913) := ⟨Elkies28.K28Z005.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142403 : Fin 149155) 646913
    Elkies28.K28Z005.datum045.translatedRoot Elkies28.K28Z005.datum046.translatedRoot Elkies28.K28Z005.datum047.translatedRoot
    Elkies28.K28Z005.datum045.exponent Elkies28.K28Z005.datum046.exponent Elkies28.K28Z005.datum047.exponent
    Elkies28.K28Z005.datum045.root Elkies28.K28Z005.datum046.root Elkies28.K28Z005.datum047.root
    52462 52463 52464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum045 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum045 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum045 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum046 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum046 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum046 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum047 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum047 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum047 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142403) =
      [(52462, 2), (52463, 2), (52464, 2)])

/-- Fully split scalar CSR row 142404, above 646937. -/
theorem row_142404 : ordinaryPi (FullData.A.row (142404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646937) := ⟨Elkies28.K28Z005.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142404 : Fin 149155) 646937
    Elkies28.K28Z005.datum048.translatedRoot Elkies28.K28Z005.datum049.translatedRoot Elkies28.K28Z005.datum050.translatedRoot
    Elkies28.K28Z005.datum048.exponent Elkies28.K28Z005.datum049.exponent Elkies28.K28Z005.datum050.exponent
    Elkies28.K28Z005.datum048.root Elkies28.K28Z005.datum049.root Elkies28.K28Z005.datum050.root
    52465 52466 52467
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum048 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum048 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum048 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum049 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum049 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum049 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum050 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum050 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum050 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52467, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142404) =
      [(52465, 2), (52466, 2), (52467, 2)])

/-- Fully split scalar CSR row 142405, above 646957. -/
theorem row_142405 : ordinaryPi (FullData.A.row (142405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 646957) := ⟨Elkies28.K28Z005.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142405 : Fin 149155) 646957
    Elkies28.K28Z005.datum051.translatedRoot Elkies28.K28Z005.datum052.translatedRoot Elkies28.K28Z005.datum053.translatedRoot
    Elkies28.K28Z005.datum051.exponent Elkies28.K28Z005.datum052.exponent Elkies28.K28Z005.datum053.exponent
    Elkies28.K28Z005.datum051.root Elkies28.K28Z005.datum052.root Elkies28.K28Z005.datum053.root
    52468 52469 52470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum051 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum051 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum051 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum052 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum052 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum052 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum053 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum053 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum053 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142405) =
      [(52468, 2), (52469, 2), (52470, 2)])

/-- Fully split scalar CSR row 142406, above 647147. -/
theorem row_142406 : ordinaryPi (FullData.A.row (142406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647147) := ⟨Elkies28.K28Z005.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142406 : Fin 149155) 647147
    Elkies28.K28Z005.datum066.translatedRoot Elkies28.K28Z005.datum067.translatedRoot Elkies28.K28Z005.datum068.translatedRoot
    Elkies28.K28Z005.datum066.exponent Elkies28.K28Z005.datum067.exponent Elkies28.K28Z005.datum068.exponent
    Elkies28.K28Z005.datum066.root Elkies28.K28Z005.datum067.root Elkies28.K28Z005.datum068.root
    52483 52484 52485
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum066 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum066 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum066 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum067 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum067 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum067 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum068 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum068 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum068 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52485, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142406) =
      [(52483, 2), (52484, 2), (52485, 2)])

/-- Fully split scalar CSR row 142407, above 647341. -/
theorem row_142407 : ordinaryPi (FullData.A.row (142407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647341) := ⟨Elkies28.K28Z005.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142407 : Fin 149155) 647341
    Elkies28.K28Z005.datum077.translatedRoot Elkies28.K28Z005.datum078.translatedRoot Elkies28.K28Z005.datum079.translatedRoot
    Elkies28.K28Z005.datum077.exponent Elkies28.K28Z005.datum078.exponent Elkies28.K28Z005.datum079.exponent
    Elkies28.K28Z005.datum077.root Elkies28.K28Z005.datum078.root Elkies28.K28Z005.datum079.root
    52494 52495 52496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum077 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum077 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum077 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum078 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum078 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum078 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum079 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum079 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum079 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142407) =
      [(52494, 2), (52495, 2), (52496, 2)])

/-- Fully split scalar CSR row 142408, above 647453. -/
theorem row_142408 : ordinaryPi (FullData.A.row (142408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647453) := ⟨Elkies28.K28Z005.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142408 : Fin 149155) 647453
    Elkies28.K28Z005.datum085.translatedRoot Elkies28.K28Z005.datum086.translatedRoot Elkies28.K28Z005.datum087.translatedRoot
    Elkies28.K28Z005.datum085.exponent Elkies28.K28Z005.datum086.exponent Elkies28.K28Z005.datum087.exponent
    Elkies28.K28Z005.datum085.root Elkies28.K28Z005.datum086.root Elkies28.K28Z005.datum087.root
    52502 52503 52504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum085 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum085 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum085 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum086 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum086 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum086 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum087 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum087 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum087 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142408) =
      [(52502, 2), (52503, 2), (52504, 2)])

/-- Fully split scalar CSR row 142409, above 647557. -/
theorem row_142409 : ordinaryPi (FullData.A.row (142409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647557) := ⟨Elkies28.K28Z005.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142409 : Fin 149155) 647557
    Elkies28.K28Z005.datum090.translatedRoot Elkies28.K28Z005.datum091.translatedRoot Elkies28.K28Z005.datum092.translatedRoot
    Elkies28.K28Z005.datum090.exponent Elkies28.K28Z005.datum091.exponent Elkies28.K28Z005.datum092.exponent
    Elkies28.K28Z005.datum090.root Elkies28.K28Z005.datum091.root Elkies28.K28Z005.datum092.root
    52507 52508 52509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum090 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum090 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum090 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum091 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum091 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum091 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum092 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum092 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum092 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142409) =
      [(52507, 2), (52508, 2), (52509, 2)])

/-- Fully split scalar CSR row 142410, above 647617. -/
theorem row_142410 : ordinaryPi (FullData.A.row (142410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647617) := ⟨Elkies28.K28Z005.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142410 : Fin 149155) 647617
    Elkies28.K28Z005.datum096.translatedRoot Elkies28.K28Z005.datum097.translatedRoot Elkies28.K28Z005.datum098.translatedRoot
    Elkies28.K28Z005.datum096.exponent Elkies28.K28Z005.datum097.exponent Elkies28.K28Z005.datum098.exponent
    Elkies28.K28Z005.datum096.root Elkies28.K28Z005.datum097.root Elkies28.K28Z005.datum098.root
    52513 52514 52515
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum096 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum096 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum096 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum097 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum097 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum097 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52514, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum098 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum098 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum098 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52515, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142410) =
      [(52513, 2), (52514, 2), (52515, 2)])

/-- Fully split scalar CSR row 142411, above 647627. -/
theorem row_142411 : ordinaryPi (FullData.A.row (142411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647627) := ⟨Elkies28.K28Z005.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142411 : Fin 149155) 647627
    Elkies28.K28Z005.datum099.translatedRoot Elkies28.K28Z005.datum100.translatedRoot Elkies28.K28Z005.datum101.translatedRoot
    Elkies28.K28Z005.datum099.exponent Elkies28.K28Z005.datum100.exponent Elkies28.K28Z005.datum101.exponent
    Elkies28.K28Z005.datum099.root Elkies28.K28Z005.datum100.root Elkies28.K28Z005.datum101.root
    52516 52517 52518
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum099 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum099 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum099 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum100 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum100 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum100 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum101 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum101 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum101 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52518, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142411) =
      [(52516, 2), (52517, 2), (52518, 2)])

/-- Fully split scalar CSR row 142412, above 647753. -/
theorem row_142412 : ordinaryPi (FullData.A.row (142412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647753) := ⟨Elkies28.K28Z005.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142412 : Fin 149155) 647753
    Elkies28.K28Z005.datum106.translatedRoot Elkies28.K28Z005.datum107.translatedRoot Elkies28.K28Z005.datum108.translatedRoot
    Elkies28.K28Z005.datum106.exponent Elkies28.K28Z005.datum107.exponent Elkies28.K28Z005.datum108.exponent
    Elkies28.K28Z005.datum106.root Elkies28.K28Z005.datum107.root Elkies28.K28Z005.datum108.root
    52523 52524 52525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum106 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum106 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum106 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum107 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum107 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum108 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum108 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum108 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142412) =
      [(52523, 2), (52524, 2), (52525, 2)])

/-- Fully split scalar CSR row 142413, above 647783. -/
theorem row_142413 : ordinaryPi (FullData.A.row (142413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647783) := ⟨Elkies28.K28Z005.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142413 : Fin 149155) 647783
    Elkies28.K28Z005.datum109.translatedRoot Elkies28.K28Z005.datum110.translatedRoot Elkies28.K28Z005.datum111.translatedRoot
    Elkies28.K28Z005.datum109.exponent Elkies28.K28Z005.datum110.exponent Elkies28.K28Z005.datum111.exponent
    Elkies28.K28Z005.datum109.root Elkies28.K28Z005.datum110.root Elkies28.K28Z005.datum111.root
    52526 52527 52528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum109 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum109 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum109 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum110 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum110 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum110 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum111 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum111 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum111 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142413) =
      [(52526, 2), (52527, 2), (52528, 2)])

/-- Fully split scalar CSR row 142414, above 647861. -/
theorem row_142414 : ordinaryPi (FullData.A.row (142414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647861) := ⟨Elkies28.K28Z005.datum117.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142414 : Fin 149155) 647861
    Elkies28.K28Z005.datum117.translatedRoot Elkies28.K28Z005.datum118.translatedRoot Elkies28.K28Z005.datum119.translatedRoot
    Elkies28.K28Z005.datum117.exponent Elkies28.K28Z005.datum118.exponent Elkies28.K28Z005.datum119.exponent
    Elkies28.K28Z005.datum117.root Elkies28.K28Z005.datum118.root Elkies28.K28Z005.datum119.root
    52534 52535 52536
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum117 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum117 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum117 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum118 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum118 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum118 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum119 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum119 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum119 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52536, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142414) =
      [(52534, 2), (52535, 2), (52536, 2)])

/-- Fully split scalar CSR row 142415, above 647951. -/
theorem row_142415 : ordinaryPi (FullData.A.row (142415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647951) := ⟨Elkies28.K28Z005.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142415 : Fin 149155) 647951
    Elkies28.K28Z005.datum122.translatedRoot Elkies28.K28Z005.datum123.translatedRoot Elkies28.K28Z005.datum124.translatedRoot
    Elkies28.K28Z005.datum122.exponent Elkies28.K28Z005.datum123.exponent Elkies28.K28Z005.datum124.exponent
    Elkies28.K28Z005.datum122.root Elkies28.K28Z005.datum123.root Elkies28.K28Z005.datum124.root
    52539 52540 52541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum122 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum122 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum122 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum123 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum123 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum123 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum124 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum124 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum124 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142415) =
      [(52539, 2), (52540, 2), (52541, 2)])

/-- Fully split scalar CSR row 142416, above 647963. -/
theorem row_142416 : ordinaryPi (FullData.A.row (142416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647963) := ⟨Elkies28.K28Z005.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142416 : Fin 149155) 647963
    Elkies28.K28Z005.datum126.translatedRoot Elkies28.K28Z005.datum127.translatedRoot Elkies28.K28Z005.datum128.translatedRoot
    Elkies28.K28Z005.datum126.exponent Elkies28.K28Z005.datum127.exponent Elkies28.K28Z005.datum128.exponent
    Elkies28.K28Z005.datum126.root Elkies28.K28Z005.datum127.root Elkies28.K28Z005.datum128.root
    52543 52544 52545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum126 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum126 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum127 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum127 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum127 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum128 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum128 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum128 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142416) =
      [(52543, 2), (52544, 2), (52545, 2)])

/-- Fully split scalar CSR row 142417, above 647987. -/
theorem row_142417 : ordinaryPi (FullData.A.row (142417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 647987) := ⟨Elkies28.K28Z005.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142417 : Fin 149155) 647987
    Elkies28.K28Z005.datum129.translatedRoot Elkies28.K28Z005.datum130.translatedRoot Elkies28.K28Z005.datum131.translatedRoot
    Elkies28.K28Z005.datum129.exponent Elkies28.K28Z005.datum130.exponent Elkies28.K28Z005.datum131.exponent
    Elkies28.K28Z005.datum129.root Elkies28.K28Z005.datum130.root Elkies28.K28Z005.datum131.root
    52546 52547 52548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum129 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum129 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum129 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum130 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum130 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum130 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum131 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum131 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum131 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142417) =
      [(52546, 2), (52547, 2), (52548, 2)])

/-- Fully split scalar CSR row 142418, above 648079. -/
theorem row_142418 : ordinaryPi (FullData.A.row (142418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648079) := ⟨Elkies28.K28Z005.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142418 : Fin 149155) 648079
    Elkies28.K28Z005.datum136.translatedRoot Elkies28.K28Z005.datum137.translatedRoot Elkies28.K28Z005.datum138.translatedRoot
    Elkies28.K28Z005.datum136.exponent Elkies28.K28Z005.datum137.exponent Elkies28.K28Z005.datum138.exponent
    Elkies28.K28Z005.datum136.root Elkies28.K28Z005.datum137.root Elkies28.K28Z005.datum138.root
    52553 52554 52555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum136 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum136 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum136 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum137 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum137 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum137 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum138 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum138 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum138 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142418) =
      [(52553, 2), (52554, 2), (52555, 2)])

/-- Fully split scalar CSR row 142419, above 648229. -/
theorem row_142419 : ordinaryPi (FullData.A.row (142419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648229) := ⟨Elkies28.K28Z005.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142419 : Fin 149155) 648229
    Elkies28.K28Z005.datum146.translatedRoot Elkies28.K28Z005.datum147.translatedRoot Elkies28.K28Z005.datum148.translatedRoot
    Elkies28.K28Z005.datum146.exponent Elkies28.K28Z005.datum147.exponent Elkies28.K28Z005.datum148.exponent
    Elkies28.K28Z005.datum146.root Elkies28.K28Z005.datum147.root Elkies28.K28Z005.datum148.root
    52563 52564 52565
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum146 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum146 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum146 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum147 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum147 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum147 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum148 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum148 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum148 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52565, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142419) =
      [(52563, 2), (52564, 2), (52565, 2)])

/-- Fully split scalar CSR row 142420, above 648257. -/
theorem row_142420 : ordinaryPi (FullData.A.row (142420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648257) := ⟨Elkies28.K28Z005.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142420 : Fin 149155) 648257
    Elkies28.K28Z005.datum150.translatedRoot Elkies28.K28Z005.datum151.translatedRoot Elkies28.K28Z005.datum152.translatedRoot
    Elkies28.K28Z005.datum150.exponent Elkies28.K28Z005.datum151.exponent Elkies28.K28Z005.datum152.exponent
    Elkies28.K28Z005.datum150.root Elkies28.K28Z005.datum151.root Elkies28.K28Z005.datum152.root
    52567 52568 52569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum150 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum150 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum150 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum151 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum151 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum151 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum152 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum152 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum152 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142420) =
      [(52567, 2), (52568, 2), (52569, 2)])

/-- Fully split scalar CSR row 142421, above 648259. -/
theorem row_142421 : ordinaryPi (FullData.A.row (142421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648259) := ⟨Elkies28.K28Z005.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142421 : Fin 149155) 648259
    Elkies28.K28Z005.datum153.translatedRoot Elkies28.K28Z005.datum154.translatedRoot Elkies28.K28Z005.datum155.translatedRoot
    Elkies28.K28Z005.datum153.exponent Elkies28.K28Z005.datum154.exponent Elkies28.K28Z005.datum155.exponent
    Elkies28.K28Z005.datum153.root Elkies28.K28Z005.datum154.root Elkies28.K28Z005.datum155.root
    52570 52571 52572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum153 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum153 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum153 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum154 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum154 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum154 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum155 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum155 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum155 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142421) =
      [(52570, 2), (52571, 2), (52572, 2)])

/-- Fully split scalar CSR row 142422, above 648631. -/
theorem row_142422 : ordinaryPi (FullData.A.row (142422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648631) := ⟨Elkies28.K28Z005.datum169.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142422 : Fin 149155) 648631
    Elkies28.K28Z005.datum169.translatedRoot Elkies28.K28Z005.datum170.translatedRoot Elkies28.K28Z005.datum171.translatedRoot
    Elkies28.K28Z005.datum169.exponent Elkies28.K28Z005.datum170.exponent Elkies28.K28Z005.datum171.exponent
    Elkies28.K28Z005.datum169.root Elkies28.K28Z005.datum170.root Elkies28.K28Z005.datum171.root
    52586 52587 52588
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum169 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum169 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum169 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum170 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum170 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum170 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum171 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum171 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum171 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52588, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142422) =
      [(52586, 2), (52587, 2), (52588, 2)])

/-- Fully split scalar CSR row 142423, above 648803. -/
theorem row_142423 : ordinaryPi (FullData.A.row (142423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648803) := ⟨Elkies28.K28Z005.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142423 : Fin 149155) 648803
    Elkies28.K28Z005.datum178.translatedRoot Elkies28.K28Z005.datum179.translatedRoot Elkies28.K28Z005.datum180.translatedRoot
    Elkies28.K28Z005.datum178.exponent Elkies28.K28Z005.datum179.exponent Elkies28.K28Z005.datum180.exponent
    Elkies28.K28Z005.datum178.root Elkies28.K28Z005.datum179.root Elkies28.K28Z005.datum180.root
    52595 52596 52597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum178 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum178 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum178 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum179 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum179 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum179 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum180 ∈ Elkies28.K28C262.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum180 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum180 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142423) =
      [(52595, 2), (52596, 2), (52597, 2)])

/-- Fully split scalar CSR row 142424, above 648871. -/
theorem row_142424 : ordinaryPi (FullData.A.row (142424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648871) := ⟨Elkies28.K28Z005.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142424 : Fin 149155) 648871
    Elkies28.K28Z005.datum184.translatedRoot Elkies28.K28Z005.datum185.translatedRoot Elkies28.K28Z005.datum186.translatedRoot
    Elkies28.K28Z005.datum184.exponent Elkies28.K28Z005.datum185.exponent Elkies28.K28Z005.datum186.exponent
    Elkies28.K28Z005.datum184.root Elkies28.K28Z005.datum185.root Elkies28.K28Z005.datum186.root
    52601 52602 52603
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum184 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum184 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum184 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum185 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum185 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum185 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum186 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum186 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum186 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52603, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142424) =
      [(52601, 2), (52602, 2), (52603, 2)])

/-- Fully split scalar CSR row 142425, above 648887. -/
theorem row_142425 : ordinaryPi (FullData.A.row (142425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648887) := ⟨Elkies28.K28Z005.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142425 : Fin 149155) 648887
    Elkies28.K28Z005.datum187.translatedRoot Elkies28.K28Z005.datum188.translatedRoot Elkies28.K28Z005.datum189.translatedRoot
    Elkies28.K28Z005.datum187.exponent Elkies28.K28Z005.datum188.exponent Elkies28.K28Z005.datum189.exponent
    Elkies28.K28Z005.datum187.root Elkies28.K28Z005.datum188.root Elkies28.K28Z005.datum189.root
    52604 52605 52606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum187 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum187 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum187 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum188 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum188 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum188 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum189 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum189 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum189 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142425) =
      [(52604, 2), (52605, 2), (52606, 2)])

/-- Fully split scalar CSR row 142426, above 648889. -/
theorem row_142426 : ordinaryPi (FullData.A.row (142426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648889) := ⟨Elkies28.K28Z005.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142426 : Fin 149155) 648889
    Elkies28.K28Z005.datum190.translatedRoot Elkies28.K28Z005.datum191.translatedRoot Elkies28.K28Z005.datum192.translatedRoot
    Elkies28.K28Z005.datum190.exponent Elkies28.K28Z005.datum191.exponent Elkies28.K28Z005.datum192.exponent
    Elkies28.K28Z005.datum190.root Elkies28.K28Z005.datum191.root Elkies28.K28Z005.datum192.root
    52607 52608 52609
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum190 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum190 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum190 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum191 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum191 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum191 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum192 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum192 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum192 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52609, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142426) =
      [(52607, 2), (52608, 2), (52609, 2)])

/-- Fully split scalar CSR row 142427, above 648961. -/
theorem row_142427 : ordinaryPi (FullData.A.row (142427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648961) := ⟨Elkies28.K28Z005.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142427 : Fin 149155) 648961
    Elkies28.K28Z005.datum196.translatedRoot Elkies28.K28Z005.datum197.translatedRoot Elkies28.K28Z005.datum198.translatedRoot
    Elkies28.K28Z005.datum196.exponent Elkies28.K28Z005.datum197.exponent Elkies28.K28Z005.datum198.exponent
    Elkies28.K28Z005.datum196.root Elkies28.K28Z005.datum197.root Elkies28.K28Z005.datum198.root
    52613 52614 52615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum196 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum196 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum196 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum197 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum197 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum197 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum198 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum198 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum198 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142427) =
      [(52613, 2), (52614, 2), (52615, 2)])

/-- Fully split scalar CSR row 142428, above 648997. -/
theorem row_142428 : ordinaryPi (FullData.A.row (142428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 648997) := ⟨Elkies28.K28Z005.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142428 : Fin 149155) 648997
    Elkies28.K28Z005.datum199.translatedRoot Elkies28.K28Z005.datum200.translatedRoot Elkies28.K28Z005.datum201.translatedRoot
    Elkies28.K28Z005.datum199.exponent Elkies28.K28Z005.datum200.exponent Elkies28.K28Z005.datum201.exponent
    Elkies28.K28Z005.datum199.root Elkies28.K28Z005.datum200.root Elkies28.K28Z005.datum201.root
    52616 52617 52618
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum199 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum199 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum199 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum200 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum200 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum200 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum201 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum201 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum201 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52618, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142428) =
      [(52616, 2), (52617, 2), (52618, 2)])

/-- Fully split scalar CSR row 142429, above 649001. -/
theorem row_142429 : ordinaryPi (FullData.A.row (142429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649001) := ⟨Elkies28.K28Z005.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142429 : Fin 149155) 649001
    Elkies28.K28Z005.datum202.translatedRoot Elkies28.K28Z005.datum203.translatedRoot Elkies28.K28Z005.datum204.translatedRoot
    Elkies28.K28Z005.datum202.exponent Elkies28.K28Z005.datum203.exponent Elkies28.K28Z005.datum204.exponent
    Elkies28.K28Z005.datum202.root Elkies28.K28Z005.datum203.root Elkies28.K28Z005.datum204.root
    52619 52620 52621
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum202 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum202 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum202 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum203 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum203 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum203 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum204 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum204 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum204 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52621, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142429) =
      [(52619, 2), (52620, 2), (52621, 2)])

/-- Fully split scalar CSR row 142430, above 649063. -/
theorem row_142430 : ordinaryPi (FullData.A.row (142430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649063) := ⟨Elkies28.K28Z005.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142430 : Fin 149155) 649063
    Elkies28.K28Z005.datum207.translatedRoot Elkies28.K28Z005.datum208.translatedRoot Elkies28.K28Z005.datum209.translatedRoot
    Elkies28.K28Z005.datum207.exponent Elkies28.K28Z005.datum208.exponent Elkies28.K28Z005.datum209.exponent
    Elkies28.K28Z005.datum207.root Elkies28.K28Z005.datum208.root Elkies28.K28Z005.datum209.root
    52624 52625 52626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum207 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum207 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum207 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum208 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum208 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum208 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum209 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum209 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum209 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142430) =
      [(52624, 2), (52625, 2), (52626, 2)])

/-- Fully split scalar CSR row 142431, above 649069. -/
theorem row_142431 : ordinaryPi (FullData.A.row (142431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649069) := ⟨Elkies28.K28Z005.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142431 : Fin 149155) 649069
    Elkies28.K28Z005.datum210.translatedRoot Elkies28.K28Z005.datum211.translatedRoot Elkies28.K28Z005.datum212.translatedRoot
    Elkies28.K28Z005.datum210.exponent Elkies28.K28Z005.datum211.exponent Elkies28.K28Z005.datum212.exponent
    Elkies28.K28Z005.datum210.root Elkies28.K28Z005.datum211.root Elkies28.K28Z005.datum212.root
    52627 52628 52629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum210 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum210 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum210 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum211 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum211 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum211 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum212 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum212 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum212 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142431) =
      [(52627, 2), (52628, 2), (52629, 2)])

/-- Fully split scalar CSR row 142432, above 649141. -/
theorem row_142432 : ordinaryPi (FullData.A.row (142432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649141) := ⟨Elkies28.K28Z005.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142432 : Fin 149155) 649141
    Elkies28.K28Z005.datum217.translatedRoot Elkies28.K28Z005.datum218.translatedRoot Elkies28.K28Z005.datum219.translatedRoot
    Elkies28.K28Z005.datum217.exponent Elkies28.K28Z005.datum218.exponent Elkies28.K28Z005.datum219.exponent
    Elkies28.K28Z005.datum217.root Elkies28.K28Z005.datum218.root Elkies28.K28Z005.datum219.root
    52634 52635 52636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum217 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum217 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum217 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum218 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum218 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum218 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum219 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum219 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum219 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142432) =
      [(52634, 2), (52635, 2), (52636, 2)])

/-- Fully split scalar CSR row 142433, above 649183. -/
theorem row_142433 : ordinaryPi (FullData.A.row (142433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649183) := ⟨Elkies28.K28Z005.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142433 : Fin 149155) 649183
    Elkies28.K28Z005.datum223.translatedRoot Elkies28.K28Z005.datum224.translatedRoot Elkies28.K28Z005.datum225.translatedRoot
    Elkies28.K28Z005.datum223.exponent Elkies28.K28Z005.datum224.exponent Elkies28.K28Z005.datum225.exponent
    Elkies28.K28Z005.datum223.root Elkies28.K28Z005.datum224.root Elkies28.K28Z005.datum225.root
    52640 52641 52642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum223 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum223 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum223 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum224 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum224 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum224 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum225 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum225 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum225 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142433) =
      [(52640, 2), (52641, 2), (52642, 2)])

/-- Fully split scalar CSR row 142434, above 649279. -/
theorem row_142434 : ordinaryPi (FullData.A.row (142434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649279) := ⟨Elkies28.K28Z005.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142434 : Fin 149155) 649279
    Elkies28.K28Z005.datum228.translatedRoot Elkies28.K28Z005.datum229.translatedRoot Elkies28.K28Z005.datum230.translatedRoot
    Elkies28.K28Z005.datum228.exponent Elkies28.K28Z005.datum229.exponent Elkies28.K28Z005.datum230.exponent
    Elkies28.K28Z005.datum228.root Elkies28.K28Z005.datum229.root Elkies28.K28Z005.datum230.root
    52645 52646 52647
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum228 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum228 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52645, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum229 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum229 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum230 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum230 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum230 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52647, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142434) =
      [(52645, 2), (52646, 2), (52647, 2)])

/-- Fully split scalar CSR row 142435, above 649321. -/
theorem row_142435 : ordinaryPi (FullData.A.row (142435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649321) := ⟨Elkies28.K28Z005.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142435 : Fin 149155) 649321
    Elkies28.K28Z005.datum234.translatedRoot Elkies28.K28Z005.datum235.translatedRoot Elkies28.K28Z005.datum236.translatedRoot
    Elkies28.K28Z005.datum234.exponent Elkies28.K28Z005.datum235.exponent Elkies28.K28Z005.datum236.exponent
    Elkies28.K28Z005.datum234.root Elkies28.K28Z005.datum235.root Elkies28.K28Z005.datum236.root
    52651 52652 52653
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum234 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum234 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum234 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum235 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum235 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum235 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum236 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum236 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum236 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52653, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142435) =
      [(52651, 2), (52652, 2), (52653, 2)])

/-- Fully split scalar CSR row 142436, above 649361. -/
theorem row_142436 : ordinaryPi (FullData.A.row (142436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649361) := ⟨Elkies28.K28Z005.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142436 : Fin 149155) 649361
    Elkies28.K28Z005.datum237.translatedRoot Elkies28.K28Z005.datum238.translatedRoot Elkies28.K28Z005.datum239.translatedRoot
    Elkies28.K28Z005.datum237.exponent Elkies28.K28Z005.datum238.exponent Elkies28.K28Z005.datum239.exponent
    Elkies28.K28Z005.datum237.root Elkies28.K28Z005.datum238.root Elkies28.K28Z005.datum239.root
    52654 52655 52656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum237 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum237 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum237 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum238 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum238 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum238 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum239 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum239 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum239 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142436) =
      [(52654, 2), (52655, 2), (52656, 2)])

/-- Fully split scalar CSR row 142437, above 649457. -/
theorem row_142437 : ordinaryPi (FullData.A.row (142437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649457) := ⟨Elkies28.K28Z005.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142437 : Fin 149155) 649457
    Elkies28.K28Z005.datum243.translatedRoot Elkies28.K28Z005.datum244.translatedRoot Elkies28.K28Z005.datum245.translatedRoot
    Elkies28.K28Z005.datum243.exponent Elkies28.K28Z005.datum244.exponent Elkies28.K28Z005.datum245.exponent
    Elkies28.K28Z005.datum243.root Elkies28.K28Z005.datum244.root Elkies28.K28Z005.datum245.root
    52660 52661 52662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum243 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum243 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum243 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum244 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum244 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum245 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum245 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142437) =
      [(52660, 2), (52661, 2), (52662, 2)])

/-- Fully split scalar CSR row 142438, above 649499. -/
theorem row_142438 : ordinaryPi (FullData.A.row (142438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649499) := ⟨Elkies28.K28Z005.datum248.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142438 : Fin 149155) 649499
    Elkies28.K28Z005.datum248.translatedRoot Elkies28.K28Z005.datum249.translatedRoot Elkies28.K28Z005.datum250.translatedRoot
    Elkies28.K28Z005.datum248.exponent Elkies28.K28Z005.datum249.exponent Elkies28.K28Z005.datum250.exponent
    Elkies28.K28Z005.datum248.root Elkies28.K28Z005.datum249.root Elkies28.K28Z005.datum250.root
    52665 52666 52667
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum248 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum248 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum248 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum249 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum249 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum249 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52666, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum250 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum250 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52667, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142438) =
      [(52665, 2), (52666, 2), (52667, 2)])

/-- Fully split scalar CSR row 142439, above 649541. -/
theorem row_142439 : ordinaryPi (FullData.A.row (142439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649541) := ⟨Elkies28.K28Z005.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142439 : Fin 149155) 649541
    Elkies28.K28Z005.datum254.translatedRoot Elkies28.K28Z005.datum255.translatedRoot Elkies28.K28Z005.datum256.translatedRoot
    Elkies28.K28Z005.datum254.exponent Elkies28.K28Z005.datum255.exponent Elkies28.K28Z005.datum256.exponent
    Elkies28.K28Z005.datum254.root Elkies28.K28Z005.datum255.root Elkies28.K28Z005.datum256.root
    52671 52672 52673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum254 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum254 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum254 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum255 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum255 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum255 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum256 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum256 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum256 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142439) =
      [(52671, 2), (52672, 2), (52673, 2)])

/-- Fully split scalar CSR row 142440, above 649651. -/
theorem row_142440 : ordinaryPi (FullData.A.row (142440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649651) := ⟨Elkies28.K28Z005.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142440 : Fin 149155) 649651
    Elkies28.K28Z005.datum263.translatedRoot Elkies28.K28Z005.datum264.translatedRoot Elkies28.K28Z005.datum265.translatedRoot
    Elkies28.K28Z005.datum263.exponent Elkies28.K28Z005.datum264.exponent Elkies28.K28Z005.datum265.exponent
    Elkies28.K28Z005.datum263.root Elkies28.K28Z005.datum264.root Elkies28.K28Z005.datum265.root
    52680 52681 52682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum263 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum263 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum263 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum264 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum264 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum264 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum265 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum265 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum265 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142440) =
      [(52680, 2), (52681, 2), (52682, 2)])

/-- Fully split scalar CSR row 142441, above 649739. -/
theorem row_142441 : ordinaryPi (FullData.A.row (142441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649739) := ⟨Elkies28.K28Z005.datum270.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142441 : Fin 149155) 649739
    Elkies28.K28Z005.datum270.translatedRoot Elkies28.K28Z005.datum271.translatedRoot Elkies28.K28Z005.datum272.translatedRoot
    Elkies28.K28Z005.datum270.exponent Elkies28.K28Z005.datum271.exponent Elkies28.K28Z005.datum272.exponent
    Elkies28.K28Z005.datum270.root Elkies28.K28Z005.datum271.root Elkies28.K28Z005.datum272.root
    52687 52688 52689
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum270 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum270 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum270 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum271 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum271 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum271 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52688, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum272 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum272 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum272 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52689, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142441) =
      [(52687, 2), (52688, 2), (52689, 2)])

/-- Fully split scalar CSR row 142442, above 649771. -/
theorem row_142442 : ordinaryPi (FullData.A.row (142442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649771) := ⟨Elkies28.K28Z005.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142442 : Fin 149155) 649771
    Elkies28.K28Z005.datum274.translatedRoot Elkies28.K28Z005.datum275.translatedRoot Elkies28.K28Z005.datum276.translatedRoot
    Elkies28.K28Z005.datum274.exponent Elkies28.K28Z005.datum275.exponent Elkies28.K28Z005.datum276.exponent
    Elkies28.K28Z005.datum274.root Elkies28.K28Z005.datum275.root Elkies28.K28Z005.datum276.root
    52691 52692 52693
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum274 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum274 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum274 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum275 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum275 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum275 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52692, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum276 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum276 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum276 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52693, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142442) =
      [(52691, 2), (52692, 2), (52693, 2)])

/-- Fully split scalar CSR row 142443, above 649787. -/
theorem row_142443 : ordinaryPi (FullData.A.row (142443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649787) := ⟨Elkies28.K28Z005.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142443 : Fin 149155) 649787
    Elkies28.K28Z005.datum279.translatedRoot Elkies28.K28Z005.datum280.translatedRoot Elkies28.K28Z005.datum281.translatedRoot
    Elkies28.K28Z005.datum279.exponent Elkies28.K28Z005.datum280.exponent Elkies28.K28Z005.datum281.exponent
    Elkies28.K28Z005.datum279.root Elkies28.K28Z005.datum280.root Elkies28.K28Z005.datum281.root
    52696 52697 52698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum279 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum279 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum279 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum280 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum280 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum280 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum281 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum281 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum281 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142443) =
      [(52696, 2), (52697, 2), (52698, 2)])

/-- Fully split scalar CSR row 142444, above 649849. -/
theorem row_142444 : ordinaryPi (FullData.A.row (142444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 649849) := ⟨Elkies28.K28Z005.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142444 : Fin 149155) 649849
    Elkies28.K28Z005.datum284.translatedRoot Elkies28.K28Z005.datum285.translatedRoot Elkies28.K28Z005.datum286.translatedRoot
    Elkies28.K28Z005.datum284.exponent Elkies28.K28Z005.datum285.exponent Elkies28.K28Z005.datum286.exponent
    Elkies28.K28Z005.datum284.root Elkies28.K28Z005.datum285.root Elkies28.K28Z005.datum286.root
    52701 52702 52703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum284 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum284 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum284 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum285 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum285 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum285 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum286 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum286 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum286 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142444) =
      [(52701, 2), (52702, 2), (52703, 2)])

/-- Fully split scalar CSR row 142445, above 650017. -/
theorem row_142445 : ordinaryPi (FullData.A.row (142445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 650017) := ⟨Elkies28.K28Z005.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (142445 : Fin 149155) 650017
    Elkies28.K28Z005.datum293.translatedRoot Elkies28.K28Z005.datum294.translatedRoot Elkies28.K28Z005.datum295.translatedRoot
    Elkies28.K28Z005.datum293.exponent Elkies28.K28Z005.datum294.exponent Elkies28.K28Z005.datum295.exponent
    Elkies28.K28Z005.datum293.root Elkies28.K28Z005.datum294.root Elkies28.K28Z005.datum295.root
    52710 52711 52712
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum293 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum293 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum293 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum294 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum294 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum294 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum295 ∈ Elkies28.K28C263.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum295 ∈ Elkies28.K28T00N032.rawData := by
        rw [Elkies28.K28T00N032.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum295 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z005.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨52712, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 142445) =
      [(52710, 2), (52711, 2), (52712, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
