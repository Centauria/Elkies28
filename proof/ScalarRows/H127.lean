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
/-- Fully split scalar CSR row 146346, above 967781. -/
theorem row_146346 : ordinaryPi (FullData.A.row (146346 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967781) := ⟨Elkies28.K28Z028.datum677.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146346 : Fin 149155) 967781
    Elkies28.K28Z028.datum677.translatedRoot Elkies28.K28Z028.datum678.translatedRoot Elkies28.K28Z028.datum679.translatedRoot
    Elkies28.K28Z028.datum677.exponent Elkies28.K28Z028.datum678.exponent Elkies28.K28Z028.datum679.exponent
    Elkies28.K28Z028.datum677.root Elkies28.K28Z028.datum678.root Elkies28.K28Z028.datum679.root
    76094 76095 76096
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum677 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum677 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum677 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum677 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum677 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum678 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum678 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum678 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum679 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum679 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum679 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76096, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146346) =
      [(76094, 2), (76095, 2), (76096, 2)])

/-- Fully split scalar CSR row 146347, above 967831. -/
theorem row_146347 : ordinaryPi (FullData.A.row (146347 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967831) := ⟨Elkies28.K28Z028.datum682.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146347 : Fin 149155) 967831
    Elkies28.K28Z028.datum682.translatedRoot Elkies28.K28Z028.datum683.translatedRoot Elkies28.K28Z028.datum684.translatedRoot
    Elkies28.K28Z028.datum682.exponent Elkies28.K28Z028.datum683.exponent Elkies28.K28Z028.datum684.exponent
    Elkies28.K28Z028.datum682.root Elkies28.K28Z028.datum683.root Elkies28.K28Z028.datum684.root
    76099 76100 76101
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum682 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum682 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum682 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum682 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum682 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76099, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum683 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum683 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum683 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum684 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum684 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum684 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76101, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146347) =
      [(76099, 2), (76100, 2), (76101, 2)])

/-- Fully split scalar CSR row 146348, above 967859. -/
theorem row_146348 : ordinaryPi (FullData.A.row (146348 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967859) := ⟨Elkies28.K28Z028.datum685.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146348 : Fin 149155) 967859
    Elkies28.K28Z028.datum685.translatedRoot Elkies28.K28Z028.datum686.translatedRoot Elkies28.K28Z028.datum687.translatedRoot
    Elkies28.K28Z028.datum685.exponent Elkies28.K28Z028.datum686.exponent Elkies28.K28Z028.datum687.exponent
    Elkies28.K28Z028.datum685.root Elkies28.K28Z028.datum686.root Elkies28.K28Z028.datum687.root
    76102 76103 76104
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum685 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum685 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum685 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum686 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum686 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum686 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum687 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum687 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum687 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76104, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146348) =
      [(76102, 2), (76103, 2), (76104, 2)])

/-- Fully split scalar CSR row 146349, above 967873. -/
theorem row_146349 : ordinaryPi (FullData.A.row (146349 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967873) := ⟨Elkies28.K28Z028.datum688.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146349 : Fin 149155) 967873
    Elkies28.K28Z028.datum688.translatedRoot Elkies28.K28Z028.datum689.translatedRoot Elkies28.K28Z028.datum690.translatedRoot
    Elkies28.K28Z028.datum688.exponent Elkies28.K28Z028.datum689.exponent Elkies28.K28Z028.datum690.exponent
    Elkies28.K28Z028.datum688.root Elkies28.K28Z028.datum689.root Elkies28.K28Z028.datum690.root
    76105 76106 76107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum688 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum688 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum688 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum689 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum689 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum689 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum690 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum690 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum690 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146349) =
      [(76105, 2), (76106, 2), (76107, 2)])

/-- Fully split scalar CSR row 146350, above 967919. -/
theorem row_146350 : ordinaryPi (FullData.A.row (146350 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967919) := ⟨Elkies28.K28Z028.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146350 : Fin 149155) 967919
    Elkies28.K28Z028.datum692.translatedRoot Elkies28.K28Z028.datum693.translatedRoot Elkies28.K28Z028.datum694.translatedRoot
    Elkies28.K28Z028.datum692.exponent Elkies28.K28Z028.datum693.exponent Elkies28.K28Z028.datum694.exponent
    Elkies28.K28Z028.datum692.root Elkies28.K28Z028.datum693.root Elkies28.K28Z028.datum694.root
    76109 76110 76111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum692 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum692 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum692 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum693 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum693 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum693 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum694 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum694 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum694 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146350) =
      [(76109, 2), (76110, 2), (76111, 2)])

/-- Fully split scalar CSR row 146351, above 967961. -/
theorem row_146351 : ordinaryPi (FullData.A.row (146351 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967961) := ⟨Elkies28.K28Z028.datum696.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146351 : Fin 149155) 967961
    Elkies28.K28Z028.datum696.translatedRoot Elkies28.K28Z028.datum697.translatedRoot Elkies28.K28Z028.datum698.translatedRoot
    Elkies28.K28Z028.datum696.exponent Elkies28.K28Z028.datum697.exponent Elkies28.K28Z028.datum698.exponent
    Elkies28.K28Z028.datum696.root Elkies28.K28Z028.datum697.root Elkies28.K28Z028.datum698.root
    76113 76114 76115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum696 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum696 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum696 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum697 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum697 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum697 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum698 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum698 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum698 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum698 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum698 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146351) =
      [(76113, 2), (76114, 2), (76115, 2)])

/-- Fully split scalar CSR row 146352, above 967979. -/
theorem row_146352 : ordinaryPi (FullData.A.row (146352 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 967979) := ⟨Elkies28.K28Z028.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146352 : Fin 149155) 967979
    Elkies28.K28Z028.datum699.translatedRoot Elkies28.K28Z028.datum700.translatedRoot Elkies28.K28Z028.datum701.translatedRoot
    Elkies28.K28Z028.datum699.exponent Elkies28.K28Z028.datum700.exponent Elkies28.K28Z028.datum701.exponent
    Elkies28.K28Z028.datum699.root Elkies28.K28Z028.datum700.root Elkies28.K28Z028.datum701.root
    76116 76117 76118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum699 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum699 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum699 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum700 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum700 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum700 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum701 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum701 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum701 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146352) =
      [(76116, 2), (76117, 2), (76118, 2)])

/-- Fully split scalar CSR row 146353, above 968003. -/
theorem row_146353 : ordinaryPi (FullData.A.row (146353 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968003) := ⟨Elkies28.K28Z028.datum703.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146353 : Fin 149155) 968003
    Elkies28.K28Z028.datum703.translatedRoot Elkies28.K28Z028.datum704.translatedRoot Elkies28.K28Z028.datum705.translatedRoot
    Elkies28.K28Z028.datum703.exponent Elkies28.K28Z028.datum704.exponent Elkies28.K28Z028.datum705.exponent
    Elkies28.K28Z028.datum703.root Elkies28.K28Z028.datum704.root Elkies28.K28Z028.datum705.root
    76120 76121 76122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum703 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum703 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum703 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum704 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum704 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum704 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum705 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum705 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum705 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146353) =
      [(76120, 2), (76121, 2), (76122, 2)])

/-- Fully split scalar CSR row 146354, above 968041. -/
theorem row_146354 : ordinaryPi (FullData.A.row (146354 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968041) := ⟨Elkies28.K28Z028.datum708.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146354 : Fin 149155) 968041
    Elkies28.K28Z028.datum708.translatedRoot Elkies28.K28Z028.datum709.translatedRoot Elkies28.K28Z028.datum710.translatedRoot
    Elkies28.K28Z028.datum708.exponent Elkies28.K28Z028.datum709.exponent Elkies28.K28Z028.datum710.exponent
    Elkies28.K28Z028.datum708.root Elkies28.K28Z028.datum709.root Elkies28.K28Z028.datum710.root
    76125 76126 76127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum708 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum708 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum708 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum708 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum708 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum709 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum709 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum709 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum709 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum709 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum710 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum710 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum710 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum710 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum710 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146354) =
      [(76125, 2), (76126, 2), (76127, 2)])

/-- Fully split scalar CSR row 146355, above 968101. -/
theorem row_146355 : ordinaryPi (FullData.A.row (146355 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968101) := ⟨Elkies28.K28Z028.datum712.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146355 : Fin 149155) 968101
    Elkies28.K28Z028.datum712.translatedRoot Elkies28.K28Z028.datum713.translatedRoot Elkies28.K28Z028.datum714.translatedRoot
    Elkies28.K28Z028.datum712.exponent Elkies28.K28Z028.datum713.exponent Elkies28.K28Z028.datum714.exponent
    Elkies28.K28Z028.datum712.root Elkies28.K28Z028.datum713.root Elkies28.K28Z028.datum714.root
    76129 76130 76131
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum712 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum712 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum712 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum713 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum713 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum713 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum714 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum714 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum714 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76131, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146355) =
      [(76129, 2), (76130, 2), (76131, 2)])

/-- Fully split scalar CSR row 146356, above 968117. -/
theorem row_146356 : ordinaryPi (FullData.A.row (146356 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968117) := ⟨Elkies28.K28Z028.datum715.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146356 : Fin 149155) 968117
    Elkies28.K28Z028.datum715.translatedRoot Elkies28.K28Z028.datum716.translatedRoot Elkies28.K28Z028.datum717.translatedRoot
    Elkies28.K28Z028.datum715.exponent Elkies28.K28Z028.datum716.exponent Elkies28.K28Z028.datum717.exponent
    Elkies28.K28Z028.datum715.root Elkies28.K28Z028.datum716.root Elkies28.K28Z028.datum717.root
    76132 76133 76134
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum715 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum715 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum715 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum716 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum716 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum716 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum717 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum717 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum717 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76134, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146356) =
      [(76132, 2), (76133, 2), (76134, 2)])

/-- Fully split scalar CSR row 146357, above 968197. -/
theorem row_146357 : ordinaryPi (FullData.A.row (146357 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968197) := ⟨Elkies28.K28Z028.datum721.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146357 : Fin 149155) 968197
    Elkies28.K28Z028.datum721.translatedRoot Elkies28.K28Z028.datum722.translatedRoot Elkies28.K28Z028.datum723.translatedRoot
    Elkies28.K28Z028.datum721.exponent Elkies28.K28Z028.datum722.exponent Elkies28.K28Z028.datum723.exponent
    Elkies28.K28Z028.datum721.root Elkies28.K28Z028.datum722.root Elkies28.K28Z028.datum723.root
    76138 76139 76140
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum721 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum721 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum721 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum721 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum721 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76138, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum722 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum722 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum722 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum722 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum722 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76139, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum723 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum723 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum723 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum723 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum723 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76140, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146357) =
      [(76138, 2), (76139, 2), (76140, 2)])

/-- Fully split scalar CSR row 146358, above 968239. -/
theorem row_146358 : ordinaryPi (FullData.A.row (146358 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968239) := ⟨Elkies28.K28Z028.datum726.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146358 : Fin 149155) 968239
    Elkies28.K28Z028.datum726.translatedRoot Elkies28.K28Z028.datum727.translatedRoot Elkies28.K28Z028.datum728.translatedRoot
    Elkies28.K28Z028.datum726.exponent Elkies28.K28Z028.datum727.exponent Elkies28.K28Z028.datum728.exponent
    Elkies28.K28Z028.datum726.root Elkies28.K28Z028.datum727.root Elkies28.K28Z028.datum728.root
    76143 76144 76145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum726 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum726 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum726 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum727 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum727 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum727 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum728 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum728 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum728 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146358) =
      [(76143, 2), (76144, 2), (76145, 2)])

/-- Fully split scalar CSR row 146359, above 968381. -/
theorem row_146359 : ordinaryPi (FullData.A.row (146359 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968381) := ⟨Elkies28.K28Z028.datum735.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146359 : Fin 149155) 968381
    Elkies28.K28Z028.datum735.translatedRoot Elkies28.K28Z028.datum736.translatedRoot Elkies28.K28Z028.datum737.translatedRoot
    Elkies28.K28Z028.datum735.exponent Elkies28.K28Z028.datum736.exponent Elkies28.K28Z028.datum737.exponent
    Elkies28.K28Z028.datum735.root Elkies28.K28Z028.datum736.root Elkies28.K28Z028.datum737.root
    76152 76153 76154
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum735 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum735 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum735 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum736 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum736 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum736 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum737 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum737 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum737 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum737 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum737 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76154, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146359) =
      [(76152, 2), (76153, 2), (76154, 2)])

/-- Fully split scalar CSR row 146360, above 968419. -/
theorem row_146360 : ordinaryPi (FullData.A.row (146360 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968419) := ⟨Elkies28.K28Z028.datum739.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146360 : Fin 149155) 968419
    Elkies28.K28Z028.datum739.translatedRoot Elkies28.K28Z028.datum740.translatedRoot Elkies28.K28Z028.datum741.translatedRoot
    Elkies28.K28Z028.datum739.exponent Elkies28.K28Z028.datum740.exponent Elkies28.K28Z028.datum741.exponent
    Elkies28.K28Z028.datum739.root Elkies28.K28Z028.datum740.root Elkies28.K28Z028.datum741.root
    76156 76157 76158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum739 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum739 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum739 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum739 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum739 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum740 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum740 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum740 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum740 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum740 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum741 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum741 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum741 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146360) =
      [(76156, 2), (76157, 2), (76158, 2)])

/-- Fully split scalar CSR row 146361, above 968423. -/
theorem row_146361 : ordinaryPi (FullData.A.row (146361 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968423) := ⟨Elkies28.K28Z028.datum742.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146361 : Fin 149155) 968423
    Elkies28.K28Z028.datum742.translatedRoot Elkies28.K28Z028.datum743.translatedRoot Elkies28.K28Z028.datum744.translatedRoot
    Elkies28.K28Z028.datum742.exponent Elkies28.K28Z028.datum743.exponent Elkies28.K28Z028.datum744.exponent
    Elkies28.K28Z028.datum742.root Elkies28.K28Z028.datum743.root Elkies28.K28Z028.datum744.root
    76159 76160 76161
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum742 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum742 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum742 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum743 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum743 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum743 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum744 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum744 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum744 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76161, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146361) =
      [(76159, 2), (76160, 2), (76161, 2)])

/-- Fully split scalar CSR row 146362, above 968467. -/
theorem row_146362 : ordinaryPi (FullData.A.row (146362 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968467) := ⟨Elkies28.K28Z028.datum747.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146362 : Fin 149155) 968467
    Elkies28.K28Z028.datum747.translatedRoot Elkies28.K28Z028.datum748.translatedRoot Elkies28.K28Z028.datum749.translatedRoot
    Elkies28.K28Z028.datum747.exponent Elkies28.K28Z028.datum748.exponent Elkies28.K28Z028.datum749.exponent
    Elkies28.K28Z028.datum747.root Elkies28.K28Z028.datum748.root Elkies28.K28Z028.datum749.root
    76164 76165 76166
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum747 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum747 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum747 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum748 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum748 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum748 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum749 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum749 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum749 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76166, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146362) =
      [(76164, 2), (76165, 2), (76166, 2)])

/-- Fully split scalar CSR row 146363, above 968689. -/
theorem row_146363 : ordinaryPi (FullData.A.row (146363 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968689) := ⟨Elkies28.K28Z028.datum761.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146363 : Fin 149155) 968689
    Elkies28.K28Z028.datum761.translatedRoot Elkies28.K28Z028.datum762.translatedRoot Elkies28.K28Z028.datum763.translatedRoot
    Elkies28.K28Z028.datum761.exponent Elkies28.K28Z028.datum762.exponent Elkies28.K28Z028.datum763.exponent
    Elkies28.K28Z028.datum761.root Elkies28.K28Z028.datum762.root Elkies28.K28Z028.datum763.root
    76178 76179 76180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum761 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum761 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum761 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum762 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum762 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum762 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum762 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum762 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum763 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum763 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum763 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146363) =
      [(76178, 2), (76179, 2), (76180, 2)])

/-- Fully split scalar CSR row 146364, above 968761. -/
theorem row_146364 : ordinaryPi (FullData.A.row (146364 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968761) := ⟨Elkies28.K28Z028.datum765.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146364 : Fin 149155) 968761
    Elkies28.K28Z028.datum765.translatedRoot Elkies28.K28Z028.datum766.translatedRoot Elkies28.K28Z028.datum767.translatedRoot
    Elkies28.K28Z028.datum765.exponent Elkies28.K28Z028.datum766.exponent Elkies28.K28Z028.datum767.exponent
    Elkies28.K28Z028.datum765.root Elkies28.K28Z028.datum766.root Elkies28.K28Z028.datum767.root
    76182 76183 76184
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum765 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum765 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum765 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76182, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum766 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum766 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum766 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum766 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum766 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum767 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum767 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum767 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76184, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146364) =
      [(76182, 2), (76183, 2), (76184, 2)])

/-- Fully split scalar CSR row 146365, above 968801. -/
theorem row_146365 : ordinaryPi (FullData.A.row (146365 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968801) := ⟨Elkies28.K28Z028.datum768.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146365 : Fin 149155) 968801
    Elkies28.K28Z028.datum768.translatedRoot Elkies28.K28Z028.datum769.translatedRoot Elkies28.K28Z028.datum770.translatedRoot
    Elkies28.K28Z028.datum768.exponent Elkies28.K28Z028.datum769.exponent Elkies28.K28Z028.datum770.exponent
    Elkies28.K28Z028.datum768.root Elkies28.K28Z028.datum769.root Elkies28.K28Z028.datum770.root
    76185 76186 76187
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum768 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum768 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum768 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum769 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum769 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum769 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76186, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum770 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum770 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum770 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76187, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146365) =
      [(76185, 2), (76186, 2), (76187, 2)])

/-- Fully split scalar CSR row 146366, above 968827. -/
theorem row_146366 : ordinaryPi (FullData.A.row (146366 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968827) := ⟨Elkies28.K28Z028.datum773.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146366 : Fin 149155) 968827
    Elkies28.K28Z028.datum773.translatedRoot Elkies28.K28Z028.datum774.translatedRoot Elkies28.K28Z028.datum775.translatedRoot
    Elkies28.K28Z028.datum773.exponent Elkies28.K28Z028.datum774.exponent Elkies28.K28Z028.datum775.exponent
    Elkies28.K28Z028.datum773.root Elkies28.K28Z028.datum774.root Elkies28.K28Z028.datum775.root
    76190 76191 76192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum773 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum773 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum773 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum774 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum774 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum774 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum774 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum774 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum775 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum775 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum775 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146366) =
      [(76190, 2), (76191, 2), (76192, 2)])

/-- Fully split scalar CSR row 146367, above 968879. -/
theorem row_146367 : ordinaryPi (FullData.A.row (146367 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 968879) := ⟨Elkies28.K28Z028.datum777.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146367 : Fin 149155) 968879
    Elkies28.K28Z028.datum777.translatedRoot Elkies28.K28Z028.datum778.translatedRoot Elkies28.K28Z028.datum779.translatedRoot
    Elkies28.K28Z028.datum777.exponent Elkies28.K28Z028.datum778.exponent Elkies28.K28Z028.datum779.exponent
    Elkies28.K28Z028.datum777.root Elkies28.K28Z028.datum778.root Elkies28.K28Z028.datum779.root
    76194 76195 76196
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum777 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum777 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum777 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76194, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum778 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum778 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum778 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum779 ∈ Elkies28.K28C380.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum779 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum779 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76196, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146367) =
      [(76194, 2), (76195, 2), (76196, 2)])

/-- Fully split scalar CSR row 146368, above 969109. -/
theorem row_146368 : ordinaryPi (FullData.A.row (146368 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969109) := ⟨Elkies28.K28Z028.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146368 : Fin 149155) 969109
    Elkies28.K28Z028.datum788.translatedRoot Elkies28.K28Z028.datum789.translatedRoot Elkies28.K28Z028.datum790.translatedRoot
    Elkies28.K28Z028.datum788.exponent Elkies28.K28Z028.datum789.exponent Elkies28.K28Z028.datum790.exponent
    Elkies28.K28Z028.datum788.root Elkies28.K28Z028.datum789.root Elkies28.K28Z028.datum790.root
    76205 76206 76207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum788 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum788 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum788 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum789 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum789 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum789 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum790 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum790 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum790 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146368) =
      [(76205, 2), (76206, 2), (76207, 2)])

/-- Fully split scalar CSR row 146369, above 969233. -/
theorem row_146369 : ordinaryPi (FullData.A.row (146369 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969233) := ⟨Elkies28.K28Z028.datum794.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146369 : Fin 149155) 969233
    Elkies28.K28Z028.datum794.translatedRoot Elkies28.K28Z028.datum795.translatedRoot Elkies28.K28Z028.datum796.translatedRoot
    Elkies28.K28Z028.datum794.exponent Elkies28.K28Z028.datum795.exponent Elkies28.K28Z028.datum796.exponent
    Elkies28.K28Z028.datum794.root Elkies28.K28Z028.datum795.root Elkies28.K28Z028.datum796.root
    76211 76212 76213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum794 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum794 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum794 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum795 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum795 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum795 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum796 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum796 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum796 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146369) =
      [(76211, 2), (76212, 2), (76213, 2)])

/-- Fully split scalar CSR row 146370, above 969407. -/
theorem row_146370 : ordinaryPi (FullData.A.row (146370 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969407) := ⟨Elkies28.K28Z028.datum804.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146370 : Fin 149155) 969407
    Elkies28.K28Z028.datum804.translatedRoot Elkies28.K28Z028.datum805.translatedRoot Elkies28.K28Z028.datum806.translatedRoot
    Elkies28.K28Z028.datum804.exponent Elkies28.K28Z028.datum805.exponent Elkies28.K28Z028.datum806.exponent
    Elkies28.K28Z028.datum804.root Elkies28.K28Z028.datum805.root Elkies28.K28Z028.datum806.root
    76221 76222 76223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum804 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum804 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum804 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum805 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum805 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum805 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum806 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum806 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum806 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146370) =
      [(76221, 2), (76222, 2), (76223, 2)])

/-- Fully split scalar CSR row 146371, above 969443. -/
theorem row_146371 : ordinaryPi (FullData.A.row (146371 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969443) := ⟨Elkies28.K28Z028.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146371 : Fin 149155) 969443
    Elkies28.K28Z028.datum809.translatedRoot Elkies28.K28Z028.datum810.translatedRoot Elkies28.K28Z028.datum811.translatedRoot
    Elkies28.K28Z028.datum809.exponent Elkies28.K28Z028.datum810.exponent Elkies28.K28Z028.datum811.exponent
    Elkies28.K28Z028.datum809.root Elkies28.K28Z028.datum810.root Elkies28.K28Z028.datum811.root
    76226 76227 76228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum809 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum809 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum809 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum810 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum810 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum810 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum811 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum811 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum811 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146371) =
      [(76226, 2), (76227, 2), (76228, 2)])

/-- Fully split scalar CSR row 146372, above 969461. -/
theorem row_146372 : ordinaryPi (FullData.A.row (146372 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969461) := ⟨Elkies28.K28Z028.datum812.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146372 : Fin 149155) 969461
    Elkies28.K28Z028.datum812.translatedRoot Elkies28.K28Z028.datum813.translatedRoot Elkies28.K28Z028.datum814.translatedRoot
    Elkies28.K28Z028.datum812.exponent Elkies28.K28Z028.datum813.exponent Elkies28.K28Z028.datum814.exponent
    Elkies28.K28Z028.datum812.root Elkies28.K28Z028.datum813.root Elkies28.K28Z028.datum814.root
    76229 76230 76231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum812 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum812 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum812 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum813 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum813 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum813 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum814 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum814 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum814 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146372) =
      [(76229, 2), (76230, 2), (76231, 2)])

/-- Fully split scalar CSR row 146373, above 969467. -/
theorem row_146373 : ordinaryPi (FullData.A.row (146373 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969467) := ⟨Elkies28.K28Z028.datum815.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146373 : Fin 149155) 969467
    Elkies28.K28Z028.datum815.translatedRoot Elkies28.K28Z028.datum816.translatedRoot Elkies28.K28Z028.datum817.translatedRoot
    Elkies28.K28Z028.datum815.exponent Elkies28.K28Z028.datum816.exponent Elkies28.K28Z028.datum817.exponent
    Elkies28.K28Z028.datum815.root Elkies28.K28Z028.datum816.root Elkies28.K28Z028.datum817.root
    76232 76233 76234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum815 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum815 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum815 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum816 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum816 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum816 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum817 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum817 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum817 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146373) =
      [(76232, 2), (76233, 2), (76234, 2)])

/-- Fully split scalar CSR row 146374, above 969503. -/
theorem row_146374 : ordinaryPi (FullData.A.row (146374 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969503) := ⟨Elkies28.K28Z028.datum819.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146374 : Fin 149155) 969503
    Elkies28.K28Z028.datum819.translatedRoot Elkies28.K28Z028.datum820.translatedRoot Elkies28.K28Z028.datum821.translatedRoot
    Elkies28.K28Z028.datum819.exponent Elkies28.K28Z028.datum820.exponent Elkies28.K28Z028.datum821.exponent
    Elkies28.K28Z028.datum819.root Elkies28.K28Z028.datum820.root Elkies28.K28Z028.datum821.root
    76236 76237 76238
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum819 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum819 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum819 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76236, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum820 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum820 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum820 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum821 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum821 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum821 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76238, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146374) =
      [(76236, 2), (76237, 2), (76238, 2)])

/-- Fully split scalar CSR row 146375, above 969593. -/
theorem row_146375 : ordinaryPi (FullData.A.row (146375 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969593) := ⟨Elkies28.K28Z028.datum824.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146375 : Fin 149155) 969593
    Elkies28.K28Z028.datum824.translatedRoot Elkies28.K28Z028.datum825.translatedRoot Elkies28.K28Z028.datum826.translatedRoot
    Elkies28.K28Z028.datum824.exponent Elkies28.K28Z028.datum825.exponent Elkies28.K28Z028.datum826.exponent
    Elkies28.K28Z028.datum824.root Elkies28.K28Z028.datum825.root Elkies28.K28Z028.datum826.root
    76241 76242 76243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum824 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum824 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum824 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum825 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum825 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum825 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum826 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum826 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum826 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum826 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum826 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146375) =
      [(76241, 2), (76242, 2), (76243, 2)])

/-- Fully split scalar CSR row 146376, above 969667. -/
theorem row_146376 : ordinaryPi (FullData.A.row (146376 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969667) := ⟨Elkies28.K28Z028.datum829.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146376 : Fin 149155) 969667
    Elkies28.K28Z028.datum829.translatedRoot Elkies28.K28Z028.datum830.translatedRoot Elkies28.K28Z028.datum831.translatedRoot
    Elkies28.K28Z028.datum829.exponent Elkies28.K28Z028.datum830.exponent Elkies28.K28Z028.datum831.exponent
    Elkies28.K28Z028.datum829.root Elkies28.K28Z028.datum830.root Elkies28.K28Z028.datum831.root
    76246 76247 76248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum829 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum829 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum829 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum830 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum830 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum830 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum831 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum831 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum831 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146376) =
      [(76246, 2), (76247, 2), (76248, 2)])

/-- Fully split scalar CSR row 146377, above 969679. -/
theorem row_146377 : ordinaryPi (FullData.A.row (146377 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969679) := ⟨Elkies28.K28Z028.datum833.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146377 : Fin 149155) 969679
    Elkies28.K28Z028.datum833.translatedRoot Elkies28.K28Z028.datum834.translatedRoot Elkies28.K28Z028.datum835.translatedRoot
    Elkies28.K28Z028.datum833.exponent Elkies28.K28Z028.datum834.exponent Elkies28.K28Z028.datum835.exponent
    Elkies28.K28Z028.datum833.root Elkies28.K28Z028.datum834.root Elkies28.K28Z028.datum835.root
    76250 76251 76252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum833 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum833 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum833 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum834 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum834 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum834 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum835 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum835 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum835 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146377) =
      [(76250, 2), (76251, 2), (76252, 2)])

/-- Fully split scalar CSR row 146378, above 969719. -/
theorem row_146378 : ordinaryPi (FullData.A.row (146378 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969719) := ⟨Elkies28.K28Z028.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146378 : Fin 149155) 969719
    Elkies28.K28Z028.datum836.translatedRoot Elkies28.K28Z028.datum837.translatedRoot Elkies28.K28Z028.datum838.translatedRoot
    Elkies28.K28Z028.datum836.exponent Elkies28.K28Z028.datum837.exponent Elkies28.K28Z028.datum838.exponent
    Elkies28.K28Z028.datum836.root Elkies28.K28Z028.datum837.root Elkies28.K28Z028.datum838.root
    76253 76254 76255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum836 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum836 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum836 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum837 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum837 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum837 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum838 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum838 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum838 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146378) =
      [(76253, 2), (76254, 2), (76255, 2)])

/-- Fully split scalar CSR row 146379, above 969797. -/
theorem row_146379 : ordinaryPi (FullData.A.row (146379 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969797) := ⟨Elkies28.K28Z028.datum841.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146379 : Fin 149155) 969797
    Elkies28.K28Z028.datum841.translatedRoot Elkies28.K28Z028.datum842.translatedRoot Elkies28.K28Z028.datum843.translatedRoot
    Elkies28.K28Z028.datum841.exponent Elkies28.K28Z028.datum842.exponent Elkies28.K28Z028.datum843.exponent
    Elkies28.K28Z028.datum841.root Elkies28.K28Z028.datum842.root Elkies28.K28Z028.datum843.root
    76258 76259 76260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum841 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum841 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum841 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum842 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum842 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum842 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum843 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum843 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum843 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146379) =
      [(76258, 2), (76259, 2), (76260, 2)])

/-- Fully split scalar CSR row 146380, above 969889. -/
theorem row_146380 : ordinaryPi (FullData.A.row (146380 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969889) := ⟨Elkies28.K28Z028.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146380 : Fin 149155) 969889
    Elkies28.K28Z028.datum847.translatedRoot Elkies28.K28Z028.datum848.translatedRoot Elkies28.K28Z028.datum849.translatedRoot
    Elkies28.K28Z028.datum847.exponent Elkies28.K28Z028.datum848.exponent Elkies28.K28Z028.datum849.exponent
    Elkies28.K28Z028.datum847.root Elkies28.K28Z028.datum848.root Elkies28.K28Z028.datum849.root
    76264 76265 76266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum847 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum847 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum847 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum848 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum848 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum848 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum849 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum849 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum849 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146380) =
      [(76264, 2), (76265, 2), (76266, 2)])

/-- Fully split scalar CSR row 146381, above 969923. -/
theorem row_146381 : ordinaryPi (FullData.A.row (146381 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 969923) := ⟨Elkies28.K28Z028.datum852.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146381 : Fin 149155) 969923
    Elkies28.K28Z028.datum852.translatedRoot Elkies28.K28Z028.datum853.translatedRoot Elkies28.K28Z028.datum854.translatedRoot
    Elkies28.K28Z028.datum852.exponent Elkies28.K28Z028.datum853.exponent Elkies28.K28Z028.datum854.exponent
    Elkies28.K28Z028.datum852.root Elkies28.K28Z028.datum853.root Elkies28.K28Z028.datum854.root
    76269 76270 76271
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum852 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum852 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum852 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum853 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum853 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum853 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum854 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum854 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum854 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76271, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146381) =
      [(76269, 2), (76270, 2), (76271, 2)])

/-- Fully split scalar CSR row 146382, above 970027. -/
theorem row_146382 : ordinaryPi (FullData.A.row (146382 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970027) := ⟨Elkies28.K28Z028.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146382 : Fin 149155) 970027
    Elkies28.K28Z028.datum857.translatedRoot Elkies28.K28Z028.datum858.translatedRoot Elkies28.K28Z028.datum859.translatedRoot
    Elkies28.K28Z028.datum857.exponent Elkies28.K28Z028.datum858.exponent Elkies28.K28Z028.datum859.exponent
    Elkies28.K28Z028.datum857.root Elkies28.K28Z028.datum858.root Elkies28.K28Z028.datum859.root
    76274 76275 76276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum857 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum857 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum857 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum858 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum858 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum858 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum859 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum859 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum859 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146382) =
      [(76274, 2), (76275, 2), (76276, 2)])

/-- Fully split scalar CSR row 146383, above 970069. -/
theorem row_146383 : ordinaryPi (FullData.A.row (146383 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970069) := ⟨Elkies28.K28Z028.datum864.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146383 : Fin 149155) 970069
    Elkies28.K28Z028.datum864.translatedRoot Elkies28.K28Z028.datum865.translatedRoot Elkies28.K28Z028.datum866.translatedRoot
    Elkies28.K28Z028.datum864.exponent Elkies28.K28Z028.datum865.exponent Elkies28.K28Z028.datum866.exponent
    Elkies28.K28Z028.datum864.root Elkies28.K28Z028.datum865.root Elkies28.K28Z028.datum866.root
    76281 76282 76283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum864 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum864 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum864 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum864 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum864 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum865 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum865 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum865 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum866 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum866 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum866 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146383) =
      [(76281, 2), (76282, 2), (76283, 2)])

/-- Fully split scalar CSR row 146384, above 970087. -/
theorem row_146384 : ordinaryPi (FullData.A.row (146384 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970087) := ⟨Elkies28.K28Z028.datum867.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146384 : Fin 149155) 970087
    Elkies28.K28Z028.datum867.translatedRoot Elkies28.K28Z028.datum868.translatedRoot Elkies28.K28Z028.datum869.translatedRoot
    Elkies28.K28Z028.datum867.exponent Elkies28.K28Z028.datum868.exponent Elkies28.K28Z028.datum869.exponent
    Elkies28.K28Z028.datum867.root Elkies28.K28Z028.datum868.root Elkies28.K28Z028.datum869.root
    76284 76285 76286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum867 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum867 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum867 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum868 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum868 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum868 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum868 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum868 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum869 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum869 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum869 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146384) =
      [(76284, 2), (76285, 2), (76286, 2)])

/-- Fully split scalar CSR row 146385, above 970091. -/
theorem row_146385 : ordinaryPi (FullData.A.row (146385 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970091) := ⟨Elkies28.K28Z028.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146385 : Fin 149155) 970091
    Elkies28.K28Z028.datum870.translatedRoot Elkies28.K28Z028.datum871.translatedRoot Elkies28.K28Z028.datum872.translatedRoot
    Elkies28.K28Z028.datum870.exponent Elkies28.K28Z028.datum871.exponent Elkies28.K28Z028.datum872.exponent
    Elkies28.K28Z028.datum870.root Elkies28.K28Z028.datum871.root Elkies28.K28Z028.datum872.root
    76287 76288 76289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum870 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum870 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum870 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum871 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum871 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum871 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum872 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum872 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum872 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146385) =
      [(76287, 2), (76288, 2), (76289, 2)])

/-- Fully split scalar CSR row 146386, above 970261. -/
theorem row_146386 : ordinaryPi (FullData.A.row (146386 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970261) := ⟨Elkies28.K28Z028.datum878.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146386 : Fin 149155) 970261
    Elkies28.K28Z028.datum878.translatedRoot Elkies28.K28Z028.datum879.translatedRoot Elkies28.K28Z028.datum880.translatedRoot
    Elkies28.K28Z028.datum878.exponent Elkies28.K28Z028.datum879.exponent Elkies28.K28Z028.datum880.exponent
    Elkies28.K28Z028.datum878.root Elkies28.K28Z028.datum879.root Elkies28.K28Z028.datum880.root
    76295 76296 76297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum878 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum878 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum878 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum879 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum879 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum879 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum880 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum880 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum880 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146386) =
      [(76295, 2), (76296, 2), (76297, 2)])

/-- Fully split scalar CSR row 146387, above 970537. -/
theorem row_146387 : ordinaryPi (FullData.A.row (146387 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970537) := ⟨Elkies28.K28Z028.datum890.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146387 : Fin 149155) 970537
    Elkies28.K28Z028.datum890.translatedRoot Elkies28.K28Z028.datum891.translatedRoot Elkies28.K28Z028.datum892.translatedRoot
    Elkies28.K28Z028.datum890.exponent Elkies28.K28Z028.datum891.exponent Elkies28.K28Z028.datum892.exponent
    Elkies28.K28Z028.datum890.root Elkies28.K28Z028.datum891.root Elkies28.K28Z028.datum892.root
    76307 76308 76309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum890 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum890 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum890 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum890 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum890 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum891 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum891 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum891 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum891 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum891 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum892 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum892 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum892 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum892 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum892 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146387) =
      [(76307, 2), (76308, 2), (76309, 2)])

/-- Fully split scalar CSR row 146388, above 970573. -/
theorem row_146388 : ordinaryPi (FullData.A.row (146388 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970573) := ⟨Elkies28.K28Z028.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146388 : Fin 149155) 970573
    Elkies28.K28Z028.datum895.translatedRoot Elkies28.K28Z028.datum896.translatedRoot Elkies28.K28Z028.datum897.translatedRoot
    Elkies28.K28Z028.datum895.exponent Elkies28.K28Z028.datum896.exponent Elkies28.K28Z028.datum897.exponent
    Elkies28.K28Z028.datum895.root Elkies28.K28Z028.datum896.root Elkies28.K28Z028.datum897.root
    76312 76313 76314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum895 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum895 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum895 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum896 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum896 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum896 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum897 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum897 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum897 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146388) =
      [(76312, 2), (76313, 2), (76314, 2)])

/-- Fully split scalar CSR row 146389, above 970687. -/
theorem row_146389 : ordinaryPi (FullData.A.row (146389 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970687) := ⟨Elkies28.K28Z028.datum902.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146389 : Fin 149155) 970687
    Elkies28.K28Z028.datum902.translatedRoot Elkies28.K28Z028.datum903.translatedRoot Elkies28.K28Z028.datum904.translatedRoot
    Elkies28.K28Z028.datum902.exponent Elkies28.K28Z028.datum903.exponent Elkies28.K28Z028.datum904.exponent
    Elkies28.K28Z028.datum902.root Elkies28.K28Z028.datum903.root Elkies28.K28Z028.datum904.root
    76319 76320 76321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum902 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum902 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum902 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum903 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum903 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum903 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum904 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum904 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum904 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146389) =
      [(76319, 2), (76320, 2), (76321, 2)])

/-- Fully split scalar CSR row 146390, above 970847. -/
theorem row_146390 : ordinaryPi (FullData.A.row (146390 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970847) := ⟨Elkies28.K28Z028.datum911.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146390 : Fin 149155) 970847
    Elkies28.K28Z028.datum911.translatedRoot Elkies28.K28Z028.datum912.translatedRoot Elkies28.K28Z028.datum913.translatedRoot
    Elkies28.K28Z028.datum911.exponent Elkies28.K28Z028.datum912.exponent Elkies28.K28Z028.datum913.exponent
    Elkies28.K28Z028.datum911.root Elkies28.K28Z028.datum912.root Elkies28.K28Z028.datum913.root
    76328 76329 76330
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum911 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum911 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum911 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum912 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum912 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum912 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum913 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum913 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum913 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76330, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146390) =
      [(76328, 2), (76329, 2), (76330, 2)])

/-- Fully split scalar CSR row 146391, above 970909. -/
theorem row_146391 : ordinaryPi (FullData.A.row (146391 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 970909) := ⟨Elkies28.K28Z028.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146391 : Fin 149155) 970909
    Elkies28.K28Z028.datum918.translatedRoot Elkies28.K28Z028.datum919.translatedRoot Elkies28.K28Z028.datum920.translatedRoot
    Elkies28.K28Z028.datum918.exponent Elkies28.K28Z028.datum919.exponent Elkies28.K28Z028.datum920.exponent
    Elkies28.K28Z028.datum918.root Elkies28.K28Z028.datum919.root Elkies28.K28Z028.datum920.root
    76335 76336 76337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum918 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum918 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum918 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum919 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum919 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum919 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum920 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum920 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum920 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146391) =
      [(76335, 2), (76336, 2), (76337, 2)])

/-- Fully split scalar CSR row 146392, above 971099. -/
theorem row_146392 : ordinaryPi (FullData.A.row (146392 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971099) := ⟨Elkies28.K28Z028.datum929.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146392 : Fin 149155) 971099
    Elkies28.K28Z028.datum929.translatedRoot Elkies28.K28Z028.datum930.translatedRoot Elkies28.K28Z028.datum931.translatedRoot
    Elkies28.K28Z028.datum929.exponent Elkies28.K28Z028.datum930.exponent Elkies28.K28Z028.datum931.exponent
    Elkies28.K28Z028.datum929.root Elkies28.K28Z028.datum930.root Elkies28.K28Z028.datum931.root
    76346 76347 76348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum929 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum929 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum929 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum929 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum929 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum930 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum930 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum930 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum931 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum931 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum931 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146392) =
      [(76346, 2), (76347, 2), (76348, 2)])

/-- Fully split scalar CSR row 146393, above 971153. -/
theorem row_146393 : ordinaryPi (FullData.A.row (146393 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971153) := ⟨Elkies28.K28Z028.datum935.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146393 : Fin 149155) 971153
    Elkies28.K28Z028.datum935.translatedRoot Elkies28.K28Z028.datum936.translatedRoot Elkies28.K28Z028.datum937.translatedRoot
    Elkies28.K28Z028.datum935.exponent Elkies28.K28Z028.datum936.exponent Elkies28.K28Z028.datum937.exponent
    Elkies28.K28Z028.datum935.root Elkies28.K28Z028.datum936.root Elkies28.K28Z028.datum937.root
    76352 76353 76354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum935 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum935 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum935 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum936 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum936 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum936 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum937 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum937 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum937 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146393) =
      [(76352, 2), (76353, 2), (76354, 2)])

/-- Fully split scalar CSR row 146394, above 971237. -/
theorem row_146394 : ordinaryPi (FullData.A.row (146394 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971237) := ⟨Elkies28.K28Z028.datum939.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146394 : Fin 149155) 971237
    Elkies28.K28Z028.datum939.translatedRoot Elkies28.K28Z028.datum940.translatedRoot Elkies28.K28Z028.datum941.translatedRoot
    Elkies28.K28Z028.datum939.exponent Elkies28.K28Z028.datum940.exponent Elkies28.K28Z028.datum941.exponent
    Elkies28.K28Z028.datum939.root Elkies28.K28Z028.datum940.root Elkies28.K28Z028.datum941.root
    76356 76357 76358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum939 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum939 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum939 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum940 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum940 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum940 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum941 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum941 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum941 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146394) =
      [(76356, 2), (76357, 2), (76358, 2)])

/-- Fully split scalar CSR row 146395, above 971441. -/
theorem row_146395 : ordinaryPi (FullData.A.row (146395 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971441) := ⟨Elkies28.K28Z028.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146395 : Fin 149155) 971441
    Elkies28.K28Z028.datum952.translatedRoot Elkies28.K28Z028.datum953.translatedRoot Elkies28.K28Z028.datum954.translatedRoot
    Elkies28.K28Z028.datum952.exponent Elkies28.K28Z028.datum953.exponent Elkies28.K28Z028.datum954.exponent
    Elkies28.K28Z028.datum952.root Elkies28.K28Z028.datum953.root Elkies28.K28Z028.datum954.root
    76369 76370 76371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum952 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum952 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum952 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum953 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum953 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum953 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum954 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum954 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum954 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146395) =
      [(76369, 2), (76370, 2), (76371, 2)])

/-- Fully split scalar CSR row 146396, above 971549. -/
theorem row_146396 : ordinaryPi (FullData.A.row (146396 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971549) := ⟨Elkies28.K28Z028.datum961.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146396 : Fin 149155) 971549
    Elkies28.K28Z028.datum961.translatedRoot Elkies28.K28Z028.datum962.translatedRoot Elkies28.K28Z028.datum963.translatedRoot
    Elkies28.K28Z028.datum961.exponent Elkies28.K28Z028.datum962.exponent Elkies28.K28Z028.datum963.exponent
    Elkies28.K28Z028.datum961.root Elkies28.K28Z028.datum962.root Elkies28.K28Z028.datum963.root
    76378 76379 76380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum961 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum961 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum961 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum962 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum962 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum962 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum963 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum963 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum963 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146396) =
      [(76378, 2), (76379, 2), (76380, 2)])

/-- Fully split scalar CSR row 146397, above 971651. -/
theorem row_146397 : ordinaryPi (FullData.A.row (146397 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971651) := ⟨Elkies28.K28Z028.datum967.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146397 : Fin 149155) 971651
    Elkies28.K28Z028.datum967.translatedRoot Elkies28.K28Z028.datum968.translatedRoot Elkies28.K28Z028.datum969.translatedRoot
    Elkies28.K28Z028.datum967.exponent Elkies28.K28Z028.datum968.exponent Elkies28.K28Z028.datum969.exponent
    Elkies28.K28Z028.datum967.root Elkies28.K28Z028.datum968.root Elkies28.K28Z028.datum969.root
    76384 76385 76386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum967 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum967 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum967 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum968 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum968 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum968 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum969 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum969 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum969 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum969 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum969 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146397) =
      [(76384, 2), (76385, 2), (76386, 2)])

/-- Fully split scalar CSR row 146398, above 971759. -/
theorem row_146398 : ordinaryPi (FullData.A.row (146398 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971759) := ⟨Elkies28.K28Z028.datum976.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146398 : Fin 149155) 971759
    Elkies28.K28Z028.datum976.translatedRoot Elkies28.K28Z028.datum977.translatedRoot Elkies28.K28Z028.datum978.translatedRoot
    Elkies28.K28Z028.datum976.exponent Elkies28.K28Z028.datum977.exponent Elkies28.K28Z028.datum978.exponent
    Elkies28.K28Z028.datum976.root Elkies28.K28Z028.datum977.root Elkies28.K28Z028.datum978.root
    76393 76394 76395
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum976 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum976 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum976 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum976 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum976 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76393, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum977 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum977 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum977 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum977 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum977 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum978 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum978 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum978 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76395, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146398) =
      [(76393, 2), (76394, 2), (76395, 2)])

/-- Fully split scalar CSR row 146399, above 971821. -/
theorem row_146399 : ordinaryPi (FullData.A.row (146399 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971821) := ⟨Elkies28.K28Z028.datum980.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146399 : Fin 149155) 971821
    Elkies28.K28Z028.datum980.translatedRoot Elkies28.K28Z028.datum981.translatedRoot Elkies28.K28Z028.datum982.translatedRoot
    Elkies28.K28Z028.datum980.exponent Elkies28.K28Z028.datum981.exponent Elkies28.K28Z028.datum982.exponent
    Elkies28.K28Z028.datum980.root Elkies28.K28Z028.datum981.root Elkies28.K28Z028.datum982.root
    76397 76398 76399
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum980 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum980 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum980 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum981 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum981 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum981 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76398, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum982 ∈ Elkies28.K28C381.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum982 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum982 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76399, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146399) =
      [(76397, 2), (76398, 2), (76399, 2)])

/-- Fully split scalar CSR row 146400, above 971863. -/
theorem row_146400 : ordinaryPi (FullData.A.row (146400 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971863) := ⟨Elkies28.K28Z028.datum985.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146400 : Fin 149155) 971863
    Elkies28.K28Z028.datum985.translatedRoot Elkies28.K28Z028.datum986.translatedRoot Elkies28.K28Z028.datum987.translatedRoot
    Elkies28.K28Z028.datum985.exponent Elkies28.K28Z028.datum986.exponent Elkies28.K28Z028.datum987.exponent
    Elkies28.K28Z028.datum985.root Elkies28.K28Z028.datum986.root Elkies28.K28Z028.datum987.root
    76402 76403 76404
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum985 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum985 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum985 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum986 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum986 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum986 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76403, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum987 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum987 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum987 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76404, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146400) =
      [(76402, 2), (76403, 2), (76404, 2)])

/-- Fully split scalar CSR row 146401, above 971903. -/
theorem row_146401 : ordinaryPi (FullData.A.row (146401 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971903) := ⟨Elkies28.K28Z028.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146401 : Fin 149155) 971903
    Elkies28.K28Z028.datum989.translatedRoot Elkies28.K28Z028.datum990.translatedRoot Elkies28.K28Z028.datum991.translatedRoot
    Elkies28.K28Z028.datum989.exponent Elkies28.K28Z028.datum990.exponent Elkies28.K28Z028.datum991.exponent
    Elkies28.K28Z028.datum989.root Elkies28.K28Z028.datum990.root Elkies28.K28Z028.datum991.root
    76406 76407 76408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum989 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum989 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum989 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum990 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum990 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum990 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum991 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum991 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum991 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146401) =
      [(76406, 2), (76407, 2), (76408, 2)])

/-- Fully split scalar CSR row 146402, above 971921. -/
theorem row_146402 : ordinaryPi (FullData.A.row (146402 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 971921) := ⟨Elkies28.K28Z028.datum992.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146402 : Fin 149155) 971921
    Elkies28.K28Z028.datum992.translatedRoot Elkies28.K28Z028.datum993.translatedRoot Elkies28.K28Z028.datum994.translatedRoot
    Elkies28.K28Z028.datum992.exponent Elkies28.K28Z028.datum993.exponent Elkies28.K28Z028.datum994.exponent
    Elkies28.K28Z028.datum992.root Elkies28.K28Z028.datum993.root Elkies28.K28Z028.datum994.root
    76409 76410 76411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum992 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum992 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum992 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum993 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum993 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum993 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum994 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum994 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum994 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z028.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146402) =
      [(76409, 2), (76410, 2), (76411, 2)])

/-- Fully split scalar CSR row 146403, above 972029. -/
theorem row_146403 : ordinaryPi (FullData.A.row (146403 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972029) := ⟨Elkies28.K28Z029.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146403 : Fin 149155) 972029
    Elkies28.K28Z029.datum001.translatedRoot Elkies28.K28Z029.datum002.translatedRoot Elkies28.K28Z029.datum003.translatedRoot
    Elkies28.K28Z029.datum001.exponent Elkies28.K28Z029.datum002.exponent Elkies28.K28Z029.datum003.exponent
    Elkies28.K28Z029.datum001.root Elkies28.K28Z029.datum002.root Elkies28.K28Z029.datum003.root
    76418 76419 76420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum001 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum001 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum001 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum002 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum002 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum002 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum003 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum003 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum003 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146403) =
      [(76418, 2), (76419, 2), (76420, 2)])

/-- Fully split scalar CSR row 146404, above 972091. -/
theorem row_146404 : ordinaryPi (FullData.A.row (146404 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972091) := ⟨Elkies28.K28Z029.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146404 : Fin 149155) 972091
    Elkies28.K28Z029.datum007.translatedRoot Elkies28.K28Z029.datum008.translatedRoot Elkies28.K28Z029.datum009.translatedRoot
    Elkies28.K28Z029.datum007.exponent Elkies28.K28Z029.datum008.exponent Elkies28.K28Z029.datum009.exponent
    Elkies28.K28Z029.datum007.root Elkies28.K28Z029.datum008.root Elkies28.K28Z029.datum009.root
    76424 76425 76426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum007 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum007 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum007 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum008 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum008 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum008 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum009 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum009 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum009 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146404) =
      [(76424, 2), (76425, 2), (76426, 2)])

/-- Fully split scalar CSR row 146405, above 972313. -/
theorem row_146405 : ordinaryPi (FullData.A.row (146405 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972313) := ⟨Elkies28.K28Z029.datum022.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146405 : Fin 149155) 972313
    Elkies28.K28Z029.datum022.translatedRoot Elkies28.K28Z029.datum023.translatedRoot Elkies28.K28Z029.datum024.translatedRoot
    Elkies28.K28Z029.datum022.exponent Elkies28.K28Z029.datum023.exponent Elkies28.K28Z029.datum024.exponent
    Elkies28.K28Z029.datum022.root Elkies28.K28Z029.datum023.root Elkies28.K28Z029.datum024.root
    76439 76440 76441
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum022 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum022 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum022 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76439, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum023 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum023 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum023 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum024 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum024 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum024 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76441, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146405) =
      [(76439, 2), (76440, 2), (76441, 2)])

/-- Fully split scalar CSR row 146406, above 972329. -/
theorem row_146406 : ordinaryPi (FullData.A.row (146406 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972329) := ⟨Elkies28.K28Z029.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146406 : Fin 149155) 972329
    Elkies28.K28Z029.datum026.translatedRoot Elkies28.K28Z029.datum027.translatedRoot Elkies28.K28Z029.datum028.translatedRoot
    Elkies28.K28Z029.datum026.exponent Elkies28.K28Z029.datum027.exponent Elkies28.K28Z029.datum028.exponent
    Elkies28.K28Z029.datum026.root Elkies28.K28Z029.datum027.root Elkies28.K28Z029.datum028.root
    76443 76444 76445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum026 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum026 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum026 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum027 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum027 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum027 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum028 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum028 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum028 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146406) =
      [(76443, 2), (76444, 2), (76445, 2)])

/-- Fully split scalar CSR row 146407, above 972407. -/
theorem row_146407 : ordinaryPi (FullData.A.row (146407 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972407) := ⟨Elkies28.K28Z029.datum034.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146407 : Fin 149155) 972407
    Elkies28.K28Z029.datum034.translatedRoot Elkies28.K28Z029.datum035.translatedRoot Elkies28.K28Z029.datum036.translatedRoot
    Elkies28.K28Z029.datum034.exponent Elkies28.K28Z029.datum035.exponent Elkies28.K28Z029.datum036.exponent
    Elkies28.K28Z029.datum034.root Elkies28.K28Z029.datum035.root Elkies28.K28Z029.datum036.root
    76451 76452 76453
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum034 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum034 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum034 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum035 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum035 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum035 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum036 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum036 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum036 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76453, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146407) =
      [(76451, 2), (76452, 2), (76453, 2)])

/-- Fully split scalar CSR row 146408, above 972409. -/
theorem row_146408 : ordinaryPi (FullData.A.row (146408 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972409) := ⟨Elkies28.K28Z029.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146408 : Fin 149155) 972409
    Elkies28.K28Z029.datum037.translatedRoot Elkies28.K28Z029.datum038.translatedRoot Elkies28.K28Z029.datum039.translatedRoot
    Elkies28.K28Z029.datum037.exponent Elkies28.K28Z029.datum038.exponent Elkies28.K28Z029.datum039.exponent
    Elkies28.K28Z029.datum037.root Elkies28.K28Z029.datum038.root Elkies28.K28Z029.datum039.root
    76454 76455 76456
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum037 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum037 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum037 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum038 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum038 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum038 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum039 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum039 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum039 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76456, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146408) =
      [(76454, 2), (76455, 2), (76456, 2)])

/-- Fully split scalar CSR row 146409, above 972577. -/
theorem row_146409 : ordinaryPi (FullData.A.row (146409 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972577) := ⟨Elkies28.K28Z029.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146409 : Fin 149155) 972577
    Elkies28.K28Z029.datum046.translatedRoot Elkies28.K28Z029.datum047.translatedRoot Elkies28.K28Z029.datum048.translatedRoot
    Elkies28.K28Z029.datum046.exponent Elkies28.K28Z029.datum047.exponent Elkies28.K28Z029.datum048.exponent
    Elkies28.K28Z029.datum046.root Elkies28.K28Z029.datum047.root Elkies28.K28Z029.datum048.root
    76463 76464 76465
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum046 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum046 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum046 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum047 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum047 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum047 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum048 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum048 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum048 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76465, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146409) =
      [(76463, 2), (76464, 2), (76465, 2)])

/-- Fully split scalar CSR row 146410, above 972581. -/
theorem row_146410 : ordinaryPi (FullData.A.row (146410 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972581) := ⟨Elkies28.K28Z029.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146410 : Fin 149155) 972581
    Elkies28.K28Z029.datum049.translatedRoot Elkies28.K28Z029.datum050.translatedRoot Elkies28.K28Z029.datum051.translatedRoot
    Elkies28.K28Z029.datum049.exponent Elkies28.K28Z029.datum050.exponent Elkies28.K28Z029.datum051.exponent
    Elkies28.K28Z029.datum049.root Elkies28.K28Z029.datum050.root Elkies28.K28Z029.datum051.root
    76466 76467 76468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum049 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum049 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum049 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum050 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum050 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum050 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum051 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum051 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum051 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146410) =
      [(76466, 2), (76467, 2), (76468, 2)])

/-- Fully split scalar CSR row 146411, above 972623. -/
theorem row_146411 : ordinaryPi (FullData.A.row (146411 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972623) := ⟨Elkies28.K28Z029.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146411 : Fin 149155) 972623
    Elkies28.K28Z029.datum054.translatedRoot Elkies28.K28Z029.datum055.translatedRoot Elkies28.K28Z029.datum056.translatedRoot
    Elkies28.K28Z029.datum054.exponent Elkies28.K28Z029.datum055.exponent Elkies28.K28Z029.datum056.exponent
    Elkies28.K28Z029.datum054.root Elkies28.K28Z029.datum055.root Elkies28.K28Z029.datum056.root
    76471 76472 76473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum054 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum054 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum054 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum055 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum055 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum055 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum056 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum056 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum056 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146411) =
      [(76471, 2), (76472, 2), (76473, 2)])

/-- Fully split scalar CSR row 146412, above 972649. -/
theorem row_146412 : ordinaryPi (FullData.A.row (146412 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972649) := ⟨Elkies28.K28Z029.datum058.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146412 : Fin 149155) 972649
    Elkies28.K28Z029.datum058.translatedRoot Elkies28.K28Z029.datum059.translatedRoot Elkies28.K28Z029.datum060.translatedRoot
    Elkies28.K28Z029.datum058.exponent Elkies28.K28Z029.datum059.exponent Elkies28.K28Z029.datum060.exponent
    Elkies28.K28Z029.datum058.root Elkies28.K28Z029.datum059.root Elkies28.K28Z029.datum060.root
    76475 76476 76477
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum058 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum058 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum058 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum059 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum059 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum059 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76476, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum060 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum060 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum060 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76477, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146412) =
      [(76475, 2), (76476, 2), (76477, 2)])

/-- Fully split scalar CSR row 146413, above 972827. -/
theorem row_146413 : ordinaryPi (FullData.A.row (146413 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972827) := ⟨Elkies28.K28Z029.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146413 : Fin 149155) 972827
    Elkies28.K28Z029.datum067.translatedRoot Elkies28.K28Z029.datum068.translatedRoot Elkies28.K28Z029.datum069.translatedRoot
    Elkies28.K28Z029.datum067.exponent Elkies28.K28Z029.datum068.exponent Elkies28.K28Z029.datum069.exponent
    Elkies28.K28Z029.datum067.root Elkies28.K28Z029.datum068.root Elkies28.K28Z029.datum069.root
    76484 76485 76486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum067 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum067 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum067 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum068 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum068 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum068 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum069 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum069 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum069 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146413) =
      [(76484, 2), (76485, 2), (76486, 2)])

/-- Fully split scalar CSR row 146414, above 972899. -/
theorem row_146414 : ordinaryPi (FullData.A.row (146414 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972899) := ⟨Elkies28.K28Z029.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146414 : Fin 149155) 972899
    Elkies28.K28Z029.datum071.translatedRoot Elkies28.K28Z029.datum072.translatedRoot Elkies28.K28Z029.datum073.translatedRoot
    Elkies28.K28Z029.datum071.exponent Elkies28.K28Z029.datum072.exponent Elkies28.K28Z029.datum073.exponent
    Elkies28.K28Z029.datum071.root Elkies28.K28Z029.datum072.root Elkies28.K28Z029.datum073.root
    76488 76489 76490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum071 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum071 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum071 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum072 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum072 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum072 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum073 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum073 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum073 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146414) =
      [(76488, 2), (76489, 2), (76490, 2)])

/-- Fully split scalar CSR row 146415, above 972991. -/
theorem row_146415 : ordinaryPi (FullData.A.row (146415 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 972991) := ⟨Elkies28.K28Z029.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146415 : Fin 149155) 972991
    Elkies28.K28Z029.datum078.translatedRoot Elkies28.K28Z029.datum079.translatedRoot Elkies28.K28Z029.datum080.translatedRoot
    Elkies28.K28Z029.datum078.exponent Elkies28.K28Z029.datum079.exponent Elkies28.K28Z029.datum080.exponent
    Elkies28.K28Z029.datum078.root Elkies28.K28Z029.datum079.root Elkies28.K28Z029.datum080.root
    76495 76496 76497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum078 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum078 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum078 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum079 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum079 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum079 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum080 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum080 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum080 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146415) =
      [(76495, 2), (76496, 2), (76497, 2)])

/-- Fully split scalar CSR row 146416, above 973033. -/
theorem row_146416 : ordinaryPi (FullData.A.row (146416 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973033) := ⟨Elkies28.K28Z029.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146416 : Fin 149155) 973033
    Elkies28.K28Z029.datum082.translatedRoot Elkies28.K28Z029.datum083.translatedRoot Elkies28.K28Z029.datum084.translatedRoot
    Elkies28.K28Z029.datum082.exponent Elkies28.K28Z029.datum083.exponent Elkies28.K28Z029.datum084.exponent
    Elkies28.K28Z029.datum082.root Elkies28.K28Z029.datum083.root Elkies28.K28Z029.datum084.root
    76499 76500 76501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum082 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum082 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum082 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum083 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum083 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum083 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum084 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum084 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum084 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146416) =
      [(76499, 2), (76500, 2), (76501, 2)])

/-- Fully split scalar CSR row 146417, above 973057. -/
theorem row_146417 : ordinaryPi (FullData.A.row (146417 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973057) := ⟨Elkies28.K28Z029.datum085.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146417 : Fin 149155) 973057
    Elkies28.K28Z029.datum085.translatedRoot Elkies28.K28Z029.datum086.translatedRoot Elkies28.K28Z029.datum087.translatedRoot
    Elkies28.K28Z029.datum085.exponent Elkies28.K28Z029.datum086.exponent Elkies28.K28Z029.datum087.exponent
    Elkies28.K28Z029.datum085.root Elkies28.K28Z029.datum086.root Elkies28.K28Z029.datum087.root
    76502 76503 76504
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum085 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum085 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum085 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum086 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum086 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum086 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum087 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum087 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum087 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76504, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146417) =
      [(76502, 2), (76503, 2), (76504, 2)])

/-- Fully split scalar CSR row 146418, above 973067. -/
theorem row_146418 : ordinaryPi (FullData.A.row (146418 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973067) := ⟨Elkies28.K28Z029.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146418 : Fin 149155) 973067
    Elkies28.K28Z029.datum088.translatedRoot Elkies28.K28Z029.datum089.translatedRoot Elkies28.K28Z029.datum090.translatedRoot
    Elkies28.K28Z029.datum088.exponent Elkies28.K28Z029.datum089.exponent Elkies28.K28Z029.datum090.exponent
    Elkies28.K28Z029.datum088.root Elkies28.K28Z029.datum089.root Elkies28.K28Z029.datum090.root
    76505 76506 76507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum088 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum088 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum088 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum089 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum089 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum089 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum090 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum090 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum090 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146418) =
      [(76505, 2), (76506, 2), (76507, 2)])

/-- Fully split scalar CSR row 146419, above 973069. -/
theorem row_146419 : ordinaryPi (FullData.A.row (146419 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973069) := ⟨Elkies28.K28Z029.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146419 : Fin 149155) 973069
    Elkies28.K28Z029.datum091.translatedRoot Elkies28.K28Z029.datum092.translatedRoot Elkies28.K28Z029.datum093.translatedRoot
    Elkies28.K28Z029.datum091.exponent Elkies28.K28Z029.datum092.exponent Elkies28.K28Z029.datum093.exponent
    Elkies28.K28Z029.datum091.root Elkies28.K28Z029.datum092.root Elkies28.K28Z029.datum093.root
    76508 76509 76510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum091 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum091 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum091 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum092 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum092 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum092 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum093 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum093 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum093 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146419) =
      [(76508, 2), (76509, 2), (76510, 2)])

/-- Fully split scalar CSR row 146420, above 973439. -/
theorem row_146420 : ordinaryPi (FullData.A.row (146420 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973439) := ⟨Elkies28.K28Z029.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146420 : Fin 149155) 973439
    Elkies28.K28Z029.datum110.translatedRoot Elkies28.K28Z029.datum111.translatedRoot Elkies28.K28Z029.datum112.translatedRoot
    Elkies28.K28Z029.datum110.exponent Elkies28.K28Z029.datum111.exponent Elkies28.K28Z029.datum112.exponent
    Elkies28.K28Z029.datum110.root Elkies28.K28Z029.datum111.root Elkies28.K28Z029.datum112.root
    76527 76528 76529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum110 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum110 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum110 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum111 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum111 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum111 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum112 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum112 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum112 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146420) =
      [(76527, 2), (76528, 2), (76529, 2)])

/-- Fully split scalar CSR row 146421, above 973459. -/
theorem row_146421 : ordinaryPi (FullData.A.row (146421 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973459) := ⟨Elkies28.K28Z029.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146421 : Fin 149155) 973459
    Elkies28.K28Z029.datum113.translatedRoot Elkies28.K28Z029.datum114.translatedRoot Elkies28.K28Z029.datum115.translatedRoot
    Elkies28.K28Z029.datum113.exponent Elkies28.K28Z029.datum114.exponent Elkies28.K28Z029.datum115.exponent
    Elkies28.K28Z029.datum113.root Elkies28.K28Z029.datum114.root Elkies28.K28Z029.datum115.root
    76530 76531 76532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum113 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum113 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum113 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum114 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum114 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum114 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum115 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum115 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum115 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146421) =
      [(76530, 2), (76531, 2), (76532, 2)])

/-- Fully split scalar CSR row 146422, above 973529. -/
theorem row_146422 : ordinaryPi (FullData.A.row (146422 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973529) := ⟨Elkies28.K28Z029.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146422 : Fin 149155) 973529
    Elkies28.K28Z029.datum118.translatedRoot Elkies28.K28Z029.datum119.translatedRoot Elkies28.K28Z029.datum120.translatedRoot
    Elkies28.K28Z029.datum118.exponent Elkies28.K28Z029.datum119.exponent Elkies28.K28Z029.datum120.exponent
    Elkies28.K28Z029.datum118.root Elkies28.K28Z029.datum119.root Elkies28.K28Z029.datum120.root
    76535 76536 76537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum118 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum118 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum118 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum119 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum119 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum119 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum120 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum120 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum120 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146422) =
      [(76535, 2), (76536, 2), (76537, 2)])

/-- Fully split scalar CSR row 146423, above 973537. -/
theorem row_146423 : ordinaryPi (FullData.A.row (146423 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973537) := ⟨Elkies28.K28Z029.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146423 : Fin 149155) 973537
    Elkies28.K28Z029.datum121.translatedRoot Elkies28.K28Z029.datum122.translatedRoot Elkies28.K28Z029.datum123.translatedRoot
    Elkies28.K28Z029.datum121.exponent Elkies28.K28Z029.datum122.exponent Elkies28.K28Z029.datum123.exponent
    Elkies28.K28Z029.datum121.root Elkies28.K28Z029.datum122.root Elkies28.K28Z029.datum123.root
    76538 76539 76540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum121 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum121 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum121 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum122 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum122 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum122 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum123 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum123 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum123 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146423) =
      [(76538, 2), (76539, 2), (76540, 2)])

/-- Fully split scalar CSR row 146424, above 973657. -/
theorem row_146424 : ordinaryPi (FullData.A.row (146424 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973657) := ⟨Elkies28.K28Z029.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146424 : Fin 149155) 973657
    Elkies28.K28Z029.datum128.translatedRoot Elkies28.K28Z029.datum129.translatedRoot Elkies28.K28Z029.datum130.translatedRoot
    Elkies28.K28Z029.datum128.exponent Elkies28.K28Z029.datum129.exponent Elkies28.K28Z029.datum130.exponent
    Elkies28.K28Z029.datum128.root Elkies28.K28Z029.datum129.root Elkies28.K28Z029.datum130.root
    76545 76546 76547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum128 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum128 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum128 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum129 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum129 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum129 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum130 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum130 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum130 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146424) =
      [(76545, 2), (76546, 2), (76547, 2)])

/-- Fully split scalar CSR row 146425, above 973727. -/
theorem row_146425 : ordinaryPi (FullData.A.row (146425 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973727) := ⟨Elkies28.K28Z029.datum133.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146425 : Fin 149155) 973727
    Elkies28.K28Z029.datum133.translatedRoot Elkies28.K28Z029.datum134.translatedRoot Elkies28.K28Z029.datum135.translatedRoot
    Elkies28.K28Z029.datum133.exponent Elkies28.K28Z029.datum134.exponent Elkies28.K28Z029.datum135.exponent
    Elkies28.K28Z029.datum133.root Elkies28.K28Z029.datum134.root Elkies28.K28Z029.datum135.root
    76550 76551 76552
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum133 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum133 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum133 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum134 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum134 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum134 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum135 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum135 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum135 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76552, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146425) =
      [(76550, 2), (76551, 2), (76552, 2)])

/-- Fully split scalar CSR row 146426, above 973757. -/
theorem row_146426 : ordinaryPi (FullData.A.row (146426 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973757) := ⟨Elkies28.K28Z029.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146426 : Fin 149155) 973757
    Elkies28.K28Z029.datum136.translatedRoot Elkies28.K28Z029.datum137.translatedRoot Elkies28.K28Z029.datum138.translatedRoot
    Elkies28.K28Z029.datum136.exponent Elkies28.K28Z029.datum137.exponent Elkies28.K28Z029.datum138.exponent
    Elkies28.K28Z029.datum136.root Elkies28.K28Z029.datum137.root Elkies28.K28Z029.datum138.root
    76553 76554 76555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum136 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum136 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum136 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum137 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum137 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum137 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum138 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum138 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum138 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146426) =
      [(76553, 2), (76554, 2), (76555, 2)])

/-- Fully split scalar CSR row 146427, above 973837. -/
theorem row_146427 : ordinaryPi (FullData.A.row (146427 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973837) := ⟨Elkies28.K28Z029.datum142.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146427 : Fin 149155) 973837
    Elkies28.K28Z029.datum142.translatedRoot Elkies28.K28Z029.datum143.translatedRoot Elkies28.K28Z029.datum144.translatedRoot
    Elkies28.K28Z029.datum142.exponent Elkies28.K28Z029.datum143.exponent Elkies28.K28Z029.datum144.exponent
    Elkies28.K28Z029.datum142.root Elkies28.K28Z029.datum143.root Elkies28.K28Z029.datum144.root
    76559 76560 76561
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum142 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum142 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum142 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum143 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum143 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum143 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76560, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum144 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum144 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum144 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76561, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146427) =
      [(76559, 2), (76560, 2), (76561, 2)])

/-- Fully split scalar CSR row 146428, above 973853. -/
theorem row_146428 : ordinaryPi (FullData.A.row (146428 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 973853) := ⟨Elkies28.K28Z029.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146428 : Fin 149155) 973853
    Elkies28.K28Z029.datum145.translatedRoot Elkies28.K28Z029.datum146.translatedRoot Elkies28.K28Z029.datum147.translatedRoot
    Elkies28.K28Z029.datum145.exponent Elkies28.K28Z029.datum146.exponent Elkies28.K28Z029.datum147.exponent
    Elkies28.K28Z029.datum145.root Elkies28.K28Z029.datum146.root Elkies28.K28Z029.datum147.root
    76562 76563 76564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum145 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum145 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum145 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum146 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum146 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum146 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum147 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum147 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum147 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146428) =
      [(76562, 2), (76563, 2), (76564, 2)])

/-- Fully split scalar CSR row 146429, above 974009. -/
theorem row_146429 : ordinaryPi (FullData.A.row (146429 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974009) := ⟨Elkies28.K28Z029.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146429 : Fin 149155) 974009
    Elkies28.K28Z029.datum151.translatedRoot Elkies28.K28Z029.datum152.translatedRoot Elkies28.K28Z029.datum153.translatedRoot
    Elkies28.K28Z029.datum151.exponent Elkies28.K28Z029.datum152.exponent Elkies28.K28Z029.datum153.exponent
    Elkies28.K28Z029.datum151.root Elkies28.K28Z029.datum152.root Elkies28.K28Z029.datum153.root
    76568 76569 76570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum151 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum151 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum151 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum152 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum152 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum152 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum153 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum153 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum153 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146429) =
      [(76568, 2), (76569, 2), (76570, 2)])

/-- Fully split scalar CSR row 146430, above 974033. -/
theorem row_146430 : ordinaryPi (FullData.A.row (146430 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974033) := ⟨Elkies28.K28Z029.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146430 : Fin 149155) 974033
    Elkies28.K28Z029.datum154.translatedRoot Elkies28.K28Z029.datum155.translatedRoot Elkies28.K28Z029.datum156.translatedRoot
    Elkies28.K28Z029.datum154.exponent Elkies28.K28Z029.datum155.exponent Elkies28.K28Z029.datum156.exponent
    Elkies28.K28Z029.datum154.root Elkies28.K28Z029.datum155.root Elkies28.K28Z029.datum156.root
    76571 76572 76573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum154 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum154 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum154 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum155 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum155 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum155 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum156 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum156 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum156 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146430) =
      [(76571, 2), (76572, 2), (76573, 2)])

/-- Fully split scalar CSR row 146431, above 974041. -/
theorem row_146431 : ordinaryPi (FullData.A.row (146431 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974041) := ⟨Elkies28.K28Z029.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146431 : Fin 149155) 974041
    Elkies28.K28Z029.datum157.translatedRoot Elkies28.K28Z029.datum158.translatedRoot Elkies28.K28Z029.datum159.translatedRoot
    Elkies28.K28Z029.datum157.exponent Elkies28.K28Z029.datum158.exponent Elkies28.K28Z029.datum159.exponent
    Elkies28.K28Z029.datum157.root Elkies28.K28Z029.datum158.root Elkies28.K28Z029.datum159.root
    76574 76575 76576
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum157 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum157 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum157 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76574, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum158 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum158 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum158 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum159 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum159 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum159 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76576, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146431) =
      [(76574, 2), (76575, 2), (76576, 2)])

/-- Fully split scalar CSR row 146432, above 974273. -/
theorem row_146432 : ordinaryPi (FullData.A.row (146432 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974273) := ⟨Elkies28.K28Z029.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146432 : Fin 149155) 974273
    Elkies28.K28Z029.datum172.translatedRoot Elkies28.K28Z029.datum173.translatedRoot Elkies28.K28Z029.datum174.translatedRoot
    Elkies28.K28Z029.datum172.exponent Elkies28.K28Z029.datum173.exponent Elkies28.K28Z029.datum174.exponent
    Elkies28.K28Z029.datum172.root Elkies28.K28Z029.datum173.root Elkies28.K28Z029.datum174.root
    76589 76590 76591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum172 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum172 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum172 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum173 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum173 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum173 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum174 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum174 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum174 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146432) =
      [(76589, 2), (76590, 2), (76591, 2)])

/-- Fully split scalar CSR row 146433, above 974329. -/
theorem row_146433 : ordinaryPi (FullData.A.row (146433 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974329) := ⟨Elkies28.K28Z029.datum177.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146433 : Fin 149155) 974329
    Elkies28.K28Z029.datum177.translatedRoot Elkies28.K28Z029.datum178.translatedRoot Elkies28.K28Z029.datum179.translatedRoot
    Elkies28.K28Z029.datum177.exponent Elkies28.K28Z029.datum178.exponent Elkies28.K28Z029.datum179.exponent
    Elkies28.K28Z029.datum177.root Elkies28.K28Z029.datum178.root Elkies28.K28Z029.datum179.root
    76594 76595 76596
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum177 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum177 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum177 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum178 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum178 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum178 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum179 ∈ Elkies28.K28C382.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum179 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum179 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76596, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146433) =
      [(76594, 2), (76595, 2), (76596, 2)])

/-- Fully split scalar CSR row 146434, above 974531. -/
theorem row_146434 : ordinaryPi (FullData.A.row (146434 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974531) := ⟨Elkies28.K28Z029.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146434 : Fin 149155) 974531
    Elkies28.K28Z029.datum187.translatedRoot Elkies28.K28Z029.datum188.translatedRoot Elkies28.K28Z029.datum189.translatedRoot
    Elkies28.K28Z029.datum187.exponent Elkies28.K28Z029.datum188.exponent Elkies28.K28Z029.datum189.exponent
    Elkies28.K28Z029.datum187.root Elkies28.K28Z029.datum188.root Elkies28.K28Z029.datum189.root
    76604 76605 76606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum187 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum187 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum187 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum188 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum188 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum188 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum189 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum189 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum189 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146434) =
      [(76604, 2), (76605, 2), (76606, 2)])

/-- Fully split scalar CSR row 146435, above 974539. -/
theorem row_146435 : ordinaryPi (FullData.A.row (146435 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974539) := ⟨Elkies28.K28Z029.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146435 : Fin 149155) 974539
    Elkies28.K28Z029.datum191.translatedRoot Elkies28.K28Z029.datum192.translatedRoot Elkies28.K28Z029.datum193.translatedRoot
    Elkies28.K28Z029.datum191.exponent Elkies28.K28Z029.datum192.exponent Elkies28.K28Z029.datum193.exponent
    Elkies28.K28Z029.datum191.root Elkies28.K28Z029.datum192.root Elkies28.K28Z029.datum193.root
    76608 76609 76610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum191 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum191 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum191 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum192 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum192 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum192 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum193 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum193 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum193 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146435) =
      [(76608, 2), (76609, 2), (76610, 2)])

/-- Fully split scalar CSR row 146436, above 974707. -/
theorem row_146436 : ordinaryPi (FullData.A.row (146436 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974707) := ⟨Elkies28.K28Z029.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146436 : Fin 149155) 974707
    Elkies28.K28Z029.datum201.translatedRoot Elkies28.K28Z029.datum202.translatedRoot Elkies28.K28Z029.datum203.translatedRoot
    Elkies28.K28Z029.datum201.exponent Elkies28.K28Z029.datum202.exponent Elkies28.K28Z029.datum203.exponent
    Elkies28.K28Z029.datum201.root Elkies28.K28Z029.datum202.root Elkies28.K28Z029.datum203.root
    76618 76619 76620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum201 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum201 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum201 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum202 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum202 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum202 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum203 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum203 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum203 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146436) =
      [(76618, 2), (76619, 2), (76620, 2)])

/-- Fully split scalar CSR row 146437, above 974749. -/
theorem row_146437 : ordinaryPi (FullData.A.row (146437 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974749) := ⟨Elkies28.K28Z029.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146437 : Fin 149155) 974749
    Elkies28.K28Z029.datum206.translatedRoot Elkies28.K28Z029.datum207.translatedRoot Elkies28.K28Z029.datum208.translatedRoot
    Elkies28.K28Z029.datum206.exponent Elkies28.K28Z029.datum207.exponent Elkies28.K28Z029.datum208.exponent
    Elkies28.K28Z029.datum206.root Elkies28.K28Z029.datum207.root Elkies28.K28Z029.datum208.root
    76623 76624 76625
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum206 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum206 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum206 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum207 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum207 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum207 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum208 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum208 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum208 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76625, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146437) =
      [(76623, 2), (76624, 2), (76625, 2)])

/-- Fully split scalar CSR row 146438, above 974923. -/
theorem row_146438 : ordinaryPi (FullData.A.row (146438 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974923) := ⟨Elkies28.K28Z029.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146438 : Fin 149155) 974923
    Elkies28.K28Z029.datum213.translatedRoot Elkies28.K28Z029.datum214.translatedRoot Elkies28.K28Z029.datum215.translatedRoot
    Elkies28.K28Z029.datum213.exponent Elkies28.K28Z029.datum214.exponent Elkies28.K28Z029.datum215.exponent
    Elkies28.K28Z029.datum213.root Elkies28.K28Z029.datum214.root Elkies28.K28Z029.datum215.root
    76630 76631 76632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum213 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum213 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum213 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum214 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum214 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum214 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum215 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum215 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum215 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146438) =
      [(76630, 2), (76631, 2), (76632, 2)])

/-- Fully split scalar CSR row 146439, above 974977. -/
theorem row_146439 : ordinaryPi (FullData.A.row (146439 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974977) := ⟨Elkies28.K28Z029.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146439 : Fin 149155) 974977
    Elkies28.K28Z029.datum218.translatedRoot Elkies28.K28Z029.datum219.translatedRoot Elkies28.K28Z029.datum220.translatedRoot
    Elkies28.K28Z029.datum218.exponent Elkies28.K28Z029.datum219.exponent Elkies28.K28Z029.datum220.exponent
    Elkies28.K28Z029.datum218.root Elkies28.K28Z029.datum219.root Elkies28.K28Z029.datum220.root
    76635 76636 76637
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum218 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum218 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum218 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum219 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum219 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum219 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum220 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum220 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum220 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76637, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146439) =
      [(76635, 2), (76636, 2), (76637, 2)])

/-- Fully split scalar CSR row 146440, above 974999. -/
theorem row_146440 : ordinaryPi (FullData.A.row (146440 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 974999) := ⟨Elkies28.K28Z029.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146440 : Fin 149155) 974999
    Elkies28.K28Z029.datum222.translatedRoot Elkies28.K28Z029.datum223.translatedRoot Elkies28.K28Z029.datum224.translatedRoot
    Elkies28.K28Z029.datum222.exponent Elkies28.K28Z029.datum223.exponent Elkies28.K28Z029.datum224.exponent
    Elkies28.K28Z029.datum222.root Elkies28.K28Z029.datum223.root Elkies28.K28Z029.datum224.root
    76639 76640 76641
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum222 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum222 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum222 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum223 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum223 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum223 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum224 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum224 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum224 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76641, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146440) =
      [(76639, 2), (76640, 2), (76641, 2)])

/-- Fully split scalar CSR row 146441, above 975151. -/
theorem row_146441 : ordinaryPi (FullData.A.row (146441 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975151) := ⟨Elkies28.K28Z029.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146441 : Fin 149155) 975151
    Elkies28.K28Z029.datum229.translatedRoot Elkies28.K28Z029.datum230.translatedRoot Elkies28.K28Z029.datum231.translatedRoot
    Elkies28.K28Z029.datum229.exponent Elkies28.K28Z029.datum230.exponent Elkies28.K28Z029.datum231.exponent
    Elkies28.K28Z029.datum229.root Elkies28.K28Z029.datum230.root Elkies28.K28Z029.datum231.root
    76646 76647 76648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum229 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum229 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum229 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum230 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum230 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum230 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum231 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum231 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum231 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146441) =
      [(76646, 2), (76647, 2), (76648, 2)])

/-- Fully split scalar CSR row 146442, above 975199. -/
theorem row_146442 : ordinaryPi (FullData.A.row (146442 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975199) := ⟨Elkies28.K28Z029.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146442 : Fin 149155) 975199
    Elkies28.K28Z029.datum235.translatedRoot Elkies28.K28Z029.datum236.translatedRoot Elkies28.K28Z029.datum237.translatedRoot
    Elkies28.K28Z029.datum235.exponent Elkies28.K28Z029.datum236.exponent Elkies28.K28Z029.datum237.exponent
    Elkies28.K28Z029.datum235.root Elkies28.K28Z029.datum236.root Elkies28.K28Z029.datum237.root
    76652 76653 76654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum235 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum235 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum235 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum236 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum236 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum236 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum237 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum237 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum237 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146442) =
      [(76652, 2), (76653, 2), (76654, 2)])

/-- Fully split scalar CSR row 146443, above 975287. -/
theorem row_146443 : ordinaryPi (FullData.A.row (146443 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975287) := ⟨Elkies28.K28Z029.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146443 : Fin 149155) 975287
    Elkies28.K28Z029.datum244.translatedRoot Elkies28.K28Z029.datum245.translatedRoot Elkies28.K28Z029.datum246.translatedRoot
    Elkies28.K28Z029.datum244.exponent Elkies28.K28Z029.datum245.exponent Elkies28.K28Z029.datum246.exponent
    Elkies28.K28Z029.datum244.root Elkies28.K28Z029.datum245.root Elkies28.K28Z029.datum246.root
    76661 76662 76663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum244 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum244 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum244 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum245 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum245 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum245 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum246 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum246 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum246 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146443) =
      [(76661, 2), (76662, 2), (76663, 2)])

/-- Fully split scalar CSR row 146444, above 975493. -/
theorem row_146444 : ordinaryPi (FullData.A.row (146444 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975493) := ⟨Elkies28.K28Z029.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146444 : Fin 149155) 975493
    Elkies28.K28Z029.datum254.translatedRoot Elkies28.K28Z029.datum255.translatedRoot Elkies28.K28Z029.datum256.translatedRoot
    Elkies28.K28Z029.datum254.exponent Elkies28.K28Z029.datum255.exponent Elkies28.K28Z029.datum256.exponent
    Elkies28.K28Z029.datum254.root Elkies28.K28Z029.datum255.root Elkies28.K28Z029.datum256.root
    76671 76672 76673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum254 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum254 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum254 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum255 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum255 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum255 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum256 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum256 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum256 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146444) =
      [(76671, 2), (76672, 2), (76673, 2)])

/-- Fully split scalar CSR row 146445, above 975581. -/
theorem row_146445 : ordinaryPi (FullData.A.row (146445 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 975581) := ⟨Elkies28.K28Z029.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (146445 : Fin 149155) 975581
    Elkies28.K28Z029.datum260.translatedRoot Elkies28.K28Z029.datum261.translatedRoot Elkies28.K28Z029.datum262.translatedRoot
    Elkies28.K28Z029.datum260.exponent Elkies28.K28Z029.datum261.exponent Elkies28.K28Z029.datum262.exponent
    Elkies28.K28Z029.datum260.root Elkies28.K28Z029.datum261.root Elkies28.K28Z029.datum262.root
    76677 76678 76679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum260 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum260 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum260 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum261 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum261 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum261 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum262 ∈ Elkies28.K28C383.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum262 ∈ Elkies28.K28T00N047.rawData := by
        rw [Elkies28.K28T00N047.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum262 ∈ Elkies28.K28T01N005.rawData := by
        rw [Elkies28.K28T01N005.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hn)
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z029.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hm)))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨76679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 146445) =
      [(76677, 2), (76678, 2), (76679, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
