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
/-- Fully split scalar CSR row 143646, above 751277. -/
theorem row_143646 : ordinaryPi (FullData.A.row (143646 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751277) := ⟨Elkies28.K28Z012.datum671.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143646 : Fin 149155) 751277
    Elkies28.K28Z012.datum671.translatedRoot Elkies28.K28Z012.datum672.translatedRoot Elkies28.K28Z012.datum673.translatedRoot
    Elkies28.K28Z012.datum671.exponent Elkies28.K28Z012.datum672.exponent Elkies28.K28Z012.datum673.exponent
    Elkies28.K28Z012.datum671.root Elkies28.K28Z012.datum672.root Elkies28.K28Z012.datum673.root
    60088 60089 60090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum671 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum671 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum671 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum672 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum672 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum672 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum673 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum673 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum673 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143646) =
      [(60088, 2), (60089, 2), (60090, 2)])

/-- Fully split scalar CSR row 143647, above 751321. -/
theorem row_143647 : ordinaryPi (FullData.A.row (143647 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751321) := ⟨Elkies28.K28Z012.datum678.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143647 : Fin 149155) 751321
    Elkies28.K28Z012.datum678.translatedRoot Elkies28.K28Z012.datum679.translatedRoot Elkies28.K28Z012.datum680.translatedRoot
    Elkies28.K28Z012.datum678.exponent Elkies28.K28Z012.datum679.exponent Elkies28.K28Z012.datum680.exponent
    Elkies28.K28Z012.datum678.root Elkies28.K28Z012.datum679.root Elkies28.K28Z012.datum680.root
    60095 60096 60097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum678 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum678 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum678 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum679 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum679 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum679 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum680 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum680 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum680 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143647) =
      [(60095, 2), (60096, 2), (60097, 2)])

/-- Fully split scalar CSR row 143648, above 751351. -/
theorem row_143648 : ordinaryPi (FullData.A.row (143648 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751351) := ⟨Elkies28.K28Z012.datum683.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143648 : Fin 149155) 751351
    Elkies28.K28Z012.datum683.translatedRoot Elkies28.K28Z012.datum684.translatedRoot Elkies28.K28Z012.datum685.translatedRoot
    Elkies28.K28Z012.datum683.exponent Elkies28.K28Z012.datum684.exponent Elkies28.K28Z012.datum685.exponent
    Elkies28.K28Z012.datum683.root Elkies28.K28Z012.datum684.root Elkies28.K28Z012.datum685.root
    60100 60101 60102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum683 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum683 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum683 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum684 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum684 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum684 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum685 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum685 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum685 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143648) =
      [(60100, 2), (60101, 2), (60102, 2)])

/-- Fully split scalar CSR row 143649, above 751357. -/
theorem row_143649 : ordinaryPi (FullData.A.row (143649 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751357) := ⟨Elkies28.K28Z012.datum686.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143649 : Fin 149155) 751357
    Elkies28.K28Z012.datum686.translatedRoot Elkies28.K28Z012.datum687.translatedRoot Elkies28.K28Z012.datum688.translatedRoot
    Elkies28.K28Z012.datum686.exponent Elkies28.K28Z012.datum687.exponent Elkies28.K28Z012.datum688.exponent
    Elkies28.K28Z012.datum686.root Elkies28.K28Z012.datum687.root Elkies28.K28Z012.datum688.root
    60103 60104 60105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum686 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum686 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum686 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum687 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum687 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum687 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum688 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum688 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum688 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143649) =
      [(60103, 2), (60104, 2), (60105, 2)])

/-- Fully split scalar CSR row 143650, above 751379. -/
theorem row_143650 : ordinaryPi (FullData.A.row (143650 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751379) := ⟨Elkies28.K28Z012.datum689.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143650 : Fin 149155) 751379
    Elkies28.K28Z012.datum689.translatedRoot Elkies28.K28Z012.datum690.translatedRoot Elkies28.K28Z012.datum691.translatedRoot
    Elkies28.K28Z012.datum689.exponent Elkies28.K28Z012.datum690.exponent Elkies28.K28Z012.datum691.exponent
    Elkies28.K28Z012.datum689.root Elkies28.K28Z012.datum690.root Elkies28.K28Z012.datum691.root
    60106 60107 60108
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum689 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum689 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum689 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum689 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum689 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum690 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum690 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum690 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum690 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum690 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum691 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum691 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum691 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60108, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143650) =
      [(60106, 2), (60107, 2), (60108, 2)])

/-- Fully split scalar CSR row 143651, above 751411. -/
theorem row_143651 : ordinaryPi (FullData.A.row (143651 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751411) := ⟨Elkies28.K28Z012.datum692.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143651 : Fin 149155) 751411
    Elkies28.K28Z012.datum692.translatedRoot Elkies28.K28Z012.datum693.translatedRoot Elkies28.K28Z012.datum694.translatedRoot
    Elkies28.K28Z012.datum692.exponent Elkies28.K28Z012.datum693.exponent Elkies28.K28Z012.datum694.exponent
    Elkies28.K28Z012.datum692.root Elkies28.K28Z012.datum693.root Elkies28.K28Z012.datum694.root
    60109 60110 60111
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum692 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum692 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum692 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum693 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum693 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum693 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum694 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum694 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum694 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum694 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum694 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60111, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143651) =
      [(60109, 2), (60110, 2), (60111, 2)])

/-- Fully split scalar CSR row 143652, above 751579. -/
theorem row_143652 : ordinaryPi (FullData.A.row (143652 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751579) := ⟨Elkies28.K28Z012.datum701.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143652 : Fin 149155) 751579
    Elkies28.K28Z012.datum701.translatedRoot Elkies28.K28Z012.datum702.translatedRoot Elkies28.K28Z012.datum703.translatedRoot
    Elkies28.K28Z012.datum701.exponent Elkies28.K28Z012.datum702.exponent Elkies28.K28Z012.datum703.exponent
    Elkies28.K28Z012.datum701.root Elkies28.K28Z012.datum702.root Elkies28.K28Z012.datum703.root
    60118 60119 60120
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum701 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum701 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum701 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60118, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum702 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum702 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum702 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum702 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum702 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60119, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum703 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum703 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum703 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum703 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum703 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60120, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143652) =
      [(60118, 2), (60119, 2), (60120, 2)])

/-- Fully split scalar CSR row 143653, above 751739. -/
theorem row_143653 : ordinaryPi (FullData.A.row (143653 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751739) := ⟨Elkies28.K28Z012.datum713.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143653 : Fin 149155) 751739
    Elkies28.K28Z012.datum713.translatedRoot Elkies28.K28Z012.datum714.translatedRoot Elkies28.K28Z012.datum715.translatedRoot
    Elkies28.K28Z012.datum713.exponent Elkies28.K28Z012.datum714.exponent Elkies28.K28Z012.datum715.exponent
    Elkies28.K28Z012.datum713.root Elkies28.K28Z012.datum714.root Elkies28.K28Z012.datum715.root
    60130 60131 60132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum713 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum713 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum713 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum714 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum714 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum714 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum715 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum715 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum715 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143653) =
      [(60130, 2), (60131, 2), (60132, 2)])

/-- Fully split scalar CSR row 143654, above 751747. -/
theorem row_143654 : ordinaryPi (FullData.A.row (143654 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751747) := ⟨Elkies28.K28Z012.datum716.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143654 : Fin 149155) 751747
    Elkies28.K28Z012.datum716.translatedRoot Elkies28.K28Z012.datum717.translatedRoot Elkies28.K28Z012.datum718.translatedRoot
    Elkies28.K28Z012.datum716.exponent Elkies28.K28Z012.datum717.exponent Elkies28.K28Z012.datum718.exponent
    Elkies28.K28Z012.datum716.root Elkies28.K28Z012.datum717.root Elkies28.K28Z012.datum718.root
    60133 60134 60135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum716 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum716 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum716 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum717 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum717 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum717 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum717 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum717 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum718 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum718 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum718 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143654) =
      [(60133, 2), (60134, 2), (60135, 2)])

/-- Fully split scalar CSR row 143655, above 751879. -/
theorem row_143655 : ordinaryPi (FullData.A.row (143655 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751879) := ⟨Elkies28.K28Z012.datum725.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143655 : Fin 149155) 751879
    Elkies28.K28Z012.datum725.translatedRoot Elkies28.K28Z012.datum726.translatedRoot Elkies28.K28Z012.datum727.translatedRoot
    Elkies28.K28Z012.datum725.exponent Elkies28.K28Z012.datum726.exponent Elkies28.K28Z012.datum727.exponent
    Elkies28.K28Z012.datum725.root Elkies28.K28Z012.datum726.root Elkies28.K28Z012.datum727.root
    60142 60143 60144
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum725 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum725 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum725 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum725 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum725 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60142, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum726 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum726 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum726 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum727 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum727 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum727 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60144, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143655) =
      [(60142, 2), (60143, 2), (60144, 2)])

/-- Fully split scalar CSR row 143656, above 751987. -/
theorem row_143656 : ordinaryPi (FullData.A.row (143656 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 751987) := ⟨Elkies28.K28Z012.datum733.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143656 : Fin 149155) 751987
    Elkies28.K28Z012.datum733.translatedRoot Elkies28.K28Z012.datum734.translatedRoot Elkies28.K28Z012.datum735.translatedRoot
    Elkies28.K28Z012.datum733.exponent Elkies28.K28Z012.datum734.exponent Elkies28.K28Z012.datum735.exponent
    Elkies28.K28Z012.datum733.root Elkies28.K28Z012.datum734.root Elkies28.K28Z012.datum735.root
    60150 60151 60152
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum733 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum733 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum733 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum733 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum733 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum734 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum734 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum734 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum735 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum735 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum735 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60152, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143656) =
      [(60150, 2), (60151, 2), (60152, 2)])

/-- Fully split scalar CSR row 143657, above 752203. -/
theorem row_143657 : ordinaryPi (FullData.A.row (143657 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 752203) := ⟨Elkies28.K28Z012.datum746.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143657 : Fin 149155) 752203
    Elkies28.K28Z012.datum746.translatedRoot Elkies28.K28Z012.datum747.translatedRoot Elkies28.K28Z012.datum748.translatedRoot
    Elkies28.K28Z012.datum746.exponent Elkies28.K28Z012.datum747.exponent Elkies28.K28Z012.datum748.exponent
    Elkies28.K28Z012.datum746.root Elkies28.K28Z012.datum747.root Elkies28.K28Z012.datum748.root
    60163 60164 60165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum746 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum746 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum746 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum747 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum747 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum747 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum747 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum747 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum748 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum748 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum748 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143657) =
      [(60163, 2), (60164, 2), (60165, 2)])

/-- Fully split scalar CSR row 143658, above 752459. -/
theorem row_143658 : ordinaryPi (FullData.A.row (143658 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 752459) := ⟨Elkies28.K28Z012.datum756.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143658 : Fin 149155) 752459
    Elkies28.K28Z012.datum756.translatedRoot Elkies28.K28Z012.datum757.translatedRoot Elkies28.K28Z012.datum758.translatedRoot
    Elkies28.K28Z012.datum756.exponent Elkies28.K28Z012.datum757.exponent Elkies28.K28Z012.datum758.exponent
    Elkies28.K28Z012.datum756.root Elkies28.K28Z012.datum757.root Elkies28.K28Z012.datum758.root
    60173 60174 60175
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum756 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum756 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum756 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum756 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum756 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum757 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum757 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum757 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum757 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum757 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum758 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum758 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum758 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum758 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum758 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60175, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143658) =
      [(60173, 2), (60174, 2), (60175, 2)])

/-- Fully split scalar CSR row 143659, above 752639. -/
theorem row_143659 : ordinaryPi (FullData.A.row (143659 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 752639) := ⟨Elkies28.K28Z012.datum767.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143659 : Fin 149155) 752639
    Elkies28.K28Z012.datum767.translatedRoot Elkies28.K28Z012.datum768.translatedRoot Elkies28.K28Z012.datum769.translatedRoot
    Elkies28.K28Z012.datum767.exponent Elkies28.K28Z012.datum768.exponent Elkies28.K28Z012.datum769.exponent
    Elkies28.K28Z012.datum767.root Elkies28.K28Z012.datum768.root Elkies28.K28Z012.datum769.root
    60184 60185 60186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum767 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum767 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum767 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum767 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum767 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum768 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum768 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum768 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum768 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum768 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum769 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum769 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum769 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum769 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum769 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143659) =
      [(60184, 2), (60185, 2), (60186, 2)])

/-- Fully split scalar CSR row 143660, above 752651. -/
theorem row_143660 : ordinaryPi (FullData.A.row (143660 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 752651) := ⟨Elkies28.K28Z012.datum770.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143660 : Fin 149155) 752651
    Elkies28.K28Z012.datum770.translatedRoot Elkies28.K28Z012.datum771.translatedRoot Elkies28.K28Z012.datum772.translatedRoot
    Elkies28.K28Z012.datum770.exponent Elkies28.K28Z012.datum771.exponent Elkies28.K28Z012.datum772.exponent
    Elkies28.K28Z012.datum770.root Elkies28.K28Z012.datum771.root Elkies28.K28Z012.datum772.root
    60187 60188 60189
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum770 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum770 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum770 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum770 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum770 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60187, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum771 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum771 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum771 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum772 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum772 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum772 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60189, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143660) =
      [(60187, 2), (60188, 2), (60189, 2)])

/-- Fully split scalar CSR row 143661, above 752701. -/
theorem row_143661 : ordinaryPi (FullData.A.row (143661 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 752701) := ⟨Elkies28.K28Z012.datum775.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143661 : Fin 149155) 752701
    Elkies28.K28Z012.datum775.translatedRoot Elkies28.K28Z012.datum776.translatedRoot Elkies28.K28Z012.datum777.translatedRoot
    Elkies28.K28Z012.datum775.exponent Elkies28.K28Z012.datum776.exponent Elkies28.K28Z012.datum777.exponent
    Elkies28.K28Z012.datum775.root Elkies28.K28Z012.datum776.root Elkies28.K28Z012.datum777.root
    60192 60193 60194
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum775 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum775 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum775 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum775 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum775 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60192, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum776 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum776 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum776 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum776 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum776 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60193, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum777 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum777 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum777 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum777 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum777 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60194, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143661) =
      [(60192, 2), (60193, 2), (60194, 2)])

/-- Fully split scalar CSR row 143662, above 752707. -/
theorem row_143662 : ordinaryPi (FullData.A.row (143662 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 752707) := ⟨Elkies28.K28Z012.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143662 : Fin 149155) 752707
    Elkies28.K28Z012.datum778.translatedRoot Elkies28.K28Z012.datum779.translatedRoot Elkies28.K28Z012.datum780.translatedRoot
    Elkies28.K28Z012.datum778.exponent Elkies28.K28Z012.datum779.exponent Elkies28.K28Z012.datum780.exponent
    Elkies28.K28Z012.datum778.root Elkies28.K28Z012.datum779.root Elkies28.K28Z012.datum780.root
    60195 60196 60197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum778 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum778 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum778 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum779 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum779 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum779 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum780 ∈ Elkies28.K28C300.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum780 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum780 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143662) =
      [(60195, 2), (60196, 2), (60197, 2)])

/-- Fully split scalar CSR row 143663, above 752809. -/
theorem row_143663 : ordinaryPi (FullData.A.row (143663 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 752809) := ⟨Elkies28.K28Z012.datum784.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143663 : Fin 149155) 752809
    Elkies28.K28Z012.datum784.translatedRoot Elkies28.K28Z012.datum785.translatedRoot Elkies28.K28Z012.datum786.translatedRoot
    Elkies28.K28Z012.datum784.exponent Elkies28.K28Z012.datum785.exponent Elkies28.K28Z012.datum786.exponent
    Elkies28.K28Z012.datum784.root Elkies28.K28Z012.datum785.root Elkies28.K28Z012.datum786.root
    60201 60202 60203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum784 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum784 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum784 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum785 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum785 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum785 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum785 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum785 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum786 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum786 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum786 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum786 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum786 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143663) =
      [(60201, 2), (60202, 2), (60203, 2)])

/-- Fully split scalar CSR row 143664, above 752821. -/
theorem row_143664 : ordinaryPi (FullData.A.row (143664 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 752821) := ⟨Elkies28.K28Z012.datum788.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143664 : Fin 149155) 752821
    Elkies28.K28Z012.datum788.translatedRoot Elkies28.K28Z012.datum789.translatedRoot Elkies28.K28Z012.datum790.translatedRoot
    Elkies28.K28Z012.datum788.exponent Elkies28.K28Z012.datum789.exponent Elkies28.K28Z012.datum790.exponent
    Elkies28.K28Z012.datum788.root Elkies28.K28Z012.datum789.root Elkies28.K28Z012.datum790.root
    60205 60206 60207
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum788 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum788 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum788 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum788 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum788 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum789 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum789 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum789 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum790 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum790 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum790 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60207, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143664) =
      [(60205, 2), (60206, 2), (60207, 2)])

/-- Fully split scalar CSR row 143665, above 752977. -/
theorem row_143665 : ordinaryPi (FullData.A.row (143665 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 752977) := ⟨Elkies28.K28Z012.datum797.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143665 : Fin 149155) 752977
    Elkies28.K28Z012.datum797.translatedRoot Elkies28.K28Z012.datum798.translatedRoot Elkies28.K28Z012.datum799.translatedRoot
    Elkies28.K28Z012.datum797.exponent Elkies28.K28Z012.datum798.exponent Elkies28.K28Z012.datum799.exponent
    Elkies28.K28Z012.datum797.root Elkies28.K28Z012.datum798.root Elkies28.K28Z012.datum799.root
    60214 60215 60216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum797 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum797 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum797 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum797 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum797 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum798 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum798 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum798 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum798 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum798 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum799 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum799 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum799 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143665) =
      [(60214, 2), (60215, 2), (60216, 2)])

/-- Fully split scalar CSR row 143666, above 753161. -/
theorem row_143666 : ordinaryPi (FullData.A.row (143666 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753161) := ⟨Elkies28.K28Z012.datum810.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143666 : Fin 149155) 753161
    Elkies28.K28Z012.datum810.translatedRoot Elkies28.K28Z012.datum811.translatedRoot Elkies28.K28Z012.datum812.translatedRoot
    Elkies28.K28Z012.datum810.exponent Elkies28.K28Z012.datum811.exponent Elkies28.K28Z012.datum812.exponent
    Elkies28.K28Z012.datum810.root Elkies28.K28Z012.datum811.root Elkies28.K28Z012.datum812.root
    60227 60228 60229
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum810 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum810 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum810 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum811 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum811 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum811 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum812 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum812 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum812 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum812 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum812 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60229, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143666) =
      [(60227, 2), (60228, 2), (60229, 2)])

/-- Fully split scalar CSR row 143667, above 753257. -/
theorem row_143667 : ordinaryPi (FullData.A.row (143667 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753257) := ⟨Elkies28.K28Z012.datum815.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143667 : Fin 149155) 753257
    Elkies28.K28Z012.datum815.translatedRoot Elkies28.K28Z012.datum816.translatedRoot Elkies28.K28Z012.datum817.translatedRoot
    Elkies28.K28Z012.datum815.exponent Elkies28.K28Z012.datum816.exponent Elkies28.K28Z012.datum817.exponent
    Elkies28.K28Z012.datum815.root Elkies28.K28Z012.datum816.root Elkies28.K28Z012.datum817.root
    60232 60233 60234
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum815 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum815 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum815 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60232, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum816 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum816 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum816 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum816 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum816 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60233, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum817 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum817 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum817 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60234, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143667) =
      [(60232, 2), (60233, 2), (60234, 2)])

/-- Fully split scalar CSR row 143668, above 753353. -/
theorem row_143668 : ordinaryPi (FullData.A.row (143668 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753353) := ⟨Elkies28.K28Z012.datum820.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143668 : Fin 149155) 753353
    Elkies28.K28Z012.datum820.translatedRoot Elkies28.K28Z012.datum821.translatedRoot Elkies28.K28Z012.datum822.translatedRoot
    Elkies28.K28Z012.datum820.exponent Elkies28.K28Z012.datum821.exponent Elkies28.K28Z012.datum822.exponent
    Elkies28.K28Z012.datum820.root Elkies28.K28Z012.datum821.root Elkies28.K28Z012.datum822.root
    60237 60238 60239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum820 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum820 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum820 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum820 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum820 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum821 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum821 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum821 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum821 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum821 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum822 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum822 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum822 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143668) =
      [(60237, 2), (60238, 2), (60239, 2)])

/-- Fully split scalar CSR row 143669, above 753367. -/
theorem row_143669 : ordinaryPi (FullData.A.row (143669 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753367) := ⟨Elkies28.K28Z012.datum823.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143669 : Fin 149155) 753367
    Elkies28.K28Z012.datum823.translatedRoot Elkies28.K28Z012.datum824.translatedRoot Elkies28.K28Z012.datum825.translatedRoot
    Elkies28.K28Z012.datum823.exponent Elkies28.K28Z012.datum824.exponent Elkies28.K28Z012.datum825.exponent
    Elkies28.K28Z012.datum823.root Elkies28.K28Z012.datum824.root Elkies28.K28Z012.datum825.root
    60240 60241 60242
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum823 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum823 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum823 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum824 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum824 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum824 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum825 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum825 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum825 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum825 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum825 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60242, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143669) =
      [(60240, 2), (60241, 2), (60242, 2)])

/-- Fully split scalar CSR row 143670, above 753437. -/
theorem row_143670 : ordinaryPi (FullData.A.row (143670 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753437) := ⟨Elkies28.K28Z012.datum829.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143670 : Fin 149155) 753437
    Elkies28.K28Z012.datum829.translatedRoot Elkies28.K28Z012.datum830.translatedRoot Elkies28.K28Z012.datum831.translatedRoot
    Elkies28.K28Z012.datum829.exponent Elkies28.K28Z012.datum830.exponent Elkies28.K28Z012.datum831.exponent
    Elkies28.K28Z012.datum829.root Elkies28.K28Z012.datum830.root Elkies28.K28Z012.datum831.root
    60246 60247 60248
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum829 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum829 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum829 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum830 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum830 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum830 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum831 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum831 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum831 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60248, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143670) =
      [(60246, 2), (60247, 2), (60248, 2)])

/-- Fully split scalar CSR row 143671, above 753461. -/
theorem row_143671 : ordinaryPi (FullData.A.row (143671 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753461) := ⟨Elkies28.K28Z012.datum832.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143671 : Fin 149155) 753461
    Elkies28.K28Z012.datum832.translatedRoot Elkies28.K28Z012.datum833.translatedRoot Elkies28.K28Z012.datum834.translatedRoot
    Elkies28.K28Z012.datum832.exponent Elkies28.K28Z012.datum833.exponent Elkies28.K28Z012.datum834.exponent
    Elkies28.K28Z012.datum832.root Elkies28.K28Z012.datum833.root Elkies28.K28Z012.datum834.root
    60249 60250 60251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum832 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum832 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum832 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum833 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum833 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum833 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum834 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum834 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum834 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143671) =
      [(60249, 2), (60250, 2), (60251, 2)])

/-- Fully split scalar CSR row 143672, above 753497. -/
theorem row_143672 : ordinaryPi (FullData.A.row (143672 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753497) := ⟨Elkies28.K28Z012.datum836.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143672 : Fin 149155) 753497
    Elkies28.K28Z012.datum836.translatedRoot Elkies28.K28Z012.datum837.translatedRoot Elkies28.K28Z012.datum838.translatedRoot
    Elkies28.K28Z012.datum836.exponent Elkies28.K28Z012.datum837.exponent Elkies28.K28Z012.datum838.exponent
    Elkies28.K28Z012.datum836.root Elkies28.K28Z012.datum837.root Elkies28.K28Z012.datum838.root
    60253 60254 60255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum836 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum836 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum836 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum836 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum836 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum837 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum837 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum837 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum837 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum837 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum838 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum838 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum838 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum838 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum838 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143672) =
      [(60253, 2), (60254, 2), (60255, 2)])

/-- Fully split scalar CSR row 143673, above 753569. -/
theorem row_143673 : ordinaryPi (FullData.A.row (143673 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753569) := ⟨Elkies28.K28Z012.datum841.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143673 : Fin 149155) 753569
    Elkies28.K28Z012.datum841.translatedRoot Elkies28.K28Z012.datum842.translatedRoot Elkies28.K28Z012.datum843.translatedRoot
    Elkies28.K28Z012.datum841.exponent Elkies28.K28Z012.datum842.exponent Elkies28.K28Z012.datum843.exponent
    Elkies28.K28Z012.datum841.root Elkies28.K28Z012.datum842.root Elkies28.K28Z012.datum843.root
    60258 60259 60260
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum841 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum841 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum841 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum842 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum842 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum842 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum843 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum843 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum843 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum843 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum843 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60260, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143673) =
      [(60258, 2), (60259, 2), (60260, 2)])

/-- Fully split scalar CSR row 143674, above 753617. -/
theorem row_143674 : ordinaryPi (FullData.A.row (143674 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753617) := ⟨Elkies28.K28Z012.datum847.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143674 : Fin 149155) 753617
    Elkies28.K28Z012.datum847.translatedRoot Elkies28.K28Z012.datum848.translatedRoot Elkies28.K28Z012.datum849.translatedRoot
    Elkies28.K28Z012.datum847.exponent Elkies28.K28Z012.datum848.exponent Elkies28.K28Z012.datum849.exponent
    Elkies28.K28Z012.datum847.root Elkies28.K28Z012.datum848.root Elkies28.K28Z012.datum849.root
    60264 60265 60266
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum847 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum847 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum847 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum847 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum847 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum848 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum848 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum848 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum848 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum848 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60265, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum849 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum849 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum849 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum849 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum849 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60266, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143674) =
      [(60264, 2), (60265, 2), (60266, 2)])

/-- Fully split scalar CSR row 143675, above 753689. -/
theorem row_143675 : ordinaryPi (FullData.A.row (143675 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753689) := ⟨Elkies28.K28Z012.datum853.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143675 : Fin 149155) 753689
    Elkies28.K28Z012.datum853.translatedRoot Elkies28.K28Z012.datum854.translatedRoot Elkies28.K28Z012.datum855.translatedRoot
    Elkies28.K28Z012.datum853.exponent Elkies28.K28Z012.datum854.exponent Elkies28.K28Z012.datum855.exponent
    Elkies28.K28Z012.datum853.root Elkies28.K28Z012.datum854.root Elkies28.K28Z012.datum855.root
    60270 60271 60272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum853 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum853 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum853 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum853 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum853 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum854 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum854 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum854 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum855 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum855 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum855 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143675) =
      [(60270, 2), (60271, 2), (60272, 2)])

/-- Fully split scalar CSR row 143676, above 753707. -/
theorem row_143676 : ordinaryPi (FullData.A.row (143676 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753707) := ⟨Elkies28.K28Z012.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143676 : Fin 149155) 753707
    Elkies28.K28Z012.datum857.translatedRoot Elkies28.K28Z012.datum858.translatedRoot Elkies28.K28Z012.datum859.translatedRoot
    Elkies28.K28Z012.datum857.exponent Elkies28.K28Z012.datum858.exponent Elkies28.K28Z012.datum859.exponent
    Elkies28.K28Z012.datum857.root Elkies28.K28Z012.datum858.root Elkies28.K28Z012.datum859.root
    60274 60275 60276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum857 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum857 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum857 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum858 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum858 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum858 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum859 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum859 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum859 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143676) =
      [(60274, 2), (60275, 2), (60276, 2)])

/-- Fully split scalar CSR row 143677, above 753719. -/
theorem row_143677 : ordinaryPi (FullData.A.row (143677 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753719) := ⟨Elkies28.K28Z012.datum860.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143677 : Fin 149155) 753719
    Elkies28.K28Z012.datum860.translatedRoot Elkies28.K28Z012.datum861.translatedRoot Elkies28.K28Z012.datum862.translatedRoot
    Elkies28.K28Z012.datum860.exponent Elkies28.K28Z012.datum861.exponent Elkies28.K28Z012.datum862.exponent
    Elkies28.K28Z012.datum860.root Elkies28.K28Z012.datum861.root Elkies28.K28Z012.datum862.root
    60277 60278 60279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum860 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum860 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum860 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum860 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum860 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum861 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum861 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum861 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum861 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum861 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum862 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum862 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum862 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum862 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum862 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143677) =
      [(60277, 2), (60278, 2), (60279, 2)])

/-- Fully split scalar CSR row 143678, above 753751. -/
theorem row_143678 : ordinaryPi (FullData.A.row (143678 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753751) := ⟨Elkies28.K28Z012.datum865.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143678 : Fin 149155) 753751
    Elkies28.K28Z012.datum865.translatedRoot Elkies28.K28Z012.datum866.translatedRoot Elkies28.K28Z012.datum867.translatedRoot
    Elkies28.K28Z012.datum865.exponent Elkies28.K28Z012.datum866.exponent Elkies28.K28Z012.datum867.exponent
    Elkies28.K28Z012.datum865.root Elkies28.K28Z012.datum866.root Elkies28.K28Z012.datum867.root
    60282 60283 60284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum865 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum865 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum865 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum866 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum866 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum866 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum867 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum867 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum867 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143678) =
      [(60282, 2), (60283, 2), (60284, 2)])

/-- Fully split scalar CSR row 143679, above 753803. -/
theorem row_143679 : ordinaryPi (FullData.A.row (143679 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753803) := ⟨Elkies28.K28Z012.datum869.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143679 : Fin 149155) 753803
    Elkies28.K28Z012.datum869.translatedRoot Elkies28.K28Z012.datum870.translatedRoot Elkies28.K28Z012.datum871.translatedRoot
    Elkies28.K28Z012.datum869.exponent Elkies28.K28Z012.datum870.exponent Elkies28.K28Z012.datum871.exponent
    Elkies28.K28Z012.datum869.root Elkies28.K28Z012.datum870.root Elkies28.K28Z012.datum871.root
    60286 60287 60288
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum869 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum869 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum869 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum869 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum869 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum870 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum870 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum870 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum871 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum871 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum871 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60288, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143679) =
      [(60286, 2), (60287, 2), (60288, 2)])

/-- Fully split scalar CSR row 143680, above 753941. -/
theorem row_143680 : ordinaryPi (FullData.A.row (143680 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753941) := ⟨Elkies28.K28Z012.datum878.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143680 : Fin 149155) 753941
    Elkies28.K28Z012.datum878.translatedRoot Elkies28.K28Z012.datum879.translatedRoot Elkies28.K28Z012.datum880.translatedRoot
    Elkies28.K28Z012.datum878.exponent Elkies28.K28Z012.datum879.exponent Elkies28.K28Z012.datum880.exponent
    Elkies28.K28Z012.datum878.root Elkies28.K28Z012.datum879.root Elkies28.K28Z012.datum880.root
    60295 60296 60297
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum878 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum878 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum878 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60295, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum879 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum879 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum879 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum880 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum880 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum880 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60297, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143680) =
      [(60295, 2), (60296, 2), (60297, 2)])

/-- Fully split scalar CSR row 143681, above 753959. -/
theorem row_143681 : ordinaryPi (FullData.A.row (143681 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 753959) := ⟨Elkies28.K28Z012.datum882.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143681 : Fin 149155) 753959
    Elkies28.K28Z012.datum882.translatedRoot Elkies28.K28Z012.datum883.translatedRoot Elkies28.K28Z012.datum884.translatedRoot
    Elkies28.K28Z012.datum882.exponent Elkies28.K28Z012.datum883.exponent Elkies28.K28Z012.datum884.exponent
    Elkies28.K28Z012.datum882.root Elkies28.K28Z012.datum883.root Elkies28.K28Z012.datum884.root
    60299 60300 60301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum882 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum882 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum882 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum883 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum883 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum883 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum884 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum884 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum884 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143681) =
      [(60299, 2), (60300, 2), (60301, 2)])

/-- Fully split scalar CSR row 143682, above 754073. -/
theorem row_143682 : ordinaryPi (FullData.A.row (143682 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754073) := ⟨Elkies28.K28Z012.datum887.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143682 : Fin 149155) 754073
    Elkies28.K28Z012.datum887.translatedRoot Elkies28.K28Z012.datum888.translatedRoot Elkies28.K28Z012.datum889.translatedRoot
    Elkies28.K28Z012.datum887.exponent Elkies28.K28Z012.datum888.exponent Elkies28.K28Z012.datum889.exponent
    Elkies28.K28Z012.datum887.root Elkies28.K28Z012.datum888.root Elkies28.K28Z012.datum889.root
    60304 60305 60306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum887 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum887 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum887 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum888 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum888 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum888 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum888 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum888 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum889 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum889 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum889 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum889 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum889 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143682) =
      [(60304, 2), (60305, 2), (60306, 2)])

/-- Fully split scalar CSR row 143683, above 754111. -/
theorem row_143683 : ordinaryPi (FullData.A.row (143683 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754111) := ⟨Elkies28.K28Z012.datum893.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143683 : Fin 149155) 754111
    Elkies28.K28Z012.datum893.translatedRoot Elkies28.K28Z012.datum894.translatedRoot Elkies28.K28Z012.datum895.translatedRoot
    Elkies28.K28Z012.datum893.exponent Elkies28.K28Z012.datum894.exponent Elkies28.K28Z012.datum895.exponent
    Elkies28.K28Z012.datum893.root Elkies28.K28Z012.datum894.root Elkies28.K28Z012.datum895.root
    60310 60311 60312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum893 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum893 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum893 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum893 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum893 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum894 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum894 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum894 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum894 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum894 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum895 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum895 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum895 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143683) =
      [(60310, 2), (60311, 2), (60312, 2)])

/-- Fully split scalar CSR row 143684, above 754289. -/
theorem row_143684 : ordinaryPi (FullData.A.row (143684 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754289) := ⟨Elkies28.K28Z012.datum904.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143684 : Fin 149155) 754289
    Elkies28.K28Z012.datum904.translatedRoot Elkies28.K28Z012.datum905.translatedRoot Elkies28.K28Z012.datum906.translatedRoot
    Elkies28.K28Z012.datum904.exponent Elkies28.K28Z012.datum905.exponent Elkies28.K28Z012.datum906.exponent
    Elkies28.K28Z012.datum904.root Elkies28.K28Z012.datum905.root Elkies28.K28Z012.datum906.root
    60321 60322 60323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum904 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum904 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum904 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum904 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum904 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum905 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum905 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum905 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum905 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum905 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum906 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum906 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum906 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum906 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum906 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143684) =
      [(60321, 2), (60322, 2), (60323, 2)])

/-- Fully split scalar CSR row 143685, above 754399. -/
theorem row_143685 : ordinaryPi (FullData.A.row (143685 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754399) := ⟨Elkies28.K28Z012.datum915.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143685 : Fin 149155) 754399
    Elkies28.K28Z012.datum915.translatedRoot Elkies28.K28Z012.datum916.translatedRoot Elkies28.K28Z012.datum917.translatedRoot
    Elkies28.K28Z012.datum915.exponent Elkies28.K28Z012.datum916.exponent Elkies28.K28Z012.datum917.exponent
    Elkies28.K28Z012.datum915.root Elkies28.K28Z012.datum916.root Elkies28.K28Z012.datum917.root
    60332 60333 60334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum915 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum915 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum915 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum916 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum916 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum916 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum917 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum917 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum917 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143685) =
      [(60332, 2), (60333, 2), (60334, 2)])

/-- Fully split scalar CSR row 143686, above 754513. -/
theorem row_143686 : ordinaryPi (FullData.A.row (143686 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754513) := ⟨Elkies28.K28Z012.datum922.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143686 : Fin 149155) 754513
    Elkies28.K28Z012.datum922.translatedRoot Elkies28.K28Z012.datum923.translatedRoot Elkies28.K28Z012.datum924.translatedRoot
    Elkies28.K28Z012.datum922.exponent Elkies28.K28Z012.datum923.exponent Elkies28.K28Z012.datum924.exponent
    Elkies28.K28Z012.datum922.root Elkies28.K28Z012.datum923.root Elkies28.K28Z012.datum924.root
    60339 60340 60341
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum922 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum922 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum922 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum923 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum923 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum923 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum924 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum924 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum924 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60341, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143686) =
      [(60339, 2), (60340, 2), (60341, 2)])

/-- Fully split scalar CSR row 143687, above 754577. -/
theorem row_143687 : ordinaryPi (FullData.A.row (143687 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754577) := ⟨Elkies28.K28Z012.datum925.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143687 : Fin 149155) 754577
    Elkies28.K28Z012.datum925.translatedRoot Elkies28.K28Z012.datum926.translatedRoot Elkies28.K28Z012.datum927.translatedRoot
    Elkies28.K28Z012.datum925.exponent Elkies28.K28Z012.datum926.exponent Elkies28.K28Z012.datum927.exponent
    Elkies28.K28Z012.datum925.root Elkies28.K28Z012.datum926.root Elkies28.K28Z012.datum927.root
    60342 60343 60344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum925 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum925 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum925 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum926 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum926 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum926 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum927 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum927 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum927 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143687) =
      [(60342, 2), (60343, 2), (60344, 2)])

/-- Fully split scalar CSR row 143688, above 754627. -/
theorem row_143688 : ordinaryPi (FullData.A.row (143688 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754627) := ⟨Elkies28.K28Z012.datum930.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143688 : Fin 149155) 754627
    Elkies28.K28Z012.datum930.translatedRoot Elkies28.K28Z012.datum931.translatedRoot Elkies28.K28Z012.datum932.translatedRoot
    Elkies28.K28Z012.datum930.exponent Elkies28.K28Z012.datum931.exponent Elkies28.K28Z012.datum932.exponent
    Elkies28.K28Z012.datum930.root Elkies28.K28Z012.datum931.root Elkies28.K28Z012.datum932.root
    60347 60348 60349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum930 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum930 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum930 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum930 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum930 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum931 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum931 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum931 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum931 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum931 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum932 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum932 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum932 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143688) =
      [(60347, 2), (60348, 2), (60349, 2)])

/-- Fully split scalar CSR row 143689, above 754781. -/
theorem row_143689 : ordinaryPi (FullData.A.row (143689 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754781) := ⟨Elkies28.K28Z012.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143689 : Fin 149155) 754781
    Elkies28.K28Z012.datum938.translatedRoot Elkies28.K28Z012.datum939.translatedRoot Elkies28.K28Z012.datum940.translatedRoot
    Elkies28.K28Z012.datum938.exponent Elkies28.K28Z012.datum939.exponent Elkies28.K28Z012.datum940.exponent
    Elkies28.K28Z012.datum938.root Elkies28.K28Z012.datum939.root Elkies28.K28Z012.datum940.root
    60355 60356 60357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum938 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum938 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum938 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum939 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum939 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum939 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum940 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum940 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum940 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143689) =
      [(60355, 2), (60356, 2), (60357, 2)])

/-- Fully split scalar CSR row 143690, above 754877. -/
theorem row_143690 : ordinaryPi (FullData.A.row (143690 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754877) := ⟨Elkies28.K28Z012.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143690 : Fin 149155) 754877
    Elkies28.K28Z012.datum941.translatedRoot Elkies28.K28Z012.datum942.translatedRoot Elkies28.K28Z012.datum943.translatedRoot
    Elkies28.K28Z012.datum941.exponent Elkies28.K28Z012.datum942.exponent Elkies28.K28Z012.datum943.exponent
    Elkies28.K28Z012.datum941.root Elkies28.K28Z012.datum942.root Elkies28.K28Z012.datum943.root
    60358 60359 60360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum941 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum941 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum941 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum942 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum942 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum942 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum943 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum943 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum943 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143690) =
      [(60358, 2), (60359, 2), (60360, 2)])

/-- Fully split scalar CSR row 143691, above 754907. -/
theorem row_143691 : ordinaryPi (FullData.A.row (143691 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754907) := ⟨Elkies28.K28Z012.datum946.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143691 : Fin 149155) 754907
    Elkies28.K28Z012.datum946.translatedRoot Elkies28.K28Z012.datum947.translatedRoot Elkies28.K28Z012.datum948.translatedRoot
    Elkies28.K28Z012.datum946.exponent Elkies28.K28Z012.datum947.exponent Elkies28.K28Z012.datum948.exponent
    Elkies28.K28Z012.datum946.root Elkies28.K28Z012.datum947.root Elkies28.K28Z012.datum948.root
    60363 60364 60365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum946 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum946 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum946 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum947 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum947 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum947 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum948 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum948 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum948 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143691) =
      [(60363, 2), (60364, 2), (60365, 2)])

/-- Fully split scalar CSR row 143692, above 754939. -/
theorem row_143692 : ordinaryPi (FullData.A.row (143692 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 754939) := ⟨Elkies28.K28Z012.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143692 : Fin 149155) 754939
    Elkies28.K28Z012.datum952.translatedRoot Elkies28.K28Z012.datum953.translatedRoot Elkies28.K28Z012.datum954.translatedRoot
    Elkies28.K28Z012.datum952.exponent Elkies28.K28Z012.datum953.exponent Elkies28.K28Z012.datum954.exponent
    Elkies28.K28Z012.datum952.root Elkies28.K28Z012.datum953.root Elkies28.K28Z012.datum954.root
    60369 60370 60371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum952 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum952 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum952 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum953 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum953 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum953 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum954 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum954 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum954 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143692) =
      [(60369, 2), (60370, 2), (60371, 2)])

/-- Fully split scalar CSR row 143693, above 755009. -/
theorem row_143693 : ordinaryPi (FullData.A.row (143693 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755009) := ⟨Elkies28.K28Z012.datum959.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143693 : Fin 149155) 755009
    Elkies28.K28Z012.datum959.translatedRoot Elkies28.K28Z012.datum960.translatedRoot Elkies28.K28Z012.datum961.translatedRoot
    Elkies28.K28Z012.datum959.exponent Elkies28.K28Z012.datum960.exponent Elkies28.K28Z012.datum961.exponent
    Elkies28.K28Z012.datum959.root Elkies28.K28Z012.datum960.root Elkies28.K28Z012.datum961.root
    60376 60377 60378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum959 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum959 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum959 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum960 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum960 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum960 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum961 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum961 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum961 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143693) =
      [(60376, 2), (60377, 2), (60378, 2)])

/-- Fully split scalar CSR row 143694, above 755087. -/
theorem row_143694 : ordinaryPi (FullData.A.row (143694 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755087) := ⟨Elkies28.K28Z012.datum966.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143694 : Fin 149155) 755087
    Elkies28.K28Z012.datum966.translatedRoot Elkies28.K28Z012.datum967.translatedRoot Elkies28.K28Z012.datum968.translatedRoot
    Elkies28.K28Z012.datum966.exponent Elkies28.K28Z012.datum967.exponent Elkies28.K28Z012.datum968.exponent
    Elkies28.K28Z012.datum966.root Elkies28.K28Z012.datum967.root Elkies28.K28Z012.datum968.root
    60383 60384 60385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum966 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum966 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum966 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum967 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum967 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum967 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum968 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum968 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum968 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143694) =
      [(60383, 2), (60384, 2), (60385, 2)])

/-- Fully split scalar CSR row 143695, above 755333. -/
theorem row_143695 : ordinaryPi (FullData.A.row (143695 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755333) := ⟨Elkies28.K28Z012.datum979.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143695 : Fin 149155) 755333
    Elkies28.K28Z012.datum979.translatedRoot Elkies28.K28Z012.datum980.translatedRoot Elkies28.K28Z012.datum981.translatedRoot
    Elkies28.K28Z012.datum979.exponent Elkies28.K28Z012.datum980.exponent Elkies28.K28Z012.datum981.exponent
    Elkies28.K28Z012.datum979.root Elkies28.K28Z012.datum980.root Elkies28.K28Z012.datum981.root
    60396 60397 60398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum979 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum979 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum979 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum980 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum980 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum980 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum981 ∈ Elkies28.K28C301.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum981 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum981 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum981 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum981 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143695) =
      [(60396, 2), (60397, 2), (60398, 2)])

/-- Fully split scalar CSR row 143696, above 755399. -/
theorem row_143696 : ordinaryPi (FullData.A.row (143696 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755399) := ⟨Elkies28.K28Z012.datum984.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143696 : Fin 149155) 755399
    Elkies28.K28Z012.datum984.translatedRoot Elkies28.K28Z012.datum985.translatedRoot Elkies28.K28Z012.datum986.translatedRoot
    Elkies28.K28Z012.datum984.exponent Elkies28.K28Z012.datum985.exponent Elkies28.K28Z012.datum986.exponent
    Elkies28.K28Z012.datum984.root Elkies28.K28Z012.datum985.root Elkies28.K28Z012.datum986.root
    60401 60402 60403
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum984 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum984 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum984 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum985 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum985 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum985 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60402, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum986 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum986 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum986 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum986 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum986 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60403, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143696) =
      [(60401, 2), (60402, 2), (60403, 2)])

/-- Fully split scalar CSR row 143697, above 755437. -/
theorem row_143697 : ordinaryPi (FullData.A.row (143697 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755437) := ⟨Elkies28.K28Z012.datum989.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143697 : Fin 149155) 755437
    Elkies28.K28Z012.datum989.translatedRoot Elkies28.K28Z012.datum990.translatedRoot Elkies28.K28Z012.datum991.translatedRoot
    Elkies28.K28Z012.datum989.exponent Elkies28.K28Z012.datum990.exponent Elkies28.K28Z012.datum991.exponent
    Elkies28.K28Z012.datum989.root Elkies28.K28Z012.datum990.root Elkies28.K28Z012.datum991.root
    60406 60407 60408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum989 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum989 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum989 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum990 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum990 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum990 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum991 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum991 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum991 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143697) =
      [(60406, 2), (60407, 2), (60408, 2)])

/-- Fully split scalar CSR row 143698, above 755473. -/
theorem row_143698 : ordinaryPi (FullData.A.row (143698 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755473) := ⟨Elkies28.K28Z012.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143698 : Fin 149155) 755473
    Elkies28.K28Z012.datum993.translatedRoot Elkies28.K28Z012.datum994.translatedRoot Elkies28.K28Z012.datum995.translatedRoot
    Elkies28.K28Z012.datum993.exponent Elkies28.K28Z012.datum994.exponent Elkies28.K28Z012.datum995.exponent
    Elkies28.K28Z012.datum993.root Elkies28.K28Z012.datum994.root Elkies28.K28Z012.datum995.root
    60410 60411 60412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum993 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum993 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum993 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum994 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum994 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum994 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum995 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum995 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum995 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143698) =
      [(60410, 2), (60411, 2), (60412, 2)])

/-- Fully split scalar CSR row 143699, above 755551. -/
theorem row_143699 : ordinaryPi (FullData.A.row (143699 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755551) := ⟨Elkies28.K28Z012.datum997.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143699 : Fin 149155) 755551
    Elkies28.K28Z012.datum997.translatedRoot Elkies28.K28Z012.datum998.translatedRoot Elkies28.K28Z012.datum999.translatedRoot
    Elkies28.K28Z012.datum997.exponent Elkies28.K28Z012.datum998.exponent Elkies28.K28Z012.datum999.exponent
    Elkies28.K28Z012.datum997.root Elkies28.K28Z012.datum998.root Elkies28.K28Z012.datum999.root
    60414 60415 60416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum997 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum997 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum997 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum997 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum997 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum998 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum998 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum998 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum999 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum999 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum999 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143699) =
      [(60414, 2), (60415, 2), (60416, 2)])

/-- Fully split scalar CSR row 143700, above 755561. -/
theorem row_143700 : ordinaryPi (FullData.A.row (143700 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755561) := ⟨Elkies28.K28Z013.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143700 : Fin 149155) 755561
    Elkies28.K28Z013.datum000.translatedRoot Elkies28.K28Z013.datum001.translatedRoot Elkies28.K28Z013.datum002.translatedRoot
    Elkies28.K28Z013.datum000.exponent Elkies28.K28Z013.datum001.exponent Elkies28.K28Z013.datum002.exponent
    Elkies28.K28Z013.datum000.root Elkies28.K28Z013.datum001.root Elkies28.K28Z013.datum002.root
    60417 60418 60419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum000 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum000 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum000 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum001 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum001 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum001 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum002 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum002 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum002 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143700) =
      [(60417, 2), (60418, 2), (60419, 2)])

/-- Fully split scalar CSR row 143701, above 755879. -/
theorem row_143701 : ordinaryPi (FullData.A.row (143701 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755879) := ⟨Elkies28.K28Z013.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143701 : Fin 149155) 755879
    Elkies28.K28Z013.datum012.translatedRoot Elkies28.K28Z013.datum013.translatedRoot Elkies28.K28Z013.datum014.translatedRoot
    Elkies28.K28Z013.datum012.exponent Elkies28.K28Z013.datum013.exponent Elkies28.K28Z013.datum014.exponent
    Elkies28.K28Z013.datum012.root Elkies28.K28Z013.datum013.root Elkies28.K28Z013.datum014.root
    60429 60430 60431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum012 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum012 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum012 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum013 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum013 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum013 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum014 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum014 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum014 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143701) =
      [(60429, 2), (60430, 2), (60431, 2)])

/-- Fully split scalar CSR row 143702, above 755899. -/
theorem row_143702 : ordinaryPi (FullData.A.row (143702 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755899) := ⟨Elkies28.K28Z013.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143702 : Fin 149155) 755899
    Elkies28.K28Z013.datum015.translatedRoot Elkies28.K28Z013.datum016.translatedRoot Elkies28.K28Z013.datum017.translatedRoot
    Elkies28.K28Z013.datum015.exponent Elkies28.K28Z013.datum016.exponent Elkies28.K28Z013.datum017.exponent
    Elkies28.K28Z013.datum015.root Elkies28.K28Z013.datum016.root Elkies28.K28Z013.datum017.root
    60432 60433 60434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum015 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum015 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum015 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum016 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum016 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum016 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum017 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum017 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum017 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143702) =
      [(60432, 2), (60433, 2), (60434, 2)])

/-- Fully split scalar CSR row 143703, above 755903. -/
theorem row_143703 : ordinaryPi (FullData.A.row (143703 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 755903) := ⟨Elkies28.K28Z013.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143703 : Fin 149155) 755903
    Elkies28.K28Z013.datum018.translatedRoot Elkies28.K28Z013.datum019.translatedRoot Elkies28.K28Z013.datum020.translatedRoot
    Elkies28.K28Z013.datum018.exponent Elkies28.K28Z013.datum019.exponent Elkies28.K28Z013.datum020.exponent
    Elkies28.K28Z013.datum018.root Elkies28.K28Z013.datum019.root Elkies28.K28Z013.datum020.root
    60435 60436 60437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum018 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum018 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum018 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum019 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum019 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum019 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum020 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum020 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum020 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143703) =
      [(60435, 2), (60436, 2), (60437, 2)])

/-- Fully split scalar CSR row 143704, above 756023. -/
theorem row_143704 : ordinaryPi (FullData.A.row (143704 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 756023) := ⟨Elkies28.K28Z013.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143704 : Fin 149155) 756023
    Elkies28.K28Z013.datum025.translatedRoot Elkies28.K28Z013.datum026.translatedRoot Elkies28.K28Z013.datum027.translatedRoot
    Elkies28.K28Z013.datum025.exponent Elkies28.K28Z013.datum026.exponent Elkies28.K28Z013.datum027.exponent
    Elkies28.K28Z013.datum025.root Elkies28.K28Z013.datum026.root Elkies28.K28Z013.datum027.root
    60442 60443 60444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum025 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum025 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum025 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum026 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum026 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum026 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum027 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum027 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum027 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143704) =
      [(60442, 2), (60443, 2), (60444, 2)])

/-- Fully split scalar CSR row 143705, above 756053. -/
theorem row_143705 : ordinaryPi (FullData.A.row (143705 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 756053) := ⟨Elkies28.K28Z013.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143705 : Fin 149155) 756053
    Elkies28.K28Z013.datum029.translatedRoot Elkies28.K28Z013.datum030.translatedRoot Elkies28.K28Z013.datum031.translatedRoot
    Elkies28.K28Z013.datum029.exponent Elkies28.K28Z013.datum030.exponent Elkies28.K28Z013.datum031.exponent
    Elkies28.K28Z013.datum029.root Elkies28.K28Z013.datum030.root Elkies28.K28Z013.datum031.root
    60446 60447 60448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum029 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum029 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum029 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum030 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum030 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum030 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum031 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum031 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum031 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143705) =
      [(60446, 2), (60447, 2), (60448, 2)])

/-- Fully split scalar CSR row 143706, above 756253. -/
theorem row_143706 : ordinaryPi (FullData.A.row (143706 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 756253) := ⟨Elkies28.K28Z013.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143706 : Fin 149155) 756253
    Elkies28.K28Z013.datum038.translatedRoot Elkies28.K28Z013.datum039.translatedRoot Elkies28.K28Z013.datum040.translatedRoot
    Elkies28.K28Z013.datum038.exponent Elkies28.K28Z013.datum039.exponent Elkies28.K28Z013.datum040.exponent
    Elkies28.K28Z013.datum038.root Elkies28.K28Z013.datum039.root Elkies28.K28Z013.datum040.root
    60455 60456 60457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum038 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum038 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum038 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum039 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum039 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum039 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum040 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum040 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum040 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143706) =
      [(60455, 2), (60456, 2), (60457, 2)])

/-- Fully split scalar CSR row 143707, above 756319. -/
theorem row_143707 : ordinaryPi (FullData.A.row (143707 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 756319) := ⟨Elkies28.K28Z013.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143707 : Fin 149155) 756319
    Elkies28.K28Z013.datum042.translatedRoot Elkies28.K28Z013.datum043.translatedRoot Elkies28.K28Z013.datum044.translatedRoot
    Elkies28.K28Z013.datum042.exponent Elkies28.K28Z013.datum043.exponent Elkies28.K28Z013.datum044.exponent
    Elkies28.K28Z013.datum042.root Elkies28.K28Z013.datum043.root Elkies28.K28Z013.datum044.root
    60459 60460 60461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum042 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum042 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum042 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum043 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum043 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum043 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum044 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum044 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum044 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143707) =
      [(60459, 2), (60460, 2), (60461, 2)])

/-- Fully split scalar CSR row 143708, above 756571. -/
theorem row_143708 : ordinaryPi (FullData.A.row (143708 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 756571) := ⟨Elkies28.K28Z013.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143708 : Fin 149155) 756571
    Elkies28.K28Z013.datum051.translatedRoot Elkies28.K28Z013.datum052.translatedRoot Elkies28.K28Z013.datum053.translatedRoot
    Elkies28.K28Z013.datum051.exponent Elkies28.K28Z013.datum052.exponent Elkies28.K28Z013.datum053.exponent
    Elkies28.K28Z013.datum051.root Elkies28.K28Z013.datum052.root Elkies28.K28Z013.datum053.root
    60468 60469 60470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum051 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum051 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum051 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum052 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum052 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum052 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum053 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum053 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum053 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143708) =
      [(60468, 2), (60469, 2), (60470, 2)])

/-- Fully split scalar CSR row 143709, above 756641. -/
theorem row_143709 : ordinaryPi (FullData.A.row (143709 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 756641) := ⟨Elkies28.K28Z013.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143709 : Fin 149155) 756641
    Elkies28.K28Z013.datum057.translatedRoot Elkies28.K28Z013.datum058.translatedRoot Elkies28.K28Z013.datum059.translatedRoot
    Elkies28.K28Z013.datum057.exponent Elkies28.K28Z013.datum058.exponent Elkies28.K28Z013.datum059.exponent
    Elkies28.K28Z013.datum057.root Elkies28.K28Z013.datum058.root Elkies28.K28Z013.datum059.root
    60474 60475 60476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum057 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum057 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum057 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum058 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum058 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum058 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum059 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum059 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum059 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143709) =
      [(60474, 2), (60475, 2), (60476, 2)])

/-- Fully split scalar CSR row 143710, above 756649. -/
theorem row_143710 : ordinaryPi (FullData.A.row (143710 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 756649) := ⟨Elkies28.K28Z013.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143710 : Fin 149155) 756649
    Elkies28.K28Z013.datum060.translatedRoot Elkies28.K28Z013.datum061.translatedRoot Elkies28.K28Z013.datum062.translatedRoot
    Elkies28.K28Z013.datum060.exponent Elkies28.K28Z013.datum061.exponent Elkies28.K28Z013.datum062.exponent
    Elkies28.K28Z013.datum060.root Elkies28.K28Z013.datum061.root Elkies28.K28Z013.datum062.root
    60477 60478 60479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum060 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum060 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum060 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum061 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum061 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum061 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum062 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum062 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum062 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143710) =
      [(60477, 2), (60478, 2), (60479, 2)])

/-- Fully split scalar CSR row 143711, above 756799. -/
theorem row_143711 : ordinaryPi (FullData.A.row (143711 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 756799) := ⟨Elkies28.K28Z013.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143711 : Fin 149155) 756799
    Elkies28.K28Z013.datum070.translatedRoot Elkies28.K28Z013.datum071.translatedRoot Elkies28.K28Z013.datum072.translatedRoot
    Elkies28.K28Z013.datum070.exponent Elkies28.K28Z013.datum071.exponent Elkies28.K28Z013.datum072.exponent
    Elkies28.K28Z013.datum070.root Elkies28.K28Z013.datum071.root Elkies28.K28Z013.datum072.root
    60487 60488 60489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum070 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum070 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum070 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum071 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum071 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum071 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum072 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum072 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum072 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143711) =
      [(60487, 2), (60488, 2), (60489, 2)])

/-- Fully split scalar CSR row 143712, above 756919. -/
theorem row_143712 : ordinaryPi (FullData.A.row (143712 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 756919) := ⟨Elkies28.K28Z013.datum078.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143712 : Fin 149155) 756919
    Elkies28.K28Z013.datum078.translatedRoot Elkies28.K28Z013.datum079.translatedRoot Elkies28.K28Z013.datum080.translatedRoot
    Elkies28.K28Z013.datum078.exponent Elkies28.K28Z013.datum079.exponent Elkies28.K28Z013.datum080.exponent
    Elkies28.K28Z013.datum078.root Elkies28.K28Z013.datum079.root Elkies28.K28Z013.datum080.root
    60495 60496 60497
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum078 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum078 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum078 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum079 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum079 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum079 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60496, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum080 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum080 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum080 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60497, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143712) =
      [(60495, 2), (60496, 2), (60497, 2)])

/-- Fully split scalar CSR row 143713, above 757271. -/
theorem row_143713 : ordinaryPi (FullData.A.row (143713 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757271) := ⟨Elkies28.K28Z013.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143713 : Fin 149155) 757271
    Elkies28.K28Z013.datum092.translatedRoot Elkies28.K28Z013.datum093.translatedRoot Elkies28.K28Z013.datum094.translatedRoot
    Elkies28.K28Z013.datum092.exponent Elkies28.K28Z013.datum093.exponent Elkies28.K28Z013.datum094.exponent
    Elkies28.K28Z013.datum092.root Elkies28.K28Z013.datum093.root Elkies28.K28Z013.datum094.root
    60509 60510 60511
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum092 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum092 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum092 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum093 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum093 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum093 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum094 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum094 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum094 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60511, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143713) =
      [(60509, 2), (60510, 2), (60511, 2)])

/-- Fully split scalar CSR row 143714, above 757363. -/
theorem row_143714 : ordinaryPi (FullData.A.row (143714 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757363) := ⟨Elkies28.K28Z013.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143714 : Fin 149155) 757363
    Elkies28.K28Z013.datum101.translatedRoot Elkies28.K28Z013.datum102.translatedRoot Elkies28.K28Z013.datum103.translatedRoot
    Elkies28.K28Z013.datum101.exponent Elkies28.K28Z013.datum102.exponent Elkies28.K28Z013.datum103.exponent
    Elkies28.K28Z013.datum101.root Elkies28.K28Z013.datum102.root Elkies28.K28Z013.datum103.root
    60518 60519 60520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum101 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum101 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum101 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum102 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum102 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum102 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum103 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum103 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum103 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143714) =
      [(60518, 2), (60519, 2), (60520, 2)])

/-- Fully split scalar CSR row 143715, above 757387. -/
theorem row_143715 : ordinaryPi (FullData.A.row (143715 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757387) := ⟨Elkies28.K28Z013.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143715 : Fin 149155) 757387
    Elkies28.K28Z013.datum105.translatedRoot Elkies28.K28Z013.datum106.translatedRoot Elkies28.K28Z013.datum107.translatedRoot
    Elkies28.K28Z013.datum105.exponent Elkies28.K28Z013.datum106.exponent Elkies28.K28Z013.datum107.exponent
    Elkies28.K28Z013.datum105.root Elkies28.K28Z013.datum106.root Elkies28.K28Z013.datum107.root
    60522 60523 60524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum105 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum105 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum105 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum106 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum106 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum106 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum107 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum107 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum107 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143715) =
      [(60522, 2), (60523, 2), (60524, 2)])

/-- Fully split scalar CSR row 143716, above 757417. -/
theorem row_143716 : ordinaryPi (FullData.A.row (143716 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757417) := ⟨Elkies28.K28Z013.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143716 : Fin 149155) 757417
    Elkies28.K28Z013.datum108.translatedRoot Elkies28.K28Z013.datum109.translatedRoot Elkies28.K28Z013.datum110.translatedRoot
    Elkies28.K28Z013.datum108.exponent Elkies28.K28Z013.datum109.exponent Elkies28.K28Z013.datum110.exponent
    Elkies28.K28Z013.datum108.root Elkies28.K28Z013.datum109.root Elkies28.K28Z013.datum110.root
    60525 60526 60527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum108 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum108 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum108 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum109 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum109 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum109 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum110 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum110 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum110 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143716) =
      [(60525, 2), (60526, 2), (60527, 2)])

/-- Fully split scalar CSR row 143717, above 757457. -/
theorem row_143717 : ordinaryPi (FullData.A.row (143717 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757457) := ⟨Elkies28.K28Z013.datum112.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143717 : Fin 149155) 757457
    Elkies28.K28Z013.datum112.translatedRoot Elkies28.K28Z013.datum113.translatedRoot Elkies28.K28Z013.datum114.translatedRoot
    Elkies28.K28Z013.datum112.exponent Elkies28.K28Z013.datum113.exponent Elkies28.K28Z013.datum114.exponent
    Elkies28.K28Z013.datum112.root Elkies28.K28Z013.datum113.root Elkies28.K28Z013.datum114.root
    60529 60530 60531
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum112 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum112 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum112 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60529, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum113 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum113 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum113 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum114 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum114 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum114 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60531, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143717) =
      [(60529, 2), (60530, 2), (60531, 2)])

/-- Fully split scalar CSR row 143718, above 757487. -/
theorem row_143718 : ordinaryPi (FullData.A.row (143718 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757487) := ⟨Elkies28.K28Z013.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143718 : Fin 149155) 757487
    Elkies28.K28Z013.datum116.translatedRoot Elkies28.K28Z013.datum117.translatedRoot Elkies28.K28Z013.datum118.translatedRoot
    Elkies28.K28Z013.datum116.exponent Elkies28.K28Z013.datum117.exponent Elkies28.K28Z013.datum118.exponent
    Elkies28.K28Z013.datum116.root Elkies28.K28Z013.datum117.root Elkies28.K28Z013.datum118.root
    60533 60534 60535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum116 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum116 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum116 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum117 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum117 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum117 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum118 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum118 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum118 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143718) =
      [(60533, 2), (60534, 2), (60535, 2)])

/-- Fully split scalar CSR row 143719, above 757543. -/
theorem row_143719 : ordinaryPi (FullData.A.row (143719 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757543) := ⟨Elkies28.K28Z013.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143719 : Fin 149155) 757543
    Elkies28.K28Z013.datum121.translatedRoot Elkies28.K28Z013.datum122.translatedRoot Elkies28.K28Z013.datum123.translatedRoot
    Elkies28.K28Z013.datum121.exponent Elkies28.K28Z013.datum122.exponent Elkies28.K28Z013.datum123.exponent
    Elkies28.K28Z013.datum121.root Elkies28.K28Z013.datum122.root Elkies28.K28Z013.datum123.root
    60538 60539 60540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum121 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum121 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum121 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum122 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum122 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum122 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum123 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum123 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum123 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143719) =
      [(60538, 2), (60539, 2), (60540, 2)])

/-- Fully split scalar CSR row 143720, above 757553. -/
theorem row_143720 : ordinaryPi (FullData.A.row (143720 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757553) := ⟨Elkies28.K28Z013.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143720 : Fin 149155) 757553
    Elkies28.K28Z013.datum124.translatedRoot Elkies28.K28Z013.datum125.translatedRoot Elkies28.K28Z013.datum126.translatedRoot
    Elkies28.K28Z013.datum124.exponent Elkies28.K28Z013.datum125.exponent Elkies28.K28Z013.datum126.exponent
    Elkies28.K28Z013.datum124.root Elkies28.K28Z013.datum125.root Elkies28.K28Z013.datum126.root
    60541 60542 60543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum124 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum124 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum124 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum125 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum125 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum125 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum126 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum126 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum126 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143720) =
      [(60541, 2), (60542, 2), (60543, 2)])

/-- Fully split scalar CSR row 143721, above 757579. -/
theorem row_143721 : ordinaryPi (FullData.A.row (143721 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757579) := ⟨Elkies28.K28Z013.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143721 : Fin 149155) 757579
    Elkies28.K28Z013.datum128.translatedRoot Elkies28.K28Z013.datum129.translatedRoot Elkies28.K28Z013.datum130.translatedRoot
    Elkies28.K28Z013.datum128.exponent Elkies28.K28Z013.datum129.exponent Elkies28.K28Z013.datum130.exponent
    Elkies28.K28Z013.datum128.root Elkies28.K28Z013.datum129.root Elkies28.K28Z013.datum130.root
    60545 60546 60547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum128 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum128 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum128 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum129 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum129 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum129 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum130 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum130 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum130 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143721) =
      [(60545, 2), (60546, 2), (60547, 2)])

/-- Fully split scalar CSR row 143722, above 757829. -/
theorem row_143722 : ordinaryPi (FullData.A.row (143722 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 757829) := ⟨Elkies28.K28Z013.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143722 : Fin 149155) 757829
    Elkies28.K28Z013.datum139.translatedRoot Elkies28.K28Z013.datum140.translatedRoot Elkies28.K28Z013.datum141.translatedRoot
    Elkies28.K28Z013.datum139.exponent Elkies28.K28Z013.datum140.exponent Elkies28.K28Z013.datum141.exponent
    Elkies28.K28Z013.datum139.root Elkies28.K28Z013.datum140.root Elkies28.K28Z013.datum141.root
    60556 60557 60558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum139 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum139 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum139 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum140 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum140 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum140 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum141 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum141 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum141 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143722) =
      [(60556, 2), (60557, 2), (60558, 2)])

/-- Fully split scalar CSR row 143723, above 758071. -/
theorem row_143723 : ordinaryPi (FullData.A.row (143723 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758071) := ⟨Elkies28.K28Z013.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143723 : Fin 149155) 758071
    Elkies28.K28Z013.datum150.translatedRoot Elkies28.K28Z013.datum151.translatedRoot Elkies28.K28Z013.datum152.translatedRoot
    Elkies28.K28Z013.datum150.exponent Elkies28.K28Z013.datum151.exponent Elkies28.K28Z013.datum152.exponent
    Elkies28.K28Z013.datum150.root Elkies28.K28Z013.datum151.root Elkies28.K28Z013.datum152.root
    60567 60568 60569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum150 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum150 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum150 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum151 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum151 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum151 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum152 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum152 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum152 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143723) =
      [(60567, 2), (60568, 2), (60569, 2)])

/-- Fully split scalar CSR row 143724, above 758179. -/
theorem row_143724 : ordinaryPi (FullData.A.row (143724 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758179) := ⟨Elkies28.K28Z013.datum159.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143724 : Fin 149155) 758179
    Elkies28.K28Z013.datum159.translatedRoot Elkies28.K28Z013.datum160.translatedRoot Elkies28.K28Z013.datum161.translatedRoot
    Elkies28.K28Z013.datum159.exponent Elkies28.K28Z013.datum160.exponent Elkies28.K28Z013.datum161.exponent
    Elkies28.K28Z013.datum159.root Elkies28.K28Z013.datum160.root Elkies28.K28Z013.datum161.root
    60576 60577 60578
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum159 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum159 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum159 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum160 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum160 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum160 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum161 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum161 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum161 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60578, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143724) =
      [(60576, 2), (60577, 2), (60578, 2)])

/-- Fully split scalar CSR row 143725, above 758231. -/
theorem row_143725 : ordinaryPi (FullData.A.row (143725 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758231) := ⟨Elkies28.K28Z013.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143725 : Fin 149155) 758231
    Elkies28.K28Z013.datum163.translatedRoot Elkies28.K28Z013.datum164.translatedRoot Elkies28.K28Z013.datum165.translatedRoot
    Elkies28.K28Z013.datum163.exponent Elkies28.K28Z013.datum164.exponent Elkies28.K28Z013.datum165.exponent
    Elkies28.K28Z013.datum163.root Elkies28.K28Z013.datum164.root Elkies28.K28Z013.datum165.root
    60580 60581 60582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum163 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum163 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum163 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum164 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum164 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum164 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum165 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum165 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum165 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143725) =
      [(60580, 2), (60581, 2), (60582, 2)])

/-- Fully split scalar CSR row 143726, above 758339. -/
theorem row_143726 : ordinaryPi (FullData.A.row (143726 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758339) := ⟨Elkies28.K28Z013.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143726 : Fin 149155) 758339
    Elkies28.K28Z013.datum171.translatedRoot Elkies28.K28Z013.datum172.translatedRoot Elkies28.K28Z013.datum173.translatedRoot
    Elkies28.K28Z013.datum171.exponent Elkies28.K28Z013.datum172.exponent Elkies28.K28Z013.datum173.exponent
    Elkies28.K28Z013.datum171.root Elkies28.K28Z013.datum172.root Elkies28.K28Z013.datum173.root
    60588 60589 60590
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum171 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum171 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum171 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum172 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum172 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum172 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum173 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum173 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum173 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60590, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143726) =
      [(60588, 2), (60589, 2), (60590, 2)])

/-- Fully split scalar CSR row 143727, above 758431. -/
theorem row_143727 : ordinaryPi (FullData.A.row (143727 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758431) := ⟨Elkies28.K28Z013.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143727 : Fin 149155) 758431
    Elkies28.K28Z013.datum176.translatedRoot Elkies28.K28Z013.datum177.translatedRoot Elkies28.K28Z013.datum178.translatedRoot
    Elkies28.K28Z013.datum176.exponent Elkies28.K28Z013.datum177.exponent Elkies28.K28Z013.datum178.exponent
    Elkies28.K28Z013.datum176.root Elkies28.K28Z013.datum177.root Elkies28.K28Z013.datum178.root
    60593 60594 60595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum176 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum176 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum176 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum177 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum177 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum177 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum178 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum178 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum178 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143727) =
      [(60593, 2), (60594, 2), (60595, 2)])

/-- Fully split scalar CSR row 143728, above 758441. -/
theorem row_143728 : ordinaryPi (FullData.A.row (143728 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758441) := ⟨Elkies28.K28Z013.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143728 : Fin 149155) 758441
    Elkies28.K28Z013.datum179.translatedRoot Elkies28.K28Z013.datum180.translatedRoot Elkies28.K28Z013.datum181.translatedRoot
    Elkies28.K28Z013.datum179.exponent Elkies28.K28Z013.datum180.exponent Elkies28.K28Z013.datum181.exponent
    Elkies28.K28Z013.datum179.root Elkies28.K28Z013.datum180.root Elkies28.K28Z013.datum181.root
    60596 60597 60598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum179 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum179 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum179 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum180 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum180 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum180 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum181 ∈ Elkies28.K28C302.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum181 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum181 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143728) =
      [(60596, 2), (60597, 2), (60598, 2)])

/-- Fully split scalar CSR row 143729, above 758561. -/
theorem row_143729 : ordinaryPi (FullData.A.row (143729 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758561) := ⟨Elkies28.K28Z013.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143729 : Fin 149155) 758561
    Elkies28.K28Z013.datum186.translatedRoot Elkies28.K28Z013.datum187.translatedRoot Elkies28.K28Z013.datum188.translatedRoot
    Elkies28.K28Z013.datum186.exponent Elkies28.K28Z013.datum187.exponent Elkies28.K28Z013.datum188.exponent
    Elkies28.K28Z013.datum186.root Elkies28.K28Z013.datum187.root Elkies28.K28Z013.datum188.root
    60603 60604 60605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum186 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum186 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum186 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum187 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum187 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum187 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum188 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum188 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum188 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143729) =
      [(60603, 2), (60604, 2), (60605, 2)])

/-- Fully split scalar CSR row 143730, above 758617. -/
theorem row_143730 : ordinaryPi (FullData.A.row (143730 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758617) := ⟨Elkies28.K28Z013.datum189.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143730 : Fin 149155) 758617
    Elkies28.K28Z013.datum189.translatedRoot Elkies28.K28Z013.datum190.translatedRoot Elkies28.K28Z013.datum191.translatedRoot
    Elkies28.K28Z013.datum189.exponent Elkies28.K28Z013.datum190.exponent Elkies28.K28Z013.datum191.exponent
    Elkies28.K28Z013.datum189.root Elkies28.K28Z013.datum190.root Elkies28.K28Z013.datum191.root
    60606 60607 60608
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum189 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum189 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum189 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum190 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum190 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum190 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60607, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum191 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum191 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum191 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60608, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143730) =
      [(60606, 2), (60607, 2), (60608, 2)])

/-- Fully split scalar CSR row 143731, above 758713. -/
theorem row_143731 : ordinaryPi (FullData.A.row (143731 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758713) := ⟨Elkies28.K28Z013.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143731 : Fin 149155) 758713
    Elkies28.K28Z013.datum198.translatedRoot Elkies28.K28Z013.datum199.translatedRoot Elkies28.K28Z013.datum200.translatedRoot
    Elkies28.K28Z013.datum198.exponent Elkies28.K28Z013.datum199.exponent Elkies28.K28Z013.datum200.exponent
    Elkies28.K28Z013.datum198.root Elkies28.K28Z013.datum199.root Elkies28.K28Z013.datum200.root
    60615 60616 60617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum198 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum198 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum198 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum199 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum199 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum199 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum200 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum200 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum200 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143731) =
      [(60615, 2), (60616, 2), (60617, 2)])

/-- Fully split scalar CSR row 143732, above 758743. -/
theorem row_143732 : ordinaryPi (FullData.A.row (143732 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758743) := ⟨Elkies28.K28Z013.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143732 : Fin 149155) 758743
    Elkies28.K28Z013.datum204.translatedRoot Elkies28.K28Z013.datum205.translatedRoot Elkies28.K28Z013.datum206.translatedRoot
    Elkies28.K28Z013.datum204.exponent Elkies28.K28Z013.datum205.exponent Elkies28.K28Z013.datum206.exponent
    Elkies28.K28Z013.datum204.root Elkies28.K28Z013.datum205.root Elkies28.K28Z013.datum206.root
    60621 60622 60623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum204 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum204 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum204 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum205 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum205 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum205 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum206 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum206 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum206 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143732) =
      [(60621, 2), (60622, 2), (60623, 2)])

/-- Fully split scalar CSR row 143733, above 758767. -/
theorem row_143733 : ordinaryPi (FullData.A.row (143733 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758767) := ⟨Elkies28.K28Z013.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143733 : Fin 149155) 758767
    Elkies28.K28Z013.datum208.translatedRoot Elkies28.K28Z013.datum209.translatedRoot Elkies28.K28Z013.datum210.translatedRoot
    Elkies28.K28Z013.datum208.exponent Elkies28.K28Z013.datum209.exponent Elkies28.K28Z013.datum210.exponent
    Elkies28.K28Z013.datum208.root Elkies28.K28Z013.datum209.root Elkies28.K28Z013.datum210.root
    60625 60626 60627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum208 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum208 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum208 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum209 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum209 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum209 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum210 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum210 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum210 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143733) =
      [(60625, 2), (60626, 2), (60627, 2)])

/-- Fully split scalar CSR row 143734, above 758887. -/
theorem row_143734 : ordinaryPi (FullData.A.row (143734 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 758887) := ⟨Elkies28.K28Z013.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143734 : Fin 149155) 758887
    Elkies28.K28Z013.datum213.translatedRoot Elkies28.K28Z013.datum214.translatedRoot Elkies28.K28Z013.datum215.translatedRoot
    Elkies28.K28Z013.datum213.exponent Elkies28.K28Z013.datum214.exponent Elkies28.K28Z013.datum215.exponent
    Elkies28.K28Z013.datum213.root Elkies28.K28Z013.datum214.root Elkies28.K28Z013.datum215.root
    60630 60631 60632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum213 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum213 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum213 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum214 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum214 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum214 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum215 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum215 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum215 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143734) =
      [(60630, 2), (60631, 2), (60632, 2)])

/-- Fully split scalar CSR row 143735, above 759001. -/
theorem row_143735 : ordinaryPi (FullData.A.row (143735 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759001) := ⟨Elkies28.K28Z013.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143735 : Fin 149155) 759001
    Elkies28.K28Z013.datum223.translatedRoot Elkies28.K28Z013.datum224.translatedRoot Elkies28.K28Z013.datum225.translatedRoot
    Elkies28.K28Z013.datum223.exponent Elkies28.K28Z013.datum224.exponent Elkies28.K28Z013.datum225.exponent
    Elkies28.K28Z013.datum223.root Elkies28.K28Z013.datum224.root Elkies28.K28Z013.datum225.root
    60640 60641 60642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum223 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum223 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum223 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum224 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum224 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum224 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum225 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum225 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum225 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143735) =
      [(60640, 2), (60641, 2), (60642, 2)])

/-- Fully split scalar CSR row 143736, above 759029. -/
theorem row_143736 : ordinaryPi (FullData.A.row (143736 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759029) := ⟨Elkies28.K28Z013.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143736 : Fin 149155) 759029
    Elkies28.K28Z013.datum226.translatedRoot Elkies28.K28Z013.datum227.translatedRoot Elkies28.K28Z013.datum228.translatedRoot
    Elkies28.K28Z013.datum226.exponent Elkies28.K28Z013.datum227.exponent Elkies28.K28Z013.datum228.exponent
    Elkies28.K28Z013.datum226.root Elkies28.K28Z013.datum227.root Elkies28.K28Z013.datum228.root
    60643 60644 60645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum226 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum226 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum226 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum227 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum227 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum227 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum228 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum228 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum228 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143736) =
      [(60643, 2), (60644, 2), (60645, 2)])

/-- Fully split scalar CSR row 143737, above 759047. -/
theorem row_143737 : ordinaryPi (FullData.A.row (143737 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759047) := ⟨Elkies28.K28Z013.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143737 : Fin 149155) 759047
    Elkies28.K28Z013.datum229.translatedRoot Elkies28.K28Z013.datum230.translatedRoot Elkies28.K28Z013.datum231.translatedRoot
    Elkies28.K28Z013.datum229.exponent Elkies28.K28Z013.datum230.exponent Elkies28.K28Z013.datum231.exponent
    Elkies28.K28Z013.datum229.root Elkies28.K28Z013.datum230.root Elkies28.K28Z013.datum231.root
    60646 60647 60648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum229 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum229 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum229 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum230 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum230 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum230 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum231 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum231 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum231 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143737) =
      [(60646, 2), (60647, 2), (60648, 2)])

/-- Fully split scalar CSR row 143738, above 759089. -/
theorem row_143738 : ordinaryPi (FullData.A.row (143738 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759089) := ⟨Elkies28.K28Z013.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143738 : Fin 149155) 759089
    Elkies28.K28Z013.datum232.translatedRoot Elkies28.K28Z013.datum233.translatedRoot Elkies28.K28Z013.datum234.translatedRoot
    Elkies28.K28Z013.datum232.exponent Elkies28.K28Z013.datum233.exponent Elkies28.K28Z013.datum234.exponent
    Elkies28.K28Z013.datum232.root Elkies28.K28Z013.datum233.root Elkies28.K28Z013.datum234.root
    60649 60650 60651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum232 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum232 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum232 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum233 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum233 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum233 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum234 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum234 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum234 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143738) =
      [(60649, 2), (60650, 2), (60651, 2)])

/-- Fully split scalar CSR row 143739, above 759181. -/
theorem row_143739 : ordinaryPi (FullData.A.row (143739 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759181) := ⟨Elkies28.K28Z013.datum237.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143739 : Fin 149155) 759181
    Elkies28.K28Z013.datum237.translatedRoot Elkies28.K28Z013.datum238.translatedRoot Elkies28.K28Z013.datum239.translatedRoot
    Elkies28.K28Z013.datum237.exponent Elkies28.K28Z013.datum238.exponent Elkies28.K28Z013.datum239.exponent
    Elkies28.K28Z013.datum237.root Elkies28.K28Z013.datum238.root Elkies28.K28Z013.datum239.root
    60654 60655 60656
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum237 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum237 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum237 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum238 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum238 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum238 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60655, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum239 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum239 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum239 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60656, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143739) =
      [(60654, 2), (60655, 2), (60656, 2)])

/-- Fully split scalar CSR row 143740, above 759293. -/
theorem row_143740 : ordinaryPi (FullData.A.row (143740 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759293) := ⟨Elkies28.K28Z013.datum244.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143740 : Fin 149155) 759293
    Elkies28.K28Z013.datum244.translatedRoot Elkies28.K28Z013.datum245.translatedRoot Elkies28.K28Z013.datum246.translatedRoot
    Elkies28.K28Z013.datum244.exponent Elkies28.K28Z013.datum245.exponent Elkies28.K28Z013.datum246.exponent
    Elkies28.K28Z013.datum244.root Elkies28.K28Z013.datum245.root Elkies28.K28Z013.datum246.root
    60661 60662 60663
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum244 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum244 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum244 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum245 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum245 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum245 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60662, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum246 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum246 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum246 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60663, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143740) =
      [(60661, 2), (60662, 2), (60663, 2)])

/-- Fully split scalar CSR row 143741, above 759377. -/
theorem row_143741 : ordinaryPi (FullData.A.row (143741 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759377) := ⟨Elkies28.K28Z013.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143741 : Fin 149155) 759377
    Elkies28.K28Z013.datum250.translatedRoot Elkies28.K28Z013.datum251.translatedRoot Elkies28.K28Z013.datum252.translatedRoot
    Elkies28.K28Z013.datum250.exponent Elkies28.K28Z013.datum251.exponent Elkies28.K28Z013.datum252.exponent
    Elkies28.K28Z013.datum250.root Elkies28.K28Z013.datum251.root Elkies28.K28Z013.datum252.root
    60667 60668 60669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum250 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum250 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum250 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum251 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum251 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum251 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum252 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum252 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum252 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143741) =
      [(60667, 2), (60668, 2), (60669, 2)])

/-- Fully split scalar CSR row 143742, above 759401. -/
theorem row_143742 : ordinaryPi (FullData.A.row (143742 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759401) := ⟨Elkies28.K28Z013.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143742 : Fin 149155) 759401
    Elkies28.K28Z013.datum254.translatedRoot Elkies28.K28Z013.datum255.translatedRoot Elkies28.K28Z013.datum256.translatedRoot
    Elkies28.K28Z013.datum254.exponent Elkies28.K28Z013.datum255.exponent Elkies28.K28Z013.datum256.exponent
    Elkies28.K28Z013.datum254.root Elkies28.K28Z013.datum255.root Elkies28.K28Z013.datum256.root
    60671 60672 60673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum254 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum254 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum254 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum255 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum255 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum255 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum256 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum256 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum256 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143742) =
      [(60671, 2), (60672, 2), (60673, 2)])

/-- Fully split scalar CSR row 143743, above 759617. -/
theorem row_143743 : ordinaryPi (FullData.A.row (143743 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759617) := ⟨Elkies28.K28Z013.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143743 : Fin 149155) 759617
    Elkies28.K28Z013.datum267.translatedRoot Elkies28.K28Z013.datum268.translatedRoot Elkies28.K28Z013.datum269.translatedRoot
    Elkies28.K28Z013.datum267.exponent Elkies28.K28Z013.datum268.exponent Elkies28.K28Z013.datum269.exponent
    Elkies28.K28Z013.datum267.root Elkies28.K28Z013.datum268.root Elkies28.K28Z013.datum269.root
    60684 60685 60686
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum267 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum267 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum267 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum268 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum268 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum268 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum269 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum269 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum269 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60686, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143743) =
      [(60684, 2), (60685, 2), (60686, 2)])

/-- Fully split scalar CSR row 143744, above 759641. -/
theorem row_143744 : ordinaryPi (FullData.A.row (143744 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759641) := ⟨Elkies28.K28Z013.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143744 : Fin 149155) 759641
    Elkies28.K28Z013.datum273.translatedRoot Elkies28.K28Z013.datum274.translatedRoot Elkies28.K28Z013.datum275.translatedRoot
    Elkies28.K28Z013.datum273.exponent Elkies28.K28Z013.datum274.exponent Elkies28.K28Z013.datum275.exponent
    Elkies28.K28Z013.datum273.root Elkies28.K28Z013.datum274.root Elkies28.K28Z013.datum275.root
    60690 60691 60692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum273 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum273 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum273 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum274 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum274 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum274 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum275 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum275 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum275 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143744) =
      [(60690, 2), (60691, 2), (60692, 2)])

/-- Fully split scalar CSR row 143745, above 759653. -/
theorem row_143745 : ordinaryPi (FullData.A.row (143745 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 759653) := ⟨Elkies28.K28Z013.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (143745 : Fin 149155) 759653
    Elkies28.K28Z013.datum276.translatedRoot Elkies28.K28Z013.datum277.translatedRoot Elkies28.K28Z013.datum278.translatedRoot
    Elkies28.K28Z013.datum276.exponent Elkies28.K28Z013.datum277.exponent Elkies28.K28Z013.datum278.exponent
    Elkies28.K28Z013.datum276.root Elkies28.K28Z013.datum277.root Elkies28.K28Z013.datum278.root
    60693 60694 60695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum276 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum276 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum276 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum277 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum277 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum277 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum278 ∈ Elkies28.K28C303.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum278 ∈ Elkies28.K28T00N037.rawData := by
        rw [Elkies28.K28T00N037.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum278 ∈ Elkies28.K28T01N004.rawData := by
        rw [Elkies28.K28T01N004.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z013.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨60695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 143745) =
      [(60693, 2), (60694, 2), (60695, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
