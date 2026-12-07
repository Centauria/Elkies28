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
/-- Fully split scalar CSR row 148846, above 1176779. -/
theorem row_148846 : ordinaryPi (FullData.A.row (148846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176779) := ⟨Elkies28.K28Z043.datum671.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148846 : Fin 149155) 1176779
    Elkies28.K28Z043.datum671.translatedRoot Elkies28.K28Z043.datum672.translatedRoot Elkies28.K28Z043.datum673.translatedRoot
    Elkies28.K28Z043.datum671.exponent Elkies28.K28Z043.datum672.exponent Elkies28.K28Z043.datum673.exponent
    Elkies28.K28Z043.datum671.root Elkies28.K28Z043.datum672.root Elkies28.K28Z043.datum673.root
    91088 91089 91090
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum671 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum671 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum671 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum671 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum671 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum672 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum672 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum672 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum672 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum672 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum673 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum673 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum673 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum673 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum673 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91090, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148846) =
      [(91088, 2), (91089, 2), (91090, 2)])

/-- Fully split scalar CSR row 148847, above 1176911. -/
theorem row_148847 : ordinaryPi (FullData.A.row (148847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176911) := ⟨Elkies28.K28Z043.datum678.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148847 : Fin 149155) 1176911
    Elkies28.K28Z043.datum678.translatedRoot Elkies28.K28Z043.datum679.translatedRoot Elkies28.K28Z043.datum680.translatedRoot
    Elkies28.K28Z043.datum678.exponent Elkies28.K28Z043.datum679.exponent Elkies28.K28Z043.datum680.exponent
    Elkies28.K28Z043.datum678.root Elkies28.K28Z043.datum679.root Elkies28.K28Z043.datum680.root
    91095 91096 91097
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum678 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum678 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum678 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum678 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum678 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91095, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum679 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum679 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum679 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum679 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum679 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum680 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum680 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum680 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum680 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum680 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91097, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148847) =
      [(91095, 2), (91096, 2), (91097, 2)])

/-- Fully split scalar CSR row 148848, above 1176949. -/
theorem row_148848 : ordinaryPi (FullData.A.row (148848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176949) := ⟨Elkies28.K28Z043.datum683.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148848 : Fin 149155) 1176949
    Elkies28.K28Z043.datum683.translatedRoot Elkies28.K28Z043.datum684.translatedRoot Elkies28.K28Z043.datum685.translatedRoot
    Elkies28.K28Z043.datum683.exponent Elkies28.K28Z043.datum684.exponent Elkies28.K28Z043.datum685.exponent
    Elkies28.K28Z043.datum683.root Elkies28.K28Z043.datum684.root Elkies28.K28Z043.datum685.root
    91100 91101 91102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum683 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum683 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum683 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum683 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum683 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum684 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum684 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum684 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum684 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum684 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum685 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum685 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum685 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum685 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum685 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148848) =
      [(91100, 2), (91101, 2), (91102, 2)])

/-- Fully split scalar CSR row 148849, above 1176983. -/
theorem row_148849 : ordinaryPi (FullData.A.row (148849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1176983) := ⟨Elkies28.K28Z043.datum686.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148849 : Fin 149155) 1176983
    Elkies28.K28Z043.datum686.translatedRoot Elkies28.K28Z043.datum687.translatedRoot Elkies28.K28Z043.datum688.translatedRoot
    Elkies28.K28Z043.datum686.exponent Elkies28.K28Z043.datum687.exponent Elkies28.K28Z043.datum688.exponent
    Elkies28.K28Z043.datum686.root Elkies28.K28Z043.datum687.root Elkies28.K28Z043.datum688.root
    91103 91104 91105
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum686 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum686 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum686 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum686 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum686 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91103, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum687 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum687 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum687 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum687 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum687 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum688 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum688 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum688 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum688 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum688 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91105, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148849) =
      [(91103, 2), (91104, 2), (91105, 2)])

/-- Fully split scalar CSR row 148850, above 1177093. -/
theorem row_148850 : ordinaryPi (FullData.A.row (148850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177093) := ⟨Elkies28.K28Z043.datum691.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148850 : Fin 149155) 1177093
    Elkies28.K28Z043.datum691.translatedRoot Elkies28.K28Z043.datum692.translatedRoot Elkies28.K28Z043.datum693.translatedRoot
    Elkies28.K28Z043.datum691.exponent Elkies28.K28Z043.datum692.exponent Elkies28.K28Z043.datum693.exponent
    Elkies28.K28Z043.datum691.root Elkies28.K28Z043.datum692.root Elkies28.K28Z043.datum693.root
    91108 91109 91110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum691 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum691 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum691 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum691 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum691 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum692 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum692 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum692 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum692 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum692 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum693 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum693 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum693 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum693 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum693 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148850) =
      [(91108, 2), (91109, 2), (91110, 2)])

/-- Fully split scalar CSR row 148851, above 1177129. -/
theorem row_148851 : ordinaryPi (FullData.A.row (148851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177129) := ⟨Elkies28.K28Z043.datum695.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148851 : Fin 149155) 1177129
    Elkies28.K28Z043.datum695.translatedRoot Elkies28.K28Z043.datum696.translatedRoot Elkies28.K28Z043.datum697.translatedRoot
    Elkies28.K28Z043.datum695.exponent Elkies28.K28Z043.datum696.exponent Elkies28.K28Z043.datum697.exponent
    Elkies28.K28Z043.datum695.root Elkies28.K28Z043.datum696.root Elkies28.K28Z043.datum697.root
    91112 91113 91114
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum695 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum695 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum695 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum695 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum695 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91112, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum696 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum696 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum696 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum696 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum696 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum697 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum697 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum697 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum697 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum697 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91114, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148851) =
      [(91112, 2), (91113, 2), (91114, 2)])

/-- Fully split scalar CSR row 148852, above 1177157. -/
theorem row_148852 : ordinaryPi (FullData.A.row (148852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177157) := ⟨Elkies28.K28Z043.datum699.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148852 : Fin 149155) 1177157
    Elkies28.K28Z043.datum699.translatedRoot Elkies28.K28Z043.datum700.translatedRoot Elkies28.K28Z043.datum701.translatedRoot
    Elkies28.K28Z043.datum699.exponent Elkies28.K28Z043.datum700.exponent Elkies28.K28Z043.datum701.exponent
    Elkies28.K28Z043.datum699.root Elkies28.K28Z043.datum700.root Elkies28.K28Z043.datum701.root
    91116 91117 91118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum699 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum699 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum699 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum699 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum699 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum700 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum700 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum700 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum700 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum700 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum701 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum701 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum701 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum701 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum701 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148852) =
      [(91116, 2), (91117, 2), (91118, 2)])

/-- Fully split scalar CSR row 148853, above 1177207. -/
theorem row_148853 : ordinaryPi (FullData.A.row (148853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177207) := ⟨Elkies28.K28Z043.datum704.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148853 : Fin 149155) 1177207
    Elkies28.K28Z043.datum704.translatedRoot Elkies28.K28Z043.datum705.translatedRoot Elkies28.K28Z043.datum706.translatedRoot
    Elkies28.K28Z043.datum704.exponent Elkies28.K28Z043.datum705.exponent Elkies28.K28Z043.datum706.exponent
    Elkies28.K28Z043.datum704.root Elkies28.K28Z043.datum705.root Elkies28.K28Z043.datum706.root
    91121 91122 91123
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum704 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum704 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum704 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum704 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum704 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum705 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum705 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum705 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum705 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum705 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91122, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum706 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum706 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum706 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum706 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum706 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91123, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148853) =
      [(91121, 2), (91122, 2), (91123, 2)])

/-- Fully split scalar CSR row 148854, above 1177331. -/
theorem row_148854 : ordinaryPi (FullData.A.row (148854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177331) := ⟨Elkies28.K28Z043.datum711.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148854 : Fin 149155) 1177331
    Elkies28.K28Z043.datum711.translatedRoot Elkies28.K28Z043.datum712.translatedRoot Elkies28.K28Z043.datum713.translatedRoot
    Elkies28.K28Z043.datum711.exponent Elkies28.K28Z043.datum712.exponent Elkies28.K28Z043.datum713.exponent
    Elkies28.K28Z043.datum711.root Elkies28.K28Z043.datum712.root Elkies28.K28Z043.datum713.root
    91128 91129 91130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum711 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum711 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum711 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum711 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum711 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum712 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum712 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum712 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum712 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum712 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum713 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum713 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum713 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum713 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum713 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148854) =
      [(91128, 2), (91129, 2), (91130, 2)])

/-- Fully split scalar CSR row 148855, above 1177427. -/
theorem row_148855 : ordinaryPi (FullData.A.row (148855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177427) := ⟨Elkies28.K28Z043.datum714.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148855 : Fin 149155) 1177427
    Elkies28.K28Z043.datum714.translatedRoot Elkies28.K28Z043.datum715.translatedRoot Elkies28.K28Z043.datum716.translatedRoot
    Elkies28.K28Z043.datum714.exponent Elkies28.K28Z043.datum715.exponent Elkies28.K28Z043.datum716.exponent
    Elkies28.K28Z043.datum714.root Elkies28.K28Z043.datum715.root Elkies28.K28Z043.datum716.root
    91131 91132 91133
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum714 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum714 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum714 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum714 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum714 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum715 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum715 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum715 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum715 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum715 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91132, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum716 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum716 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum716 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum716 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum716 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91133, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148855) =
      [(91131, 2), (91132, 2), (91133, 2)])

/-- Fully split scalar CSR row 148856, above 1177447. -/
theorem row_148856 : ordinaryPi (FullData.A.row (148856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177447) := ⟨Elkies28.K28Z043.datum718.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148856 : Fin 149155) 1177447
    Elkies28.K28Z043.datum718.translatedRoot Elkies28.K28Z043.datum719.translatedRoot Elkies28.K28Z043.datum720.translatedRoot
    Elkies28.K28Z043.datum718.exponent Elkies28.K28Z043.datum719.exponent Elkies28.K28Z043.datum720.exponent
    Elkies28.K28Z043.datum718.root Elkies28.K28Z043.datum719.root Elkies28.K28Z043.datum720.root
    91135 91136 91137
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum718 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum718 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum718 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum718 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum718 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91135, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum719 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum719 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum719 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum719 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum719 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum720 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum720 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum720 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum720 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum720 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91137, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148856) =
      [(91135, 2), (91136, 2), (91137, 2)])

/-- Fully split scalar CSR row 148857, above 1177513. -/
theorem row_148857 : ordinaryPi (FullData.A.row (148857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177513) := ⟨Elkies28.K28Z043.datum726.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148857 : Fin 149155) 1177513
    Elkies28.K28Z043.datum726.translatedRoot Elkies28.K28Z043.datum727.translatedRoot Elkies28.K28Z043.datum728.translatedRoot
    Elkies28.K28Z043.datum726.exponent Elkies28.K28Z043.datum727.exponent Elkies28.K28Z043.datum728.exponent
    Elkies28.K28Z043.datum726.root Elkies28.K28Z043.datum727.root Elkies28.K28Z043.datum728.root
    91143 91144 91145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum726 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum726 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum726 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum726 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum726 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum727 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum727 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum727 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum727 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum727 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum728 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum728 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum728 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum728 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum728 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148857) =
      [(91143, 2), (91144, 2), (91145, 2)])

/-- Fully split scalar CSR row 148858, above 1177529. -/
theorem row_148858 : ordinaryPi (FullData.A.row (148858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177529) := ⟨Elkies28.K28Z043.datum729.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148858 : Fin 149155) 1177529
    Elkies28.K28Z043.datum729.translatedRoot Elkies28.K28Z043.datum730.translatedRoot Elkies28.K28Z043.datum731.translatedRoot
    Elkies28.K28Z043.datum729.exponent Elkies28.K28Z043.datum730.exponent Elkies28.K28Z043.datum731.exponent
    Elkies28.K28Z043.datum729.root Elkies28.K28Z043.datum730.root Elkies28.K28Z043.datum731.root
    91146 91147 91148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum729 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum729 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum729 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum729 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum729 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum730 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum730 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum730 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum730 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum730 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum731 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum731 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum731 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum731 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum731 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148858) =
      [(91146, 2), (91147, 2), (91148, 2)])

/-- Fully split scalar CSR row 148859, above 1177621. -/
theorem row_148859 : ordinaryPi (FullData.A.row (148859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177621) := ⟨Elkies28.K28Z043.datum734.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148859 : Fin 149155) 1177621
    Elkies28.K28Z043.datum734.translatedRoot Elkies28.K28Z043.datum735.translatedRoot Elkies28.K28Z043.datum736.translatedRoot
    Elkies28.K28Z043.datum734.exponent Elkies28.K28Z043.datum735.exponent Elkies28.K28Z043.datum736.exponent
    Elkies28.K28Z043.datum734.root Elkies28.K28Z043.datum735.root Elkies28.K28Z043.datum736.root
    91151 91152 91153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum734 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum734 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum734 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum734 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum734 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum735 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum735 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum735 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum735 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum735 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum736 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum736 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum736 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum736 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum736 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148859) =
      [(91151, 2), (91152, 2), (91153, 2)])

/-- Fully split scalar CSR row 148860, above 1177751. -/
theorem row_148860 : ordinaryPi (FullData.A.row (148860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177751) := ⟨Elkies28.K28Z043.datum741.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148860 : Fin 149155) 1177751
    Elkies28.K28Z043.datum741.translatedRoot Elkies28.K28Z043.datum742.translatedRoot Elkies28.K28Z043.datum743.translatedRoot
    Elkies28.K28Z043.datum741.exponent Elkies28.K28Z043.datum742.exponent Elkies28.K28Z043.datum743.exponent
    Elkies28.K28Z043.datum741.root Elkies28.K28Z043.datum742.root Elkies28.K28Z043.datum743.root
    91158 91159 91160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum741 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum741 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum741 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum741 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum741 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum742 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum742 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum742 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum742 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum742 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum743 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum743 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum743 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum743 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum743 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148860) =
      [(91158, 2), (91159, 2), (91160, 2)])

/-- Fully split scalar CSR row 148861, above 1177763. -/
theorem row_148861 : ordinaryPi (FullData.A.row (148861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177763) := ⟨Elkies28.K28Z043.datum744.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148861 : Fin 149155) 1177763
    Elkies28.K28Z043.datum744.translatedRoot Elkies28.K28Z043.datum745.translatedRoot Elkies28.K28Z043.datum746.translatedRoot
    Elkies28.K28Z043.datum744.exponent Elkies28.K28Z043.datum745.exponent Elkies28.K28Z043.datum746.exponent
    Elkies28.K28Z043.datum744.root Elkies28.K28Z043.datum745.root Elkies28.K28Z043.datum746.root
    91161 91162 91163
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum744 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum744 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum744 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum744 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum744 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum745 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum745 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum745 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum745 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum745 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91162, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum746 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum746 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum746 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum746 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum746 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91163, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148861) =
      [(91161, 2), (91162, 2), (91163, 2)])

/-- Fully split scalar CSR row 148862, above 1177801. -/
theorem row_148862 : ordinaryPi (FullData.A.row (148862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1177801) := ⟨Elkies28.K28Z043.datum748.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148862 : Fin 149155) 1177801
    Elkies28.K28Z043.datum748.translatedRoot Elkies28.K28Z043.datum749.translatedRoot Elkies28.K28Z043.datum750.translatedRoot
    Elkies28.K28Z043.datum748.exponent Elkies28.K28Z043.datum749.exponent Elkies28.K28Z043.datum750.exponent
    Elkies28.K28Z043.datum748.root Elkies28.K28Z043.datum749.root Elkies28.K28Z043.datum750.root
    91165 91166 91167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum748 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum748 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum748 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum748 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum748 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum749 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum749 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum749 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum749 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum749 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum750 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum750 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum750 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum750 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum750 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148862) =
      [(91165, 2), (91166, 2), (91167, 2)])

/-- Fully split scalar CSR row 148863, above 1178039. -/
theorem row_148863 : ordinaryPi (FullData.A.row (148863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178039) := ⟨Elkies28.K28Z043.datum759.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148863 : Fin 149155) 1178039
    Elkies28.K28Z043.datum759.translatedRoot Elkies28.K28Z043.datum760.translatedRoot Elkies28.K28Z043.datum761.translatedRoot
    Elkies28.K28Z043.datum759.exponent Elkies28.K28Z043.datum760.exponent Elkies28.K28Z043.datum761.exponent
    Elkies28.K28Z043.datum759.root Elkies28.K28Z043.datum760.root Elkies28.K28Z043.datum761.root
    91176 91177 91178
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum759 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum759 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum759 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum759 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum759 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91176, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum760 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum760 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum760 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum760 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum760 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum761 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum761 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum761 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum761 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum761 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91178, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148863) =
      [(91176, 2), (91177, 2), (91178, 2)])

/-- Fully split scalar CSR row 148864, above 1178087. -/
theorem row_148864 : ordinaryPi (FullData.A.row (148864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178087) := ⟨Elkies28.K28Z043.datum763.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148864 : Fin 149155) 1178087
    Elkies28.K28Z043.datum763.translatedRoot Elkies28.K28Z043.datum764.translatedRoot Elkies28.K28Z043.datum765.translatedRoot
    Elkies28.K28Z043.datum763.exponent Elkies28.K28Z043.datum764.exponent Elkies28.K28Z043.datum765.exponent
    Elkies28.K28Z043.datum763.root Elkies28.K28Z043.datum764.root Elkies28.K28Z043.datum765.root
    91180 91181 91182
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum763 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum763 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum763 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum763 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum763 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91180, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum764 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum764 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum764 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum764 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum764 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91181, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum765 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum765 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum765 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum765 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum765 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91182, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148864) =
      [(91180, 2), (91181, 2), (91182, 2)])

/-- Fully split scalar CSR row 148865, above 1178167. -/
theorem row_148865 : ordinaryPi (FullData.A.row (148865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178167) := ⟨Elkies28.K28Z043.datum771.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148865 : Fin 149155) 1178167
    Elkies28.K28Z043.datum771.translatedRoot Elkies28.K28Z043.datum772.translatedRoot Elkies28.K28Z043.datum773.translatedRoot
    Elkies28.K28Z043.datum771.exponent Elkies28.K28Z043.datum772.exponent Elkies28.K28Z043.datum773.exponent
    Elkies28.K28Z043.datum771.root Elkies28.K28Z043.datum772.root Elkies28.K28Z043.datum773.root
    91188 91189 91190
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum771 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum771 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum771 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum771 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum771 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91188, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum772 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum772 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum772 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum772 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum772 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91189, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum773 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum773 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum773 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum773 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum773 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91190, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148865) =
      [(91188, 2), (91189, 2), (91190, 2)])

/-- Fully split scalar CSR row 148866, above 1178207. -/
theorem row_148866 : ordinaryPi (FullData.A.row (148866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178207) := ⟨Elkies28.K28Z043.datum778.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148866 : Fin 149155) 1178207
    Elkies28.K28Z043.datum778.translatedRoot Elkies28.K28Z043.datum779.translatedRoot Elkies28.K28Z043.datum780.translatedRoot
    Elkies28.K28Z043.datum778.exponent Elkies28.K28Z043.datum779.exponent Elkies28.K28Z043.datum780.exponent
    Elkies28.K28Z043.datum778.root Elkies28.K28Z043.datum779.root Elkies28.K28Z043.datum780.root
    91195 91196 91197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum778 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum778 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum778 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum778 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum778 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum779 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum779 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum779 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum779 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum779 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum780 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum780 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum780 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum780 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum780 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148866) =
      [(91195, 2), (91196, 2), (91197, 2)])

/-- Fully split scalar CSR row 148867, above 1178227. -/
theorem row_148867 : ordinaryPi (FullData.A.row (148867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178227) := ⟨Elkies28.K28Z043.datum782.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148867 : Fin 149155) 1178227
    Elkies28.K28Z043.datum782.translatedRoot Elkies28.K28Z043.datum783.translatedRoot Elkies28.K28Z043.datum784.translatedRoot
    Elkies28.K28Z043.datum782.exponent Elkies28.K28Z043.datum783.exponent Elkies28.K28Z043.datum784.exponent
    Elkies28.K28Z043.datum782.root Elkies28.K28Z043.datum783.root Elkies28.K28Z043.datum784.root
    91199 91200 91201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum782 ∈ Elkies28.K28C455.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum782 ∈ Elkies28.K28T00N056.rawData := by
        rw [Elkies28.K28T00N056.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum782 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum782 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum782 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum783 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum783 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum783 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum783 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum783 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum784 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum784 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum784 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum784 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum784 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148867) =
      [(91199, 2), (91200, 2), (91201, 2)])

/-- Fully split scalar CSR row 148868, above 1178297. -/
theorem row_148868 : ordinaryPi (FullData.A.row (148868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178297) := ⟨Elkies28.K28Z043.datum789.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148868 : Fin 149155) 1178297
    Elkies28.K28Z043.datum789.translatedRoot Elkies28.K28Z043.datum790.translatedRoot Elkies28.K28Z043.datum791.translatedRoot
    Elkies28.K28Z043.datum789.exponent Elkies28.K28Z043.datum790.exponent Elkies28.K28Z043.datum791.exponent
    Elkies28.K28Z043.datum789.root Elkies28.K28Z043.datum790.root Elkies28.K28Z043.datum791.root
    91206 91207 91208
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum789 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum789 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum789 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum789 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum789 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91206, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum790 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum790 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum790 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum790 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum790 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum791 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum791 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum791 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum791 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum791 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91208, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148868) =
      [(91206, 2), (91207, 2), (91208, 2)])

/-- Fully split scalar CSR row 148869, above 1178371. -/
theorem row_148869 : ordinaryPi (FullData.A.row (148869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178371) := ⟨Elkies28.K28Z043.datum794.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148869 : Fin 149155) 1178371
    Elkies28.K28Z043.datum794.translatedRoot Elkies28.K28Z043.datum795.translatedRoot Elkies28.K28Z043.datum796.translatedRoot
    Elkies28.K28Z043.datum794.exponent Elkies28.K28Z043.datum795.exponent Elkies28.K28Z043.datum796.exponent
    Elkies28.K28Z043.datum794.root Elkies28.K28Z043.datum795.root Elkies28.K28Z043.datum796.root
    91211 91212 91213
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum794 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum794 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum794 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum794 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum794 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum795 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum795 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum795 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum795 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum795 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91212, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum796 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum796 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum796 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum796 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum796 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91213, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148869) =
      [(91211, 2), (91212, 2), (91213, 2)])

/-- Fully split scalar CSR row 148870, above 1178417. -/
theorem row_148870 : ordinaryPi (FullData.A.row (148870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178417) := ⟨Elkies28.K28Z043.datum799.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148870 : Fin 149155) 1178417
    Elkies28.K28Z043.datum799.translatedRoot Elkies28.K28Z043.datum800.translatedRoot Elkies28.K28Z043.datum801.translatedRoot
    Elkies28.K28Z043.datum799.exponent Elkies28.K28Z043.datum800.exponent Elkies28.K28Z043.datum801.exponent
    Elkies28.K28Z043.datum799.root Elkies28.K28Z043.datum800.root Elkies28.K28Z043.datum801.root
    91216 91217 91218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum799 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum799 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum799 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum799 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum799 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum800 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum800 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum800 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum800 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum800 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum801 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum801 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum801 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum801 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum801 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148870) =
      [(91216, 2), (91217, 2), (91218, 2)])

/-- Fully split scalar CSR row 148871, above 1178479. -/
theorem row_148871 : ordinaryPi (FullData.A.row (148871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178479) := ⟨Elkies28.K28Z043.datum804.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148871 : Fin 149155) 1178479
    Elkies28.K28Z043.datum804.translatedRoot Elkies28.K28Z043.datum805.translatedRoot Elkies28.K28Z043.datum806.translatedRoot
    Elkies28.K28Z043.datum804.exponent Elkies28.K28Z043.datum805.exponent Elkies28.K28Z043.datum806.exponent
    Elkies28.K28Z043.datum804.root Elkies28.K28Z043.datum805.root Elkies28.K28Z043.datum806.root
    91221 91222 91223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum804 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum804 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum804 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum804 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum804 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum805 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum805 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum805 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum805 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum805 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum806 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum806 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum806 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum806 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum806 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148871) =
      [(91221, 2), (91222, 2), (91223, 2)])

/-- Fully split scalar CSR row 148872, above 1178533. -/
theorem row_148872 : ordinaryPi (FullData.A.row (148872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178533) := ⟨Elkies28.K28Z043.datum809.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148872 : Fin 149155) 1178533
    Elkies28.K28Z043.datum809.translatedRoot Elkies28.K28Z043.datum810.translatedRoot Elkies28.K28Z043.datum811.translatedRoot
    Elkies28.K28Z043.datum809.exponent Elkies28.K28Z043.datum810.exponent Elkies28.K28Z043.datum811.exponent
    Elkies28.K28Z043.datum809.root Elkies28.K28Z043.datum810.root Elkies28.K28Z043.datum811.root
    91226 91227 91228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum809 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum809 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum809 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum809 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum809 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum810 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum810 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum810 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum810 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum810 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum811 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum811 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum811 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum811 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum811 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148872) =
      [(91226, 2), (91227, 2), (91228, 2)])

/-- Fully split scalar CSR row 148873, above 1178549. -/
theorem row_148873 : ordinaryPi (FullData.A.row (148873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178549) := ⟨Elkies28.K28Z043.datum813.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148873 : Fin 149155) 1178549
    Elkies28.K28Z043.datum813.translatedRoot Elkies28.K28Z043.datum814.translatedRoot Elkies28.K28Z043.datum815.translatedRoot
    Elkies28.K28Z043.datum813.exponent Elkies28.K28Z043.datum814.exponent Elkies28.K28Z043.datum815.exponent
    Elkies28.K28Z043.datum813.root Elkies28.K28Z043.datum814.root Elkies28.K28Z043.datum815.root
    91230 91231 91232
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum813 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum813 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum813 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum813 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum813 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum814 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum814 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum814 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum814 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum814 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91231, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum815 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum815 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum815 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum815 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum815 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91232, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148873) =
      [(91230, 2), (91231, 2), (91232, 2)])

/-- Fully split scalar CSR row 148874, above 1178609. -/
theorem row_148874 : ordinaryPi (FullData.A.row (148874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178609) := ⟨Elkies28.K28Z043.datum817.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148874 : Fin 149155) 1178609
    Elkies28.K28Z043.datum817.translatedRoot Elkies28.K28Z043.datum818.translatedRoot Elkies28.K28Z043.datum819.translatedRoot
    Elkies28.K28Z043.datum817.exponent Elkies28.K28Z043.datum818.exponent Elkies28.K28Z043.datum819.exponent
    Elkies28.K28Z043.datum817.root Elkies28.K28Z043.datum818.root Elkies28.K28Z043.datum819.root
    91234 91235 91236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum817 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum817 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum817 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum817 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum817 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum818 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum818 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum818 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum818 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum818 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum819 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum819 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum819 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum819 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum819 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148874) =
      [(91234, 2), (91235, 2), (91236, 2)])

/-- Fully split scalar CSR row 148875, above 1178689. -/
theorem row_148875 : ordinaryPi (FullData.A.row (148875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178689) := ⟨Elkies28.K28Z043.datum822.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148875 : Fin 149155) 1178689
    Elkies28.K28Z043.datum822.translatedRoot Elkies28.K28Z043.datum823.translatedRoot Elkies28.K28Z043.datum824.translatedRoot
    Elkies28.K28Z043.datum822.exponent Elkies28.K28Z043.datum823.exponent Elkies28.K28Z043.datum824.exponent
    Elkies28.K28Z043.datum822.root Elkies28.K28Z043.datum823.root Elkies28.K28Z043.datum824.root
    91239 91240 91241
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum822 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum822 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum822 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum822 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum822 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91239, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum823 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum823 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum823 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum823 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum823 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91240, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum824 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum824 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum824 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum824 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum824 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91241, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148875) =
      [(91239, 2), (91240, 2), (91241, 2)])

/-- Fully split scalar CSR row 148876, above 1178717. -/
theorem row_148876 : ordinaryPi (FullData.A.row (148876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178717) := ⟨Elkies28.K28Z043.datum827.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148876 : Fin 149155) 1178717
    Elkies28.K28Z043.datum827.translatedRoot Elkies28.K28Z043.datum828.translatedRoot Elkies28.K28Z043.datum829.translatedRoot
    Elkies28.K28Z043.datum827.exponent Elkies28.K28Z043.datum828.exponent Elkies28.K28Z043.datum829.exponent
    Elkies28.K28Z043.datum827.root Elkies28.K28Z043.datum828.root Elkies28.K28Z043.datum829.root
    91244 91245 91246
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum827 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum827 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum827 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum827 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum827 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum828 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum828 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum828 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum828 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum828 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum829 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum829 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum829 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum829 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum829 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91246, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148876) =
      [(91244, 2), (91245, 2), (91246, 2)])

/-- Fully split scalar CSR row 148877, above 1178719. -/
theorem row_148877 : ordinaryPi (FullData.A.row (148877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178719) := ⟨Elkies28.K28Z043.datum830.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148877 : Fin 149155) 1178719
    Elkies28.K28Z043.datum830.translatedRoot Elkies28.K28Z043.datum831.translatedRoot Elkies28.K28Z043.datum832.translatedRoot
    Elkies28.K28Z043.datum830.exponent Elkies28.K28Z043.datum831.exponent Elkies28.K28Z043.datum832.exponent
    Elkies28.K28Z043.datum830.root Elkies28.K28Z043.datum831.root Elkies28.K28Z043.datum832.root
    91247 91248 91249
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum830 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum830 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum830 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum830 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum830 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91247, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum831 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum831 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum831 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum831 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum831 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91248, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum832 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum832 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum832 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum832 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum832 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91249, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148877) =
      [(91247, 2), (91248, 2), (91249, 2)])

/-- Fully split scalar CSR row 148878, above 1178753. -/
theorem row_148878 : ordinaryPi (FullData.A.row (148878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178753) := ⟨Elkies28.K28Z043.datum833.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148878 : Fin 149155) 1178753
    Elkies28.K28Z043.datum833.translatedRoot Elkies28.K28Z043.datum834.translatedRoot Elkies28.K28Z043.datum835.translatedRoot
    Elkies28.K28Z043.datum833.exponent Elkies28.K28Z043.datum834.exponent Elkies28.K28Z043.datum835.exponent
    Elkies28.K28Z043.datum833.root Elkies28.K28Z043.datum834.root Elkies28.K28Z043.datum835.root
    91250 91251 91252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum833 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum833 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum833 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum833 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum833 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum834 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum834 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum834 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum834 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum834 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum835 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum835 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum835 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum835 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum835 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148878) =
      [(91250, 2), (91251, 2), (91252, 2)])

/-- Fully split scalar CSR row 148879, above 1178851. -/
theorem row_148879 : ordinaryPi (FullData.A.row (148879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178851) := ⟨Elkies28.K28Z043.datum840.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148879 : Fin 149155) 1178851
    Elkies28.K28Z043.datum840.translatedRoot Elkies28.K28Z043.datum841.translatedRoot Elkies28.K28Z043.datum842.translatedRoot
    Elkies28.K28Z043.datum840.exponent Elkies28.K28Z043.datum841.exponent Elkies28.K28Z043.datum842.exponent
    Elkies28.K28Z043.datum840.root Elkies28.K28Z043.datum841.root Elkies28.K28Z043.datum842.root
    91257 91258 91259
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum840 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum840 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum840 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum840 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum840 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum841 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum841 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum841 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum841 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum841 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91258, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum842 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum842 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum842 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum842 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum842 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91259, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148879) =
      [(91257, 2), (91258, 2), (91259, 2)])

/-- Fully split scalar CSR row 148880, above 1178981. -/
theorem row_148880 : ordinaryPi (FullData.A.row (148880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1178981) := ⟨Elkies28.K28Z043.datum850.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148880 : Fin 149155) 1178981
    Elkies28.K28Z043.datum850.translatedRoot Elkies28.K28Z043.datum851.translatedRoot Elkies28.K28Z043.datum852.translatedRoot
    Elkies28.K28Z043.datum850.exponent Elkies28.K28Z043.datum851.exponent Elkies28.K28Z043.datum852.exponent
    Elkies28.K28Z043.datum850.root Elkies28.K28Z043.datum851.root Elkies28.K28Z043.datum852.root
    91267 91268 91269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum850 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum850 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum850 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum850 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum850 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum851 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum851 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum851 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum851 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum851 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum852 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum852 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum852 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum852 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum852 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148880) =
      [(91267, 2), (91268, 2), (91269, 2)])

/-- Fully split scalar CSR row 148881, above 1179011. -/
theorem row_148881 : ordinaryPi (FullData.A.row (148881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179011) := ⟨Elkies28.K28Z043.datum854.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148881 : Fin 149155) 1179011
    Elkies28.K28Z043.datum854.translatedRoot Elkies28.K28Z043.datum855.translatedRoot Elkies28.K28Z043.datum856.translatedRoot
    Elkies28.K28Z043.datum854.exponent Elkies28.K28Z043.datum855.exponent Elkies28.K28Z043.datum856.exponent
    Elkies28.K28Z043.datum854.root Elkies28.K28Z043.datum855.root Elkies28.K28Z043.datum856.root
    91271 91272 91273
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum854 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum854 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum854 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum854 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum854 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum855 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum855 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum855 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum855 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum855 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum856 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum856 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum856 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum856 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum856 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91273, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148881) =
      [(91271, 2), (91272, 2), (91273, 2)])

/-- Fully split scalar CSR row 148882, above 1179019. -/
theorem row_148882 : ordinaryPi (FullData.A.row (148882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179019) := ⟨Elkies28.K28Z043.datum857.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148882 : Fin 149155) 1179019
    Elkies28.K28Z043.datum857.translatedRoot Elkies28.K28Z043.datum858.translatedRoot Elkies28.K28Z043.datum859.translatedRoot
    Elkies28.K28Z043.datum857.exponent Elkies28.K28Z043.datum858.exponent Elkies28.K28Z043.datum859.exponent
    Elkies28.K28Z043.datum857.root Elkies28.K28Z043.datum858.root Elkies28.K28Z043.datum859.root
    91274 91275 91276
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum857 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum857 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum857 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum857 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum857 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum858 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum858 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum858 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum858 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum858 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91275, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum859 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum859 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum859 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum859 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum859 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91276, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148882) =
      [(91274, 2), (91275, 2), (91276, 2)])

/-- Fully split scalar CSR row 148883, above 1179281. -/
theorem row_148883 : ordinaryPi (FullData.A.row (148883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179281) := ⟨Elkies28.K28Z043.datum865.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148883 : Fin 149155) 1179281
    Elkies28.K28Z043.datum865.translatedRoot Elkies28.K28Z043.datum866.translatedRoot Elkies28.K28Z043.datum867.translatedRoot
    Elkies28.K28Z043.datum865.exponent Elkies28.K28Z043.datum866.exponent Elkies28.K28Z043.datum867.exponent
    Elkies28.K28Z043.datum865.root Elkies28.K28Z043.datum866.root Elkies28.K28Z043.datum867.root
    91282 91283 91284
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum865 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum865 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum865 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum865 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum865 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum866 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum866 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum866 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum866 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum866 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum867 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum867 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum867 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum867 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum867 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91284, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148883) =
      [(91282, 2), (91283, 2), (91284, 2)])

/-- Fully split scalar CSR row 148884, above 1179317. -/
theorem row_148884 : ordinaryPi (FullData.A.row (148884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179317) := ⟨Elkies28.K28Z043.datum870.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148884 : Fin 149155) 1179317
    Elkies28.K28Z043.datum870.translatedRoot Elkies28.K28Z043.datum871.translatedRoot Elkies28.K28Z043.datum872.translatedRoot
    Elkies28.K28Z043.datum870.exponent Elkies28.K28Z043.datum871.exponent Elkies28.K28Z043.datum872.exponent
    Elkies28.K28Z043.datum870.root Elkies28.K28Z043.datum871.root Elkies28.K28Z043.datum872.root
    91287 91288 91289
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum870 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum870 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum870 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum870 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum870 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91287, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum871 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum871 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum871 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum871 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum871 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91288, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum872 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum872 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum872 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum872 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum872 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91289, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148884) =
      [(91287, 2), (91288, 2), (91289, 2)])

/-- Fully split scalar CSR row 148885, above 1179319. -/
theorem row_148885 : ordinaryPi (FullData.A.row (148885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179319) := ⟨Elkies28.K28Z043.datum873.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148885 : Fin 149155) 1179319
    Elkies28.K28Z043.datum873.translatedRoot Elkies28.K28Z043.datum874.translatedRoot Elkies28.K28Z043.datum875.translatedRoot
    Elkies28.K28Z043.datum873.exponent Elkies28.K28Z043.datum874.exponent Elkies28.K28Z043.datum875.exponent
    Elkies28.K28Z043.datum873.root Elkies28.K28Z043.datum874.root Elkies28.K28Z043.datum875.root
    91290 91291 91292
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum873 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum873 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum873 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum873 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum873 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum874 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum874 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum874 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum874 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum874 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum875 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum875 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum875 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum875 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum875 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91292, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148885) =
      [(91290, 2), (91291, 2), (91292, 2)])

/-- Fully split scalar CSR row 148886, above 1179323. -/
theorem row_148886 : ordinaryPi (FullData.A.row (148886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179323) := ⟨Elkies28.K28Z043.datum876.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148886 : Fin 149155) 1179323
    Elkies28.K28Z043.datum876.translatedRoot Elkies28.K28Z043.datum877.translatedRoot Elkies28.K28Z043.datum878.translatedRoot
    Elkies28.K28Z043.datum876.exponent Elkies28.K28Z043.datum877.exponent Elkies28.K28Z043.datum878.exponent
    Elkies28.K28Z043.datum876.root Elkies28.K28Z043.datum877.root Elkies28.K28Z043.datum878.root
    91293 91294 91295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum876 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum876 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum876 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum876 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum876 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum877 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum877 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum877 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum877 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum877 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum878 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum878 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum878 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum878 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum878 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148886) =
      [(91293, 2), (91294, 2), (91295, 2)])

/-- Fully split scalar CSR row 148887, above 1179329. -/
theorem row_148887 : ordinaryPi (FullData.A.row (148887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179329) := ⟨Elkies28.K28Z043.datum879.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148887 : Fin 149155) 1179329
    Elkies28.K28Z043.datum879.translatedRoot Elkies28.K28Z043.datum880.translatedRoot Elkies28.K28Z043.datum881.translatedRoot
    Elkies28.K28Z043.datum879.exponent Elkies28.K28Z043.datum880.exponent Elkies28.K28Z043.datum881.exponent
    Elkies28.K28Z043.datum879.root Elkies28.K28Z043.datum880.root Elkies28.K28Z043.datum881.root
    91296 91297 91298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum879 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum879 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum879 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum879 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum879 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum880 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum880 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum880 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum880 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum880 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum881 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum881 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum881 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum881 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum881 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148887) =
      [(91296, 2), (91297, 2), (91298, 2)])

/-- Fully split scalar CSR row 148888, above 1179383. -/
theorem row_148888 : ordinaryPi (FullData.A.row (148888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179383) := ⟨Elkies28.K28Z043.datum882.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148888 : Fin 149155) 1179383
    Elkies28.K28Z043.datum882.translatedRoot Elkies28.K28Z043.datum883.translatedRoot Elkies28.K28Z043.datum884.translatedRoot
    Elkies28.K28Z043.datum882.exponent Elkies28.K28Z043.datum883.exponent Elkies28.K28Z043.datum884.exponent
    Elkies28.K28Z043.datum882.root Elkies28.K28Z043.datum883.root Elkies28.K28Z043.datum884.root
    91299 91300 91301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum882 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum882 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum882 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum882 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum882 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum883 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum883 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum883 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum883 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum883 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum884 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum884 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum884 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum884 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum884 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148888) =
      [(91299, 2), (91300, 2), (91301, 2)])

/-- Fully split scalar CSR row 148889, above 1179389. -/
theorem row_148889 : ordinaryPi (FullData.A.row (148889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179389) := ⟨Elkies28.K28Z043.datum885.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148889 : Fin 149155) 1179389
    Elkies28.K28Z043.datum885.translatedRoot Elkies28.K28Z043.datum886.translatedRoot Elkies28.K28Z043.datum887.translatedRoot
    Elkies28.K28Z043.datum885.exponent Elkies28.K28Z043.datum886.exponent Elkies28.K28Z043.datum887.exponent
    Elkies28.K28Z043.datum885.root Elkies28.K28Z043.datum886.root Elkies28.K28Z043.datum887.root
    91302 91303 91304
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum885 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum885 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum885 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum885 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum885 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum886 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum886 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum886 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum886 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum886 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum887 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum887 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum887 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum887 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum887 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91304, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148889) =
      [(91302, 2), (91303, 2), (91304, 2)])

/-- Fully split scalar CSR row 148890, above 1179547. -/
theorem row_148890 : ordinaryPi (FullData.A.row (148890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179547) := ⟨Elkies28.K28Z043.datum895.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148890 : Fin 149155) 1179547
    Elkies28.K28Z043.datum895.translatedRoot Elkies28.K28Z043.datum896.translatedRoot Elkies28.K28Z043.datum897.translatedRoot
    Elkies28.K28Z043.datum895.exponent Elkies28.K28Z043.datum896.exponent Elkies28.K28Z043.datum897.exponent
    Elkies28.K28Z043.datum895.root Elkies28.K28Z043.datum896.root Elkies28.K28Z043.datum897.root
    91312 91313 91314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum895 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum895 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum895 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum895 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum895 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum896 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum896 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum896 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum896 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum896 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum897 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum897 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum897 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum897 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum897 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148890) =
      [(91312, 2), (91313, 2), (91314, 2)])

/-- Fully split scalar CSR row 148891, above 1179589. -/
theorem row_148891 : ordinaryPi (FullData.A.row (148891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179589) := ⟨Elkies28.K28Z043.datum901.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148891 : Fin 149155) 1179589
    Elkies28.K28Z043.datum901.translatedRoot Elkies28.K28Z043.datum902.translatedRoot Elkies28.K28Z043.datum903.translatedRoot
    Elkies28.K28Z043.datum901.exponent Elkies28.K28Z043.datum902.exponent Elkies28.K28Z043.datum903.exponent
    Elkies28.K28Z043.datum901.root Elkies28.K28Z043.datum902.root Elkies28.K28Z043.datum903.root
    91318 91319 91320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum901 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum901 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum901 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum901 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum901 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum902 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum902 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum902 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum902 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum902 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum903 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum903 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum903 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum903 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum903 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148891) =
      [(91318, 2), (91319, 2), (91320, 2)])

/-- Fully split scalar CSR row 148892, above 1179839. -/
theorem row_148892 : ordinaryPi (FullData.A.row (148892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179839) := ⟨Elkies28.K28Z043.datum910.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148892 : Fin 149155) 1179839
    Elkies28.K28Z043.datum910.translatedRoot Elkies28.K28Z043.datum911.translatedRoot Elkies28.K28Z043.datum912.translatedRoot
    Elkies28.K28Z043.datum910.exponent Elkies28.K28Z043.datum911.exponent Elkies28.K28Z043.datum912.exponent
    Elkies28.K28Z043.datum910.root Elkies28.K28Z043.datum911.root Elkies28.K28Z043.datum912.root
    91327 91328 91329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum910 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum910 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum910 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum910 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum910 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum911 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum911 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum911 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum911 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum911 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum912 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum912 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum912 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum912 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum912 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148892) =
      [(91327, 2), (91328, 2), (91329, 2)])

/-- Fully split scalar CSR row 148893, above 1179847. -/
theorem row_148893 : ordinaryPi (FullData.A.row (148893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179847) := ⟨Elkies28.K28Z043.datum913.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148893 : Fin 149155) 1179847
    Elkies28.K28Z043.datum913.translatedRoot Elkies28.K28Z043.datum914.translatedRoot Elkies28.K28Z043.datum915.translatedRoot
    Elkies28.K28Z043.datum913.exponent Elkies28.K28Z043.datum914.exponent Elkies28.K28Z043.datum915.exponent
    Elkies28.K28Z043.datum913.root Elkies28.K28Z043.datum914.root Elkies28.K28Z043.datum915.root
    91330 91331 91332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum913 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum913 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum913 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum913 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum913 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum914 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum914 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum914 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum914 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum914 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum915 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum915 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum915 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum915 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum915 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148893) =
      [(91330, 2), (91331, 2), (91332, 2)])

/-- Fully split scalar CSR row 148894, above 1179859. -/
theorem row_148894 : ordinaryPi (FullData.A.row (148894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179859) := ⟨Elkies28.K28Z043.datum916.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148894 : Fin 149155) 1179859
    Elkies28.K28Z043.datum916.translatedRoot Elkies28.K28Z043.datum917.translatedRoot Elkies28.K28Z043.datum918.translatedRoot
    Elkies28.K28Z043.datum916.exponent Elkies28.K28Z043.datum917.exponent Elkies28.K28Z043.datum918.exponent
    Elkies28.K28Z043.datum916.root Elkies28.K28Z043.datum917.root Elkies28.K28Z043.datum918.root
    91333 91334 91335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum916 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum916 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum916 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum916 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum916 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum917 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum917 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum917 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum917 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum917 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum918 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum918 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum918 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148894) =
      [(91333, 2), (91334, 2), (91335, 2)])

/-- Fully split scalar CSR row 148895, above 1179883. -/
theorem row_148895 : ordinaryPi (FullData.A.row (148895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179883) := ⟨Elkies28.K28Z043.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148895 : Fin 149155) 1179883
    Elkies28.K28Z043.datum921.translatedRoot Elkies28.K28Z043.datum922.translatedRoot Elkies28.K28Z043.datum923.translatedRoot
    Elkies28.K28Z043.datum921.exponent Elkies28.K28Z043.datum922.exponent Elkies28.K28Z043.datum923.exponent
    Elkies28.K28Z043.datum921.root Elkies28.K28Z043.datum922.root Elkies28.K28Z043.datum923.root
    91338 91339 91340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum921 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum921 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum921 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum922 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum922 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum922 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum923 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum923 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum923 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148895) =
      [(91338, 2), (91339, 2), (91340, 2)])

/-- Fully split scalar CSR row 148896, above 1179901. -/
theorem row_148896 : ordinaryPi (FullData.A.row (148896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1179901) := ⟨Elkies28.K28Z043.datum924.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148896 : Fin 149155) 1179901
    Elkies28.K28Z043.datum924.translatedRoot Elkies28.K28Z043.datum925.translatedRoot Elkies28.K28Z043.datum926.translatedRoot
    Elkies28.K28Z043.datum924.exponent Elkies28.K28Z043.datum925.exponent Elkies28.K28Z043.datum926.exponent
    Elkies28.K28Z043.datum924.root Elkies28.K28Z043.datum925.root Elkies28.K28Z043.datum926.root
    91341 91342 91343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum924 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum924 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum924 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum924 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum924 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum925 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum925 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum925 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum925 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum925 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum926 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum926 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum926 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148896) =
      [(91341, 2), (91342, 2), (91343, 2)])

/-- Fully split scalar CSR row 148897, above 1180027. -/
theorem row_148897 : ordinaryPi (FullData.A.row (148897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180027) := ⟨Elkies28.K28Z043.datum934.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148897 : Fin 149155) 1180027
    Elkies28.K28Z043.datum934.translatedRoot Elkies28.K28Z043.datum935.translatedRoot Elkies28.K28Z043.datum936.translatedRoot
    Elkies28.K28Z043.datum934.exponent Elkies28.K28Z043.datum935.exponent Elkies28.K28Z043.datum936.exponent
    Elkies28.K28Z043.datum934.root Elkies28.K28Z043.datum935.root Elkies28.K28Z043.datum936.root
    91351 91352 91353
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum934 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum934 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum934 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91351, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum935 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum935 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum935 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum936 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum936 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum936 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91353, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148897) =
      [(91351, 2), (91352, 2), (91353, 2)])

/-- Fully split scalar CSR row 148898, above 1180093. -/
theorem row_148898 : ordinaryPi (FullData.A.row (148898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180093) := ⟨Elkies28.K28Z043.datum938.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148898 : Fin 149155) 1180093
    Elkies28.K28Z043.datum938.translatedRoot Elkies28.K28Z043.datum939.translatedRoot Elkies28.K28Z043.datum940.translatedRoot
    Elkies28.K28Z043.datum938.exponent Elkies28.K28Z043.datum939.exponent Elkies28.K28Z043.datum940.exponent
    Elkies28.K28Z043.datum938.root Elkies28.K28Z043.datum939.root Elkies28.K28Z043.datum940.root
    91355 91356 91357
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum938 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum938 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum938 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum938 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum938 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91355, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum939 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum939 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum939 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum939 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum939 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum940 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum940 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum940 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum940 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum940 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91357, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148898) =
      [(91355, 2), (91356, 2), (91357, 2)])

/-- Fully split scalar CSR row 148899, above 1180121. -/
theorem row_148899 : ordinaryPi (FullData.A.row (148899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180121) := ⟨Elkies28.K28Z043.datum944.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148899 : Fin 149155) 1180121
    Elkies28.K28Z043.datum944.translatedRoot Elkies28.K28Z043.datum945.translatedRoot Elkies28.K28Z043.datum946.translatedRoot
    Elkies28.K28Z043.datum944.exponent Elkies28.K28Z043.datum945.exponent Elkies28.K28Z043.datum946.exponent
    Elkies28.K28Z043.datum944.root Elkies28.K28Z043.datum945.root Elkies28.K28Z043.datum946.root
    91361 91362 91363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum944 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum944 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum944 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum945 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum945 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum945 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum946 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum946 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum946 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148899) =
      [(91361, 2), (91362, 2), (91363, 2)])

/-- Fully split scalar CSR row 148900, above 1180159. -/
theorem row_148900 : ordinaryPi (FullData.A.row (148900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180159) := ⟨Elkies28.K28Z043.datum948.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148900 : Fin 149155) 1180159
    Elkies28.K28Z043.datum948.translatedRoot Elkies28.K28Z043.datum949.translatedRoot Elkies28.K28Z043.datum950.translatedRoot
    Elkies28.K28Z043.datum948.exponent Elkies28.K28Z043.datum949.exponent Elkies28.K28Z043.datum950.exponent
    Elkies28.K28Z043.datum948.root Elkies28.K28Z043.datum949.root Elkies28.K28Z043.datum950.root
    91365 91366 91367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum948 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum948 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum948 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum949 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum949 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum949 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum950 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum950 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum950 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148900) =
      [(91365, 2), (91366, 2), (91367, 2)])

/-- Fully split scalar CSR row 148901, above 1180219. -/
theorem row_148901 : ordinaryPi (FullData.A.row (148901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180219) := ⟨Elkies28.K28Z043.datum952.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148901 : Fin 149155) 1180219
    Elkies28.K28Z043.datum952.translatedRoot Elkies28.K28Z043.datum953.translatedRoot Elkies28.K28Z043.datum954.translatedRoot
    Elkies28.K28Z043.datum952.exponent Elkies28.K28Z043.datum953.exponent Elkies28.K28Z043.datum954.exponent
    Elkies28.K28Z043.datum952.root Elkies28.K28Z043.datum953.root Elkies28.K28Z043.datum954.root
    91369 91370 91371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum952 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum952 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum952 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum953 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum953 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum953 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum953 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum953 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum954 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum954 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum954 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum954 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum954 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148901) =
      [(91369, 2), (91370, 2), (91371, 2)])

/-- Fully split scalar CSR row 148902, above 1180447. -/
theorem row_148902 : ordinaryPi (FullData.A.row (148902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180447) := ⟨Elkies28.K28Z043.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148902 : Fin 149155) 1180447
    Elkies28.K28Z043.datum962.translatedRoot Elkies28.K28Z043.datum963.translatedRoot Elkies28.K28Z043.datum964.translatedRoot
    Elkies28.K28Z043.datum962.exponent Elkies28.K28Z043.datum963.exponent Elkies28.K28Z043.datum964.exponent
    Elkies28.K28Z043.datum962.root Elkies28.K28Z043.datum963.root Elkies28.K28Z043.datum964.root
    91379 91380 91381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum962 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum962 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum962 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum963 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum963 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum963 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum964 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum964 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum964 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148902) =
      [(91379, 2), (91380, 2), (91381, 2)])

/-- Fully split scalar CSR row 148903, above 1180493. -/
theorem row_148903 : ordinaryPi (FullData.A.row (148903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180493) := ⟨Elkies28.K28Z043.datum966.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148903 : Fin 149155) 1180493
    Elkies28.K28Z043.datum966.translatedRoot Elkies28.K28Z043.datum967.translatedRoot Elkies28.K28Z043.datum968.translatedRoot
    Elkies28.K28Z043.datum966.exponent Elkies28.K28Z043.datum967.exponent Elkies28.K28Z043.datum968.exponent
    Elkies28.K28Z043.datum966.root Elkies28.K28Z043.datum967.root Elkies28.K28Z043.datum968.root
    91383 91384 91385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum966 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum966 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum966 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum966 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum966 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum967 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum967 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum967 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum967 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum967 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum968 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum968 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum968 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum968 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum968 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148903) =
      [(91383, 2), (91384, 2), (91385, 2)])

/-- Fully split scalar CSR row 148904, above 1180721. -/
theorem row_148904 : ordinaryPi (FullData.A.row (148904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180721) := ⟨Elkies28.K28Z043.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148904 : Fin 149155) 1180721
    Elkies28.K28Z043.datum978.translatedRoot Elkies28.K28Z043.datum979.translatedRoot Elkies28.K28Z043.datum980.translatedRoot
    Elkies28.K28Z043.datum978.exponent Elkies28.K28Z043.datum979.exponent Elkies28.K28Z043.datum980.exponent
    Elkies28.K28Z043.datum978.root Elkies28.K28Z043.datum979.root Elkies28.K28Z043.datum980.root
    91395 91396 91397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum978 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum978 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum978 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum979 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum979 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum979 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum980 ∈ Elkies28.K28C456.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum980 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum980 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148904) =
      [(91395, 2), (91396, 2), (91397, 2)])

/-- Fully split scalar CSR row 148905, above 1180771. -/
theorem row_148905 : ordinaryPi (FullData.A.row (148905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180771) := ⟨Elkies28.K28Z043.datum983.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148905 : Fin 149155) 1180771
    Elkies28.K28Z043.datum983.translatedRoot Elkies28.K28Z043.datum984.translatedRoot Elkies28.K28Z043.datum985.translatedRoot
    Elkies28.K28Z043.datum983.exponent Elkies28.K28Z043.datum984.exponent Elkies28.K28Z043.datum985.exponent
    Elkies28.K28Z043.datum983.root Elkies28.K28Z043.datum984.root Elkies28.K28Z043.datum985.root
    91400 91401 91402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum983 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum983 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum983 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum984 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum984 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum984 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum985 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum985 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum985 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum985 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum985 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148905) =
      [(91400, 2), (91401, 2), (91402, 2)])

/-- Fully split scalar CSR row 148906, above 1180811. -/
theorem row_148906 : ordinaryPi (FullData.A.row (148906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180811) := ⟨Elkies28.K28Z043.datum987.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148906 : Fin 149155) 1180811
    Elkies28.K28Z043.datum987.translatedRoot Elkies28.K28Z043.datum988.translatedRoot Elkies28.K28Z043.datum989.translatedRoot
    Elkies28.K28Z043.datum987.exponent Elkies28.K28Z043.datum988.exponent Elkies28.K28Z043.datum989.exponent
    Elkies28.K28Z043.datum987.root Elkies28.K28Z043.datum988.root Elkies28.K28Z043.datum989.root
    91404 91405 91406
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum987 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum987 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum987 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum987 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum987 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91404, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum988 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum988 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum988 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum988 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum988 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91405, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum989 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum989 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum989 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum989 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum989 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91406, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148906) =
      [(91404, 2), (91405, 2), (91406, 2)])

/-- Fully split scalar CSR row 148907, above 1180819. -/
theorem row_148907 : ordinaryPi (FullData.A.row (148907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180819) := ⟨Elkies28.K28Z043.datum990.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148907 : Fin 149155) 1180819
    Elkies28.K28Z043.datum990.translatedRoot Elkies28.K28Z043.datum991.translatedRoot Elkies28.K28Z043.datum992.translatedRoot
    Elkies28.K28Z043.datum990.exponent Elkies28.K28Z043.datum991.exponent Elkies28.K28Z043.datum992.exponent
    Elkies28.K28Z043.datum990.root Elkies28.K28Z043.datum991.root Elkies28.K28Z043.datum992.root
    91407 91408 91409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum990 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum990 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum990 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum990 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum990 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum991 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum991 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum991 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum991 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum991 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum992 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum992 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum992 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148907) =
      [(91407, 2), (91408, 2), (91409, 2)])

/-- Fully split scalar CSR row 148908, above 1180847. -/
theorem row_148908 : ordinaryPi (FullData.A.row (148908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180847) := ⟨Elkies28.K28Z043.datum993.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148908 : Fin 149155) 1180847
    Elkies28.K28Z043.datum993.translatedRoot Elkies28.K28Z043.datum994.translatedRoot Elkies28.K28Z043.datum995.translatedRoot
    Elkies28.K28Z043.datum993.exponent Elkies28.K28Z043.datum994.exponent Elkies28.K28Z043.datum995.exponent
    Elkies28.K28Z043.datum993.root Elkies28.K28Z043.datum994.root Elkies28.K28Z043.datum995.root
    91410 91411 91412
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum993 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum993 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum993 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum994 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum994 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum994 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum995 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum995 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum995 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum995 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum995 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91412, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148908) =
      [(91410, 2), (91411, 2), (91412, 2)])

/-- Fully split scalar CSR row 148909, above 1180901. -/
theorem row_148909 : ordinaryPi (FullData.A.row (148909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180901) := ⟨Elkies28.K28Z044.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148909 : Fin 149155) 1180901
    Elkies28.K28Z044.datum000.translatedRoot Elkies28.K28Z044.datum001.translatedRoot Elkies28.K28Z044.datum002.translatedRoot
    Elkies28.K28Z044.datum000.exponent Elkies28.K28Z044.datum001.exponent Elkies28.K28Z044.datum002.exponent
    Elkies28.K28Z044.datum000.root Elkies28.K28Z044.datum001.root Elkies28.K28Z044.datum002.root
    91417 91418 91419
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum000 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum000 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum000 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum001 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum001 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum001 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum002 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum002 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum002 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91419, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148909) =
      [(91417, 2), (91418, 2), (91419, 2)])

/-- Fully split scalar CSR row 148910, above 1180931. -/
theorem row_148910 : ordinaryPi (FullData.A.row (148910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180931) := ⟨Elkies28.K28Z044.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148910 : Fin 149155) 1180931
    Elkies28.K28Z044.datum005.translatedRoot Elkies28.K28Z044.datum006.translatedRoot Elkies28.K28Z044.datum007.translatedRoot
    Elkies28.K28Z044.datum005.exponent Elkies28.K28Z044.datum006.exponent Elkies28.K28Z044.datum007.exponent
    Elkies28.K28Z044.datum005.root Elkies28.K28Z044.datum006.root Elkies28.K28Z044.datum007.root
    91422 91423 91424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum005 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum005 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum005 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum006 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum006 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum006 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum007 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum007 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum007 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148910) =
      [(91422, 2), (91423, 2), (91424, 2)])

/-- Fully split scalar CSR row 148911, above 1180937. -/
theorem row_148911 : ordinaryPi (FullData.A.row (148911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180937) := ⟨Elkies28.K28Z044.datum008.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148911 : Fin 149155) 1180937
    Elkies28.K28Z044.datum008.translatedRoot Elkies28.K28Z044.datum009.translatedRoot Elkies28.K28Z044.datum010.translatedRoot
    Elkies28.K28Z044.datum008.exponent Elkies28.K28Z044.datum009.exponent Elkies28.K28Z044.datum010.exponent
    Elkies28.K28Z044.datum008.root Elkies28.K28Z044.datum009.root Elkies28.K28Z044.datum010.root
    91425 91426 91427
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum008 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum008 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum008 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum009 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum009 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum009 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum010 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum010 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum010 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91427, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148911) =
      [(91425, 2), (91426, 2), (91427, 2)])

/-- Fully split scalar CSR row 148912, above 1180987. -/
theorem row_148912 : ordinaryPi (FullData.A.row (148912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1180987) := ⟨Elkies28.K28Z044.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148912 : Fin 149155) 1180987
    Elkies28.K28Z044.datum012.translatedRoot Elkies28.K28Z044.datum013.translatedRoot Elkies28.K28Z044.datum014.translatedRoot
    Elkies28.K28Z044.datum012.exponent Elkies28.K28Z044.datum013.exponent Elkies28.K28Z044.datum014.exponent
    Elkies28.K28Z044.datum012.root Elkies28.K28Z044.datum013.root Elkies28.K28Z044.datum014.root
    91429 91430 91431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum012 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum012 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum012 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum013 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum013 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum013 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum014 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum014 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum014 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148912) =
      [(91429, 2), (91430, 2), (91431, 2)])

/-- Fully split scalar CSR row 148913, above 1181039. -/
theorem row_148913 : ordinaryPi (FullData.A.row (148913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1181039) := ⟨Elkies28.K28Z044.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148913 : Fin 149155) 1181039
    Elkies28.K28Z044.datum017.translatedRoot Elkies28.K28Z044.datum018.translatedRoot Elkies28.K28Z044.datum019.translatedRoot
    Elkies28.K28Z044.datum017.exponent Elkies28.K28Z044.datum018.exponent Elkies28.K28Z044.datum019.exponent
    Elkies28.K28Z044.datum017.root Elkies28.K28Z044.datum018.root Elkies28.K28Z044.datum019.root
    91434 91435 91436
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum017 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum017 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum017 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91434, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum018 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum018 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum018 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum019 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum019 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum019 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91436, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148913) =
      [(91434, 2), (91435, 2), (91436, 2)])

/-- Fully split scalar CSR row 148914, above 1181149. -/
theorem row_148914 : ordinaryPi (FullData.A.row (148914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1181149) := ⟨Elkies28.K28Z044.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148914 : Fin 149155) 1181149
    Elkies28.K28Z044.datum025.translatedRoot Elkies28.K28Z044.datum026.translatedRoot Elkies28.K28Z044.datum027.translatedRoot
    Elkies28.K28Z044.datum025.exponent Elkies28.K28Z044.datum026.exponent Elkies28.K28Z044.datum027.exponent
    Elkies28.K28Z044.datum025.root Elkies28.K28Z044.datum026.root Elkies28.K28Z044.datum027.root
    91442 91443 91444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum025 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum025 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum025 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum026 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum026 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum026 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum027 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum027 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum027 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148914) =
      [(91442, 2), (91443, 2), (91444, 2)])

/-- Fully split scalar CSR row 148915, above 1181237. -/
theorem row_148915 : ordinaryPi (FullData.A.row (148915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1181237) := ⟨Elkies28.K28Z044.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148915 : Fin 149155) 1181237
    Elkies28.K28Z044.datum031.translatedRoot Elkies28.K28Z044.datum032.translatedRoot Elkies28.K28Z044.datum033.translatedRoot
    Elkies28.K28Z044.datum031.exponent Elkies28.K28Z044.datum032.exponent Elkies28.K28Z044.datum033.exponent
    Elkies28.K28Z044.datum031.root Elkies28.K28Z044.datum032.root Elkies28.K28Z044.datum033.root
    91448 91449 91450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum031 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum031 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum031 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum032 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum032 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum032 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum033 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum033 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum033 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148915) =
      [(91448, 2), (91449, 2), (91450, 2)])

/-- Fully split scalar CSR row 148916, above 1181269. -/
theorem row_148916 : ordinaryPi (FullData.A.row (148916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1181269) := ⟨Elkies28.K28Z044.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148916 : Fin 149155) 1181269
    Elkies28.K28Z044.datum036.translatedRoot Elkies28.K28Z044.datum037.translatedRoot Elkies28.K28Z044.datum038.translatedRoot
    Elkies28.K28Z044.datum036.exponent Elkies28.K28Z044.datum037.exponent Elkies28.K28Z044.datum038.exponent
    Elkies28.K28Z044.datum036.root Elkies28.K28Z044.datum037.root Elkies28.K28Z044.datum038.root
    91453 91454 91455
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum036 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum036 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum036 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum037 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum037 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum037 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91454, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum038 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum038 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum038 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91455, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148916) =
      [(91453, 2), (91454, 2), (91455, 2)])

/-- Fully split scalar CSR row 148917, above 1181437. -/
theorem row_148917 : ordinaryPi (FullData.A.row (148917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1181437) := ⟨Elkies28.K28Z044.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148917 : Fin 149155) 1181437
    Elkies28.K28Z044.datum041.translatedRoot Elkies28.K28Z044.datum042.translatedRoot Elkies28.K28Z044.datum043.translatedRoot
    Elkies28.K28Z044.datum041.exponent Elkies28.K28Z044.datum042.exponent Elkies28.K28Z044.datum043.exponent
    Elkies28.K28Z044.datum041.root Elkies28.K28Z044.datum042.root Elkies28.K28Z044.datum043.root
    91458 91459 91460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum041 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum041 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum041 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum042 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum042 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum042 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum043 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum043 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum043 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148917) =
      [(91458, 2), (91459, 2), (91460, 2)])

/-- Fully split scalar CSR row 148918, above 1181731. -/
theorem row_148918 : ordinaryPi (FullData.A.row (148918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1181731) := ⟨Elkies28.K28Z044.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148918 : Fin 149155) 1181731
    Elkies28.K28Z044.datum057.translatedRoot Elkies28.K28Z044.datum058.translatedRoot Elkies28.K28Z044.datum059.translatedRoot
    Elkies28.K28Z044.datum057.exponent Elkies28.K28Z044.datum058.exponent Elkies28.K28Z044.datum059.exponent
    Elkies28.K28Z044.datum057.root Elkies28.K28Z044.datum058.root Elkies28.K28Z044.datum059.root
    91474 91475 91476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum057 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum057 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum057 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum058 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum058 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum058 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum059 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum059 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum059 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148918) =
      [(91474, 2), (91475, 2), (91476, 2)])

/-- Fully split scalar CSR row 148919, above 1181969. -/
theorem row_148919 : ordinaryPi (FullData.A.row (148919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1181969) := ⟨Elkies28.K28Z044.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148919 : Fin 149155) 1181969
    Elkies28.K28Z044.datum068.translatedRoot Elkies28.K28Z044.datum069.translatedRoot Elkies28.K28Z044.datum070.translatedRoot
    Elkies28.K28Z044.datum068.exponent Elkies28.K28Z044.datum069.exponent Elkies28.K28Z044.datum070.exponent
    Elkies28.K28Z044.datum068.root Elkies28.K28Z044.datum069.root Elkies28.K28Z044.datum070.root
    91485 91486 91487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum068 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum068 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum068 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum069 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum069 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum069 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum070 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum070 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum070 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148919) =
      [(91485, 2), (91486, 2), (91487, 2)])

/-- Fully split scalar CSR row 148920, above 1181981. -/
theorem row_148920 : ordinaryPi (FullData.A.row (148920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1181981) := ⟨Elkies28.K28Z044.datum071.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148920 : Fin 149155) 1181981
    Elkies28.K28Z044.datum071.translatedRoot Elkies28.K28Z044.datum072.translatedRoot Elkies28.K28Z044.datum073.translatedRoot
    Elkies28.K28Z044.datum071.exponent Elkies28.K28Z044.datum072.exponent Elkies28.K28Z044.datum073.exponent
    Elkies28.K28Z044.datum071.root Elkies28.K28Z044.datum072.root Elkies28.K28Z044.datum073.root
    91488 91489 91490
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum071 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum071 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum071 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum072 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum072 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum072 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum073 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum073 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum073 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91490, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148920) =
      [(91488, 2), (91489, 2), (91490, 2)])

/-- Fully split scalar CSR row 148921, above 1182211. -/
theorem row_148921 : ordinaryPi (FullData.A.row (148921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182211) := ⟨Elkies28.K28Z044.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148921 : Fin 149155) 1182211
    Elkies28.K28Z044.datum082.translatedRoot Elkies28.K28Z044.datum083.translatedRoot Elkies28.K28Z044.datum084.translatedRoot
    Elkies28.K28Z044.datum082.exponent Elkies28.K28Z044.datum083.exponent Elkies28.K28Z044.datum084.exponent
    Elkies28.K28Z044.datum082.root Elkies28.K28Z044.datum083.root Elkies28.K28Z044.datum084.root
    91499 91500 91501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum082 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum082 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum082 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum083 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum083 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum083 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum084 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum084 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum084 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148921) =
      [(91499, 2), (91500, 2), (91501, 2)])

/-- Fully split scalar CSR row 148922, above 1182353. -/
theorem row_148922 : ordinaryPi (FullData.A.row (148922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182353) := ⟨Elkies28.K28Z044.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148922 : Fin 149155) 1182353
    Elkies28.K28Z044.datum090.translatedRoot Elkies28.K28Z044.datum091.translatedRoot Elkies28.K28Z044.datum092.translatedRoot
    Elkies28.K28Z044.datum090.exponent Elkies28.K28Z044.datum091.exponent Elkies28.K28Z044.datum092.exponent
    Elkies28.K28Z044.datum090.root Elkies28.K28Z044.datum091.root Elkies28.K28Z044.datum092.root
    91507 91508 91509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum090 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum090 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum090 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum091 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum091 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum091 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum092 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum092 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum092 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148922) =
      [(91507, 2), (91508, 2), (91509, 2)])

/-- Fully split scalar CSR row 148923, above 1182413. -/
theorem row_148923 : ordinaryPi (FullData.A.row (148923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182413) := ⟨Elkies28.K28Z044.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148923 : Fin 149155) 1182413
    Elkies28.K28Z044.datum095.translatedRoot Elkies28.K28Z044.datum096.translatedRoot Elkies28.K28Z044.datum097.translatedRoot
    Elkies28.K28Z044.datum095.exponent Elkies28.K28Z044.datum096.exponent Elkies28.K28Z044.datum097.exponent
    Elkies28.K28Z044.datum095.root Elkies28.K28Z044.datum096.root Elkies28.K28Z044.datum097.root
    91512 91513 91514
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum095 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum095 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum095 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum096 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum096 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum096 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91513, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum097 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum097 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum097 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91514, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148923) =
      [(91512, 2), (91513, 2), (91514, 2)])

/-- Fully split scalar CSR row 148924, above 1182463. -/
theorem row_148924 : ordinaryPi (FullData.A.row (148924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182463) := ⟨Elkies28.K28Z044.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148924 : Fin 149155) 1182463
    Elkies28.K28Z044.datum100.translatedRoot Elkies28.K28Z044.datum101.translatedRoot Elkies28.K28Z044.datum102.translatedRoot
    Elkies28.K28Z044.datum100.exponent Elkies28.K28Z044.datum101.exponent Elkies28.K28Z044.datum102.exponent
    Elkies28.K28Z044.datum100.root Elkies28.K28Z044.datum101.root Elkies28.K28Z044.datum102.root
    91517 91518 91519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum100 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum100 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum100 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum101 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum101 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum101 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum102 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum102 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum102 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148924) =
      [(91517, 2), (91518, 2), (91519, 2)])

/-- Fully split scalar CSR row 148925, above 1182539. -/
theorem row_148925 : ordinaryPi (FullData.A.row (148925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182539) := ⟨Elkies28.K28Z044.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148925 : Fin 149155) 1182539
    Elkies28.K28Z044.datum108.translatedRoot Elkies28.K28Z044.datum109.translatedRoot Elkies28.K28Z044.datum110.translatedRoot
    Elkies28.K28Z044.datum108.exponent Elkies28.K28Z044.datum109.exponent Elkies28.K28Z044.datum110.exponent
    Elkies28.K28Z044.datum108.root Elkies28.K28Z044.datum109.root Elkies28.K28Z044.datum110.root
    91525 91526 91527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum108 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum108 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum108 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum109 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum109 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum109 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum110 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum110 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum110 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148925) =
      [(91525, 2), (91526, 2), (91527, 2)])

/-- Fully split scalar CSR row 148926, above 1182593. -/
theorem row_148926 : ordinaryPi (FullData.A.row (148926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182593) := ⟨Elkies28.K28Z044.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148926 : Fin 149155) 1182593
    Elkies28.K28Z044.datum113.translatedRoot Elkies28.K28Z044.datum114.translatedRoot Elkies28.K28Z044.datum115.translatedRoot
    Elkies28.K28Z044.datum113.exponent Elkies28.K28Z044.datum114.exponent Elkies28.K28Z044.datum115.exponent
    Elkies28.K28Z044.datum113.root Elkies28.K28Z044.datum114.root Elkies28.K28Z044.datum115.root
    91530 91531 91532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum113 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum113 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum113 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum114 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum114 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum114 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum115 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum115 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum115 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148926) =
      [(91530, 2), (91531, 2), (91532, 2)])

/-- Fully split scalar CSR row 148927, above 1182611. -/
theorem row_148927 : ordinaryPi (FullData.A.row (148927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182611) := ⟨Elkies28.K28Z044.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148927 : Fin 149155) 1182611
    Elkies28.K28Z044.datum116.translatedRoot Elkies28.K28Z044.datum117.translatedRoot Elkies28.K28Z044.datum118.translatedRoot
    Elkies28.K28Z044.datum116.exponent Elkies28.K28Z044.datum117.exponent Elkies28.K28Z044.datum118.exponent
    Elkies28.K28Z044.datum116.root Elkies28.K28Z044.datum117.root Elkies28.K28Z044.datum118.root
    91533 91534 91535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum116 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum116 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum116 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum117 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum117 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum117 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum118 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum118 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum118 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148927) =
      [(91533, 2), (91534, 2), (91535, 2)])

/-- Fully split scalar CSR row 148928, above 1182739. -/
theorem row_148928 : ordinaryPi (FullData.A.row (148928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182739) := ⟨Elkies28.K28Z044.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148928 : Fin 149155) 1182739
    Elkies28.K28Z044.datum122.translatedRoot Elkies28.K28Z044.datum123.translatedRoot Elkies28.K28Z044.datum124.translatedRoot
    Elkies28.K28Z044.datum122.exponent Elkies28.K28Z044.datum123.exponent Elkies28.K28Z044.datum124.exponent
    Elkies28.K28Z044.datum122.root Elkies28.K28Z044.datum123.root Elkies28.K28Z044.datum124.root
    91539 91540 91541
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum122 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum122 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum122 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum123 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum123 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum123 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91540, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum124 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum124 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum124 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91541, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148928) =
      [(91539, 2), (91540, 2), (91541, 2)])

/-- Fully split scalar CSR row 148929, above 1182817. -/
theorem row_148929 : ordinaryPi (FullData.A.row (148929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182817) := ⟨Elkies28.K28Z044.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148929 : Fin 149155) 1182817
    Elkies28.K28Z044.datum129.translatedRoot Elkies28.K28Z044.datum130.translatedRoot Elkies28.K28Z044.datum131.translatedRoot
    Elkies28.K28Z044.datum129.exponent Elkies28.K28Z044.datum130.exponent Elkies28.K28Z044.datum131.exponent
    Elkies28.K28Z044.datum129.root Elkies28.K28Z044.datum130.root Elkies28.K28Z044.datum131.root
    91546 91547 91548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum129 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum129 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum129 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum130 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum130 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum130 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum131 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum131 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum131 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148929) =
      [(91546, 2), (91547, 2), (91548, 2)])

/-- Fully split scalar CSR row 148930, above 1182919. -/
theorem row_148930 : ordinaryPi (FullData.A.row (148930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182919) := ⟨Elkies28.K28Z044.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148930 : Fin 149155) 1182919
    Elkies28.K28Z044.datum136.translatedRoot Elkies28.K28Z044.datum137.translatedRoot Elkies28.K28Z044.datum138.translatedRoot
    Elkies28.K28Z044.datum136.exponent Elkies28.K28Z044.datum137.exponent Elkies28.K28Z044.datum138.exponent
    Elkies28.K28Z044.datum136.root Elkies28.K28Z044.datum137.root Elkies28.K28Z044.datum138.root
    91553 91554 91555
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum136 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum136 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum136 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum137 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum137 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum137 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91554, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum138 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum138 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum138 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91555, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148930) =
      [(91553, 2), (91554, 2), (91555, 2)])

/-- Fully split scalar CSR row 148931, above 1182947. -/
theorem row_148931 : ordinaryPi (FullData.A.row (148931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1182947) := ⟨Elkies28.K28Z044.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148931 : Fin 149155) 1182947
    Elkies28.K28Z044.datum139.translatedRoot Elkies28.K28Z044.datum140.translatedRoot Elkies28.K28Z044.datum141.translatedRoot
    Elkies28.K28Z044.datum139.exponent Elkies28.K28Z044.datum140.exponent Elkies28.K28Z044.datum141.exponent
    Elkies28.K28Z044.datum139.root Elkies28.K28Z044.datum140.root Elkies28.K28Z044.datum141.root
    91556 91557 91558
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum139 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum139 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum139 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum140 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum140 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum140 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum141 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum141 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum141 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91558, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148931) =
      [(91556, 2), (91557, 2), (91558, 2)])

/-- Fully split scalar CSR row 148932, above 1183079. -/
theorem row_148932 : ordinaryPi (FullData.A.row (148932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183079) := ⟨Elkies28.K28Z044.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148932 : Fin 149155) 1183079
    Elkies28.K28Z044.datum147.translatedRoot Elkies28.K28Z044.datum148.translatedRoot Elkies28.K28Z044.datum149.translatedRoot
    Elkies28.K28Z044.datum147.exponent Elkies28.K28Z044.datum148.exponent Elkies28.K28Z044.datum149.exponent
    Elkies28.K28Z044.datum147.root Elkies28.K28Z044.datum148.root Elkies28.K28Z044.datum149.root
    91564 91565 91566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum147 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum147 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum147 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum148 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum148 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum148 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum149 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum149 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum149 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148932) =
      [(91564, 2), (91565, 2), (91566, 2)])

/-- Fully split scalar CSR row 148933, above 1183349. -/
theorem row_148933 : ordinaryPi (FullData.A.row (148933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183349) := ⟨Elkies28.K28Z044.datum162.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148933 : Fin 149155) 1183349
    Elkies28.K28Z044.datum162.translatedRoot Elkies28.K28Z044.datum163.translatedRoot Elkies28.K28Z044.datum164.translatedRoot
    Elkies28.K28Z044.datum162.exponent Elkies28.K28Z044.datum163.exponent Elkies28.K28Z044.datum164.exponent
    Elkies28.K28Z044.datum162.root Elkies28.K28Z044.datum163.root Elkies28.K28Z044.datum164.root
    91579 91580 91581
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum162 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum162 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum162 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum163 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum163 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum163 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum164 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum164 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum164 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91581, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148933) =
      [(91579, 2), (91580, 2), (91581, 2)])

/-- Fully split scalar CSR row 148934, above 1183393. -/
theorem row_148934 : ordinaryPi (FullData.A.row (148934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183393) := ⟨Elkies28.K28Z044.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148934 : Fin 149155) 1183393
    Elkies28.K28Z044.datum165.translatedRoot Elkies28.K28Z044.datum166.translatedRoot Elkies28.K28Z044.datum167.translatedRoot
    Elkies28.K28Z044.datum165.exponent Elkies28.K28Z044.datum166.exponent Elkies28.K28Z044.datum167.exponent
    Elkies28.K28Z044.datum165.root Elkies28.K28Z044.datum166.root Elkies28.K28Z044.datum167.root
    91582 91583 91584
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum165 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum165 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum165 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum166 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum166 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum166 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91583, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum167 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum167 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum167 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91584, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148934) =
      [(91582, 2), (91583, 2), (91584, 2)])

/-- Fully split scalar CSR row 148935, above 1183451. -/
theorem row_148935 : ordinaryPi (FullData.A.row (148935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183451) := ⟨Elkies28.K28Z044.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148935 : Fin 149155) 1183451
    Elkies28.K28Z044.datum172.translatedRoot Elkies28.K28Z044.datum173.translatedRoot Elkies28.K28Z044.datum174.translatedRoot
    Elkies28.K28Z044.datum172.exponent Elkies28.K28Z044.datum173.exponent Elkies28.K28Z044.datum174.exponent
    Elkies28.K28Z044.datum172.root Elkies28.K28Z044.datum173.root Elkies28.K28Z044.datum174.root
    91589 91590 91591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum172 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum172 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum172 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum173 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum173 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum173 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum174 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum174 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum174 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148935) =
      [(91589, 2), (91590, 2), (91591, 2)])

/-- Fully split scalar CSR row 148936, above 1183571. -/
theorem row_148936 : ordinaryPi (FullData.A.row (148936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183571) := ⟨Elkies28.K28Z044.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148936 : Fin 149155) 1183571
    Elkies28.K28Z044.datum178.translatedRoot Elkies28.K28Z044.datum179.translatedRoot Elkies28.K28Z044.datum180.translatedRoot
    Elkies28.K28Z044.datum178.exponent Elkies28.K28Z044.datum179.exponent Elkies28.K28Z044.datum180.exponent
    Elkies28.K28Z044.datum178.root Elkies28.K28Z044.datum179.root Elkies28.K28Z044.datum180.root
    91595 91596 91597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum178 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum178 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum178 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum179 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum179 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum179 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum180 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum180 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum180 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148936) =
      [(91595, 2), (91596, 2), (91597, 2)])

/-- Fully split scalar CSR row 148937, above 1183697. -/
theorem row_148937 : ordinaryPi (FullData.A.row (148937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183697) := ⟨Elkies28.K28Z044.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148937 : Fin 149155) 1183697
    Elkies28.K28Z044.datum182.translatedRoot Elkies28.K28Z044.datum183.translatedRoot Elkies28.K28Z044.datum184.translatedRoot
    Elkies28.K28Z044.datum182.exponent Elkies28.K28Z044.datum183.exponent Elkies28.K28Z044.datum184.exponent
    Elkies28.K28Z044.datum182.root Elkies28.K28Z044.datum183.root Elkies28.K28Z044.datum184.root
    91599 91600 91601
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum182 ∈ Elkies28.K28C457.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum182 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum182 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum183 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum183 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum183 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum184 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum184 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum184 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91601, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148937) =
      [(91599, 2), (91600, 2), (91601, 2)])

/-- Fully split scalar CSR row 148938, above 1183733. -/
theorem row_148938 : ordinaryPi (FullData.A.row (148938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183733) := ⟨Elkies28.K28Z044.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148938 : Fin 149155) 1183733
    Elkies28.K28Z044.datum186.translatedRoot Elkies28.K28Z044.datum187.translatedRoot Elkies28.K28Z044.datum188.translatedRoot
    Elkies28.K28Z044.datum186.exponent Elkies28.K28Z044.datum187.exponent Elkies28.K28Z044.datum188.exponent
    Elkies28.K28Z044.datum186.root Elkies28.K28Z044.datum187.root Elkies28.K28Z044.datum188.root
    91603 91604 91605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum186 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum186 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum186 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum187 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum187 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum187 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum188 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum188 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum188 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148938) =
      [(91603, 2), (91604, 2), (91605, 2)])

/-- Fully split scalar CSR row 148939, above 1183811. -/
theorem row_148939 : ordinaryPi (FullData.A.row (148939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183811) := ⟨Elkies28.K28Z044.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148939 : Fin 149155) 1183811
    Elkies28.K28Z044.datum193.translatedRoot Elkies28.K28Z044.datum194.translatedRoot Elkies28.K28Z044.datum195.translatedRoot
    Elkies28.K28Z044.datum193.exponent Elkies28.K28Z044.datum194.exponent Elkies28.K28Z044.datum195.exponent
    Elkies28.K28Z044.datum193.root Elkies28.K28Z044.datum194.root Elkies28.K28Z044.datum195.root
    91610 91611 91612
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum193 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum193 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum193 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum194 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum194 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum194 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91611, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum195 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum195 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum195 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91612, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148939) =
      [(91610, 2), (91611, 2), (91612, 2)])

/-- Fully split scalar CSR row 148940, above 1183813. -/
theorem row_148940 : ordinaryPi (FullData.A.row (148940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183813) := ⟨Elkies28.K28Z044.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148940 : Fin 149155) 1183813
    Elkies28.K28Z044.datum196.translatedRoot Elkies28.K28Z044.datum197.translatedRoot Elkies28.K28Z044.datum198.translatedRoot
    Elkies28.K28Z044.datum196.exponent Elkies28.K28Z044.datum197.exponent Elkies28.K28Z044.datum198.exponent
    Elkies28.K28Z044.datum196.root Elkies28.K28Z044.datum197.root Elkies28.K28Z044.datum198.root
    91613 91614 91615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum196 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum196 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum196 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum197 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum197 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum197 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum198 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum198 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum198 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148940) =
      [(91613, 2), (91614, 2), (91615, 2)])

/-- Fully split scalar CSR row 148941, above 1183969. -/
theorem row_148941 : ordinaryPi (FullData.A.row (148941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1183969) := ⟨Elkies28.K28Z044.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148941 : Fin 149155) 1183969
    Elkies28.K28Z044.datum207.translatedRoot Elkies28.K28Z044.datum208.translatedRoot Elkies28.K28Z044.datum209.translatedRoot
    Elkies28.K28Z044.datum207.exponent Elkies28.K28Z044.datum208.exponent Elkies28.K28Z044.datum209.exponent
    Elkies28.K28Z044.datum207.root Elkies28.K28Z044.datum208.root Elkies28.K28Z044.datum209.root
    91624 91625 91626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum207 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum207 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum207 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum208 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum208 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum208 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum209 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum209 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum209 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148941) =
      [(91624, 2), (91625, 2), (91626, 2)])

/-- Fully split scalar CSR row 148942, above 1184003. -/
theorem row_148942 : ordinaryPi (FullData.A.row (148942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184003) := ⟨Elkies28.K28Z044.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148942 : Fin 149155) 1184003
    Elkies28.K28Z044.datum211.translatedRoot Elkies28.K28Z044.datum212.translatedRoot Elkies28.K28Z044.datum213.translatedRoot
    Elkies28.K28Z044.datum211.exponent Elkies28.K28Z044.datum212.exponent Elkies28.K28Z044.datum213.exponent
    Elkies28.K28Z044.datum211.root Elkies28.K28Z044.datum212.root Elkies28.K28Z044.datum213.root
    91628 91629 91630
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum211 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum211 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum211 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum212 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum212 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum212 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91629, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum213 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum213 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum213 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91630, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148942) =
      [(91628, 2), (91629, 2), (91630, 2)])

/-- Fully split scalar CSR row 148943, above 1184059. -/
theorem row_148943 : ordinaryPi (FullData.A.row (148943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184059) := ⟨Elkies28.K28Z044.datum215.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148943 : Fin 149155) 1184059
    Elkies28.K28Z044.datum215.translatedRoot Elkies28.K28Z044.datum216.translatedRoot Elkies28.K28Z044.datum217.translatedRoot
    Elkies28.K28Z044.datum215.exponent Elkies28.K28Z044.datum216.exponent Elkies28.K28Z044.datum217.exponent
    Elkies28.K28Z044.datum215.root Elkies28.K28Z044.datum216.root Elkies28.K28Z044.datum217.root
    91632 91633 91634
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum215 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum215 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum215 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum216 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum216 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum216 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum217 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum217 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum217 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91634, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148943) =
      [(91632, 2), (91633, 2), (91634, 2)])

/-- Fully split scalar CSR row 148944, above 1184119. -/
theorem row_148944 : ordinaryPi (FullData.A.row (148944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184119) := ⟨Elkies28.K28Z044.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148944 : Fin 149155) 1184119
    Elkies28.K28Z044.datum221.translatedRoot Elkies28.K28Z044.datum222.translatedRoot Elkies28.K28Z044.datum223.translatedRoot
    Elkies28.K28Z044.datum221.exponent Elkies28.K28Z044.datum222.exponent Elkies28.K28Z044.datum223.exponent
    Elkies28.K28Z044.datum221.root Elkies28.K28Z044.datum222.root Elkies28.K28Z044.datum223.root
    91638 91639 91640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum221 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum221 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum221 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum222 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum222 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum222 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum223 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum223 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum223 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148944) =
      [(91638, 2), (91639, 2), (91640, 2)])

/-- Fully split scalar CSR row 148945, above 1184129. -/
theorem row_148945 : ordinaryPi (FullData.A.row (148945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1184129) := ⟨Elkies28.K28Z044.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (148945 : Fin 149155) 1184129
    Elkies28.K28Z044.datum224.translatedRoot Elkies28.K28Z044.datum225.translatedRoot Elkies28.K28Z044.datum226.translatedRoot
    Elkies28.K28Z044.datum224.exponent Elkies28.K28Z044.datum225.exponent Elkies28.K28Z044.datum226.exponent
    Elkies28.K28Z044.datum224.root Elkies28.K28Z044.datum225.root Elkies28.K28Z044.datum226.root
    91641 91642 91643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum224 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum224 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum224 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum225 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum225 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum225 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum226 ∈ Elkies28.K28C458.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum226 ∈ Elkies28.K28T00N057.rawData := by
        rw [Elkies28.K28T00N057.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum226 ∈ Elkies28.K28T01N007.rawData := by
        rw [Elkies28.K28T01N007.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hm)
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨91643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 148945) =
      [(91641, 2), (91642, 2), (91643, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
